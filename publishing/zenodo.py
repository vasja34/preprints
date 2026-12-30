#!/usr/bin/env python3
"""Publish one reviewed article. Plan is offline. Sandbox and production have distinct state."""
import argparse
import fcntl
from http.client import HTTPException
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from build import ROOT, REPO
from zenodo_api import (API, APIError, DEPOSITS, HOSTS, begin, credential, numeric,
                        prepare_draft, verify_public)
from zenodo_description import article_links, digest, prepare, require


def git(*args, root=ROOT):
    return subprocess.check_output(['git', *args], cwd=root, text=True).strip()


def read_json(file):
    return json.loads(file.read_text()) if file.exists() else {}


def save(file, data):
    with tempfile.NamedTemporaryFile('w', dir=file.parent, delete=False) as f:
        json.dump(data, f, indent=2, ensure_ascii=False)
        f.write('\n')
    Path(f.name).replace(file)


def site_fields(folder, record, files):
    doi = record['doi']
    require(doi == '10.5281/zenodo.'+numeric(record['id']), 'Only production version DOIs belong on Pages')
    config = read_json(folder/'site.json')
    for suffix, field in [('.pdf', 'doi_pdf_sha256'), ('-companion.pdf', 'doi_companion_sha256')]:
        file = folder/(folder.name+suffix)
        require(file.read_bytes() == files[file.name], 'Site update requires exact copies of both published PDFs')
        config[field] = digest(files[file.name])
    config['doi'] = doi
    return config


def check_main(article):
    require(git('branch', '--show-current') == 'main', 'Use main for production')
    for args in [('origin',), ('--push', 'origin')]:
        require(git('remote', 'get-url', *args).removesuffix('.git') in
                (REPO, 'git@github.com:vasja34/preprints'), 'Review the GitHub remote')
    require(git('ls-remote', 'origin', 'refs/heads/main').split()[0] == git('rev-parse', 'HEAD'),
            'Publish the reviewed article on origin/main before production deposit')
    require(not git('status', '--porcelain', '--', article), 'Commit the approved article first')
    name = Path(article).name
    git('ls-files', '--error-unmatch', '--', f'{article}/{name}.pdf',
        f'{article}/{name}-companion.pdf', f'{article}/README.md')


def push_site(article, doi, root=ROOT):
    path = article+'/site.json'
    require(git('status', '--porcelain', '--', path, root=root), 'No new site metadata to commit')
    require(not git('diff', '--cached', '--name-only', root=root), 'Keep the release index separate')
    git('add', '--', path, root=root)
    git('diff', '--cached', '--check', '--', path, root=root)
    git('commit', '--only', '-m', f'Link {article} to {doi}', '--', path, root=root)
    git('push', 'origin', 'HEAD:refs/heads/main', root=root)
    require(git('ls-remote', 'origin', 'refs/heads/main', root=root).split()[0] ==
            git('rev-parse', 'HEAD', root=root), 'Check remote main')


def run(api, state_file, action, metadata, files, originals, *, parent=None, publish=False):
    """Journal intent before mutation. A retry resumes the draft, never creates a second one."""
    state = read_json(state_file)
    if action == 'verify':
        record = numeric(parent or state.get('record'))
        return verify_public(api, record, metadata, files, originals, 'edit')
    fingerprint = digest(json.dumps([action, metadata, {k:digest(v) for k,v in files.items()}],
                                    sort_keys=True).encode())
    if state.get('pending'):
        require(state['pending'] == fingerprint, 'A different draft is pending. Review it in My uploads.')
        require(state.get('draft'), 'Unknown creation result. Check My uploads before retrying.')
        draft = numeric(state['draft'])
        parent = state.get('parent')
    else:
        if parent and state.get('record'):
            require(str(parent) == state['record'], 'The record differs from the last verified version')
        parent = parent or state.get('record')
        require((action == 'create') == (not parent),
                'Create only once. Use edit or version with the existing record.')
        require(state.get('completed') != fingerprint, 'Already published. Use verify.')
        def journal():
            state.update(pending=fingerprint, parent=parent)
            save(state_file, state)

        try:
            draft = begin(api, action, parent, files, originals, journal)
        except APIError as exc:
            if 400 <= exc.code < 500 and 'pending' in state:
                state.pop('pending')
                save(state_file, state)
            raise
        state['draft'] = draft
        save(state_file, state)
    path = DEPOSITS+'/'+draft
    current = api.request('GET', path)
    if current['state'] != 'done' and not state.get('publishing'):
        prepare_draft(api, draft, action, metadata, files, originals)
        # Sandbox can report the production prefix in its provisional reservation.
        print('Verified draft', draft, 'on', api.host)
        if not publish:
            return None
        state['publishing'] = True
        save(state_file, state)
        try:
            api.request('POST', path+'/actions/publish')
        except APIError as exc:
            if 400 <= exc.code < 500:
                state.pop('publishing')
                save(state_file, state)
            raise
    record, verified = verify_public(api, draft, metadata, files, originals, action)
    if action == 'version':
        previous = api.request('GET', '/api/records/'+numeric(parent))
        require(previous.get('conceptrecid') and str(previous['conceptrecid']) == str(record['conceptrecid'])
                and previous['doi'] != record['doi'], 'Version family or DOI mismatch')
    save(state_file, {'operation': action, 'record': draft, 'doi': record['doi'], 'completed': fingerprint,
                      'sha256': {k:digest(v) for k,v in verified.items()}})
    return record, verified


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['plan', 'create', 'edit', 'version', 'verify'])
    parser.add_argument('article', help='math-AREA/slug')
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument('--print', dest='printed', type=Path, help='Accepted CAS print directory')
    source.add_argument('--prep', type=Path, help='Typeset a trusted private preparation in a fresh cache')
    parser.add_argument('--skill', type=Path, default=Path.home()/'Documents/ChatGPT/absolute-shtuka/.codex/skills/omega-publication')
    parser.add_argument('--original', action='store_true', help='Use original CAS files instead of linked reading copies')
    parser.add_argument('--note', default='', help='Optional Markdown after both abstracts')
    parser.add_argument('--record', type=numeric, help='Published version id for edit, version or verify')
    parser.add_argument('--publish', action='store_true', help='Publish after checking the draft')
    parser.add_argument('--production', action='store_true', help='Use zenodo.org instead of Sandbox')
    parser.add_argument('--write-site', action='store_true', help='Pin a verified production DOI in site.json')
    parser.add_argument('--push', action='store_true', help='Commit only the DOI file and push main')
    args = parser.parse_args()
    article_links(args.article)
    folder = ROOT/args.article
    require(folder.resolve() == folder and folder.is_dir(), 'Expected a local article directory')
    env = 'production' if args.production else 'sandbox'
    require(not args.push or args.write_site, '--push needs --write-site')
    require(not args.write_site or (args.production and not args.original and
            (args.publish or args.action == 'verify')), 'Site updates require a verified production reading copy')
    require(not args.publish or args.action in ('create','edit','version'), 'Choose create, edit or version')
    if args.action != 'plan':
        api = API(env, credential(ROOT, env))
    if args.prep:
        cache = Path(os.getenv('XDG_CACHE_HOME', Path.home()/'.cache'))/'absolute-shtuka'
        cache.mkdir(parents=True, exist_ok=True)
        args.printed = Path(tempfile.mkdtemp(prefix='zenodo-', dir=cache))/'print'
        child_env = {k:v for k,v in os.environ.items() if not k.startswith('ZENODO_')}
        subprocess.run(['bash', args.skill/'scripts/typeset.sh', args.prep, args.printed],
                       check=True, env=child_env, stdout=sys.stderr)
        print('Print', args.printed, file=sys.stderr)
    meta, files, originals = prepare(args.article, args.printed.resolve(), original=args.original,
                                     note=args.note, sandbox=not args.production)
    if args.action == 'plan':
        print(json.dumps({'host': HOSTS[env], 'metadata': meta,
                          'sha256': {n:digest(b) for n,b in files.items()}}, indent=2, ensure_ascii=False))
        return
    parent = args.record
    storage = Path(git('rev-parse', '--absolute-git-dir'))/'zenodo'/env/args.article
    storage.mkdir(parents=True, exist_ok=True, mode=0o700)
    with (storage/'lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        state = storage/'state.json'
        if args.production:
            check_main(args.article)
            doi = read_json(folder/'site.json').get('doi')
            last = read_json(state).get('record')
            if doi:
                match = re.fullmatch(r'10\.5281/zenodo\.(\d+)', doi)
                require(match and (not parent or parent == (last or match[1])), 'Check existing article DOI')
                parent = last or match[1]
            if args.action == 'create':
                from build import LINKED_PDFS
                require(args.article not in LINKED_PDFS, 'Historical deposit exists. Use the previous record.')
        print(HOSTS[env], args.action, 'state', state)
        result = run(api, state, args.action, meta, files, originals, parent=parent, publish=args.publish)
        if result:
            record, verified = result
            print(f"https://{api.host}/records/{record['id']}", record['doi'], 'verified both files')
            if args.write_site:
                check_main(args.article)
                file = folder/'site.json'
                fields = site_fields(folder, record, verified)
                if fields != read_json(file):
                    save(file, fields)
                    with tempfile.TemporaryDirectory() as temp:
                        for script in ('build.py', 'check.py'):
                            subprocess.run([sys.executable, '-B', ROOT/'publishing'/script, Path(temp)/'site'],
                                           check=True)
                    if args.push:
                        push_site(args.article, record['doi'])


if __name__ == '__main__':
    try:
        main()
    except (HTTPException, json.JSONDecodeError):
        sys.exit('Unexpected network response. Check the draft in My uploads before continuing.')
    except (ValueError, APIError, OSError, KeyError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
