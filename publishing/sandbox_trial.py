#!/usr/bin/env python3
"""Explicit live integration trial with two versions of Common Factors. Never writes site.json."""
import argparse
import fcntl
from pathlib import Path
import sys

from zenodo import API, APIError, HOSTS, ROOT, credential, git, prepare, read_json, require, run, save


ARTICLE = 'math-pure/common-factors'


def trial(api, printed, state):
    require(api.host == HOSTS['sandbox'], 'Sandbox only')
    meta, current, original = prepare(ARTICLE, printed)
    require(current != original, 'The trial needs both original and linked copies')
    edit, _, _ = prepare(ARTICLE, printed, note='**Sandbox check** — metadata revision.')
    stages = [('create', meta, original), ('edit', edit, original), ('version', meta, current)]
    # Resuming a completed step must never issue a second mutation.
    for i, (operation, fields, files) in enumerate(stages):
        checkpoint = state.parent/f'{operation}.json'
        if checkpoint.exists():
            continue
        before = read_json(state)
        if before.get('operation') != operation or before.get('pending'):
            result, _ = run(api, state, operation, fields, files, original, publish=True)
        else:
            result, _ = run(api, state, 'verify', fields, files, original)
        if i:
            previous = read_json(state.parent/f'{stages[i-1][0]}.json')
            require(str(result['conceptrecid']) == previous['family'], 'Family changed')
            require((result['doi'] == previous['doi']) == (operation == 'edit'), 'Unexpected DOI change')
        save(checkpoint, {'family':str(result['conceptrecid']), 'doi':result['doi'], 'id':result['id']})
        print(operation, 'https://sandbox.zenodo.org/records/'+str(result['id']), result['doi'])
    result, _ = run(api, state, 'verify', meta, current, original)
    return result['doi']


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--print', type=Path, required=True, dest='printed')
    parser.add_argument('--publish-test-records', action='store_true', required=True)
    args = parser.parse_args()
    try:
        api = API('sandbox', credential(ROOT, 'sandbox'))
        api.request('GET', '/api/deposit/depositions?size=1')
        directory = Path(git('rev-parse','--absolute-git-dir'))/'zenodo'/'sandbox-trial'
        directory.mkdir(parents=True, exist_ok=True)
        with (directory/'lock').open('a') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            print('Verified', trial(api, args.printed.resolve(), directory/'state.json'))
    except (APIError, ValueError, OSError) as exc:
        sys.exit(str(exc))
