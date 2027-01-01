"""Offline lifecycle tests. No external requests, credentials or changes to this checkout."""
from copy import deepcopy
import csv
from hashlib import md5
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

from build import bibtex_doi, deposit_edition, ROOT, write_zenodo_csv
from zenodo import release_options, run, save, site_fields, push_site, write_site
from zenodo_api import API, APIError, HOSTS, credential, verify_metadata
from zenodo_description import article_links, digest, prepare, render


class Service:
    """The legacy deposits API returns the old resource on newversion."""
    def __init__(self, env='sandbox'):
        self.host = HOSTS[env]
        self.local_path = API(env, 'unused').local_path
        self.deposits, self.records, self.uploads = {}, {}, []
        self.broken = False

    def metadata(self, n):
        entry = deepcopy(self.deposits[n])
        raw = entry.pop('bytes')
        entry['files'] = [dict(self.info(name, data), filename=name, id=name.split('.')[0])
                          for name, data in raw.items()]
        return entry

    def info(self, name, data):
        return dict(key=name, checksum='md5:'+md5(data, usedforsecurity=False).hexdigest(), size=len(data))

    def request(self, method, path, body=None, *, download=False, invenio=False):
        parts = path.split('/')
        if invenio:
            assert parts[2] == 'records'
            draft = parts[-1] == 'draft'
            rec = (self.deposits if draft else self.records)[parts[3]]
            entries = {name: self.info(name, data) for name, data in rec['bytes'].items()}
            if method == 'PUT':
                assert draft and body['metadata'] == rec['metadata']
                assert body['files']['default_preview'] in entries
                rec['preview'] = body['files']['default_preview']
            return dict(id=rec['id'], is_draft=draft, metadata=deepcopy(rec['metadata']),
                        files=dict(enabled=True, entries=entries, default_preview=rec.get('preview')))
        if parts[2] == 'records':
            rec = self.records[parts[3]]
            if download:
                return b'bad' if self.broken else rec['bytes'][parts[5]]
            return deepcopy(rec)
        if parts[2] == 'files':
            assert method == 'PUT'
            assert self.deposits[parts[3]]['metadata']['prereserve_doi']['doi'].endswith('.'+parts[3])
            self.uploads.append(parts[-1])
            self.deposits[parts[3]]['bytes'][parts[4]] = body
            return self.info(parts[4], body)
        assert parts[2:4] == ['deposit', 'depositions']
        if len(parts) == 4 or parts[-1] == 'newversion':
            assert method == 'POST'
            n = str(len(self.deposits)+1)
            old = self.deposits[parts[4]] if len(parts)>4 else None
            self.deposits[n] = dict(id=int(n), state='unsubmitted', submitted=False,
                metadata=deepcopy(old['metadata']) if old else {},
                bytes=deepcopy(old['bytes']) if old else {},
                links={'bucket': f'https://{self.host}/api/files/{n}'})
            if old:
                old['links']['latest_draft'] = f'https://{self.host}/api/deposit/depositions/{n}'
                return self.metadata(parts[4])
            return self.metadata(n)
        n = parts[4]
        entry = self.deposits[n]
        if method == 'GET':
            return self.metadata(n)
        if method == 'DELETE':
            assert entry['state'] == 'unsubmitted' and parts[5] == 'files'
            del entry['bytes'][parts[-1]+'.pdf']
            return {}
        if method == 'PUT':
            entry['metadata'] = deepcopy(body['metadata'])
            if entry['metadata'].get('prereserve_doi') is True:
                entry['metadata']['prereserve_doi'] = {'doi': f'10.5281/zenodo.{n}'}
            return self.metadata(n)
        if parts[-1] == 'edit':
            entry['state'] = 'inprogress'
        elif parts[-1] == 'publish':
            prefix = '10.5072' if self.host == HOSTS['sandbox'] else '10.5281'
            entry.update(state='done', submitted=True, doi=f'{prefix}/zenodo.{n}', conceptrecid='1000')
            self.records[n] = deepcopy(self.metadata(n))
            self.records[n]['bytes'] = deepcopy(entry['bytes'])
        else:
            raise AssertionError(path)
        return self.metadata(n)


class Pipeline(unittest.TestCase):
    def setUp(self):
        out = TemporaryDirectory()
        self.addCleanup(out.cleanup)
        self.root = Path(out.name)
        self.state = self.root/'state.json'
        self.api = Service()
        self.old = {'a.pdf': b'first', 'a-companion.pdf': b'guide'}
        self.new = {**self.old, 'a.pdf': b'second'}
        self.github, self.site = article_links('math-pure/common-factors')
        self.meta = {'title': 'Title', 'keywords': ['math.PR'], 'publication_date': '2026-12-28',
                     'description': render('A **test** $a_1<b$'),
                     'custom': {'code:codeRepository': self.github}, 'references': [self.site]}

    def send(self, action, files=None, publish=True):
        return run(self.api, self.state, action, self.meta, files or self.old, self.old, publish=publish)

    def test_csv_without_string_delimiter(self):
        paper = dict(title='Constants 0, +1, −1, φ, √2 and π', path='math-pure/common-factors',
                     zenodo='https://zenodo.org/records/123', doi='10.5281/zenodo.123')
        write_zenodo_csv(self.root, [paper, {'zenodo': ''}])
        expected = [['Title', 'Zenodo', 'DOI', 'Article'],
                    [paper['title'], paper['zenodo'], paper['doi'], self.site]]
        with (self.root/'zenodo.csv').open(encoding='utf-8-sig', newline='') as stream:
            self.assertEqual(list(csv.reader(stream, delimiter=';', quotechar=None)), expected)
        with (self.root/'zenodo-comma.csv').open(encoding='utf-8-sig', newline='') as stream:
            self.assertEqual(list(csv.reader(stream)), expected)

    def test_article_fields_on_edit_and_version(self):
        self.send('create')
        citation = {'identifier': '10.1234/other', 'relation': 'cites', 'scheme': 'doi'}
        self.api.deposits['1']['metadata'].update(
            custom={'other': 'Retain'}, references=['Author reference', self.site.rstrip('/'), self.site],
            related_identifiers=[citation,
                {'identifier': self.github, 'relation': 'isSupplementedBy', 'scheme': 'url'},
                {'identifier': self.site, 'relation': 'isDescribedBy', 'scheme': 'url'}])
        for action, files in [('edit', self.old), ('version', self.new)]:
            meta = self.send(action, files)[0]['metadata']
            self.assertEqual(meta['custom'], {'other': 'Retain', 'code:codeRepository': self.github})
            self.assertEqual(meta['references'], ['Author reference', self.site])
            self.assertEqual(meta['related_identifiers'], [citation])
        with self.assertRaisesRegex(ValueError, 'Repository URL'):
            verify_metadata({**meta, 'custom': {'code:codeRepository': self.site}}, self.meta)
        with self.assertRaisesRegex(ValueError, 'References'):
            verify_metadata({**meta, 'references': [self.github]}, self.meta)
        with self.assertRaisesRegex(ValueError, 'Duplicate'):
            verify_metadata({**meta, 'references': [self.site, self.site.rstrip('/')]}, self.meta)

    def test_two_versions_and_metadata_edit(self):
        self.assertIsNone(self.send('create', publish=False))
        self.assertEqual(json.loads(self.state.read_text())['reserved_doi'], '10.5281/zenodo.1')
        first, _ = self.send('create')
        self.assertEqual(len(self.api.uploads), 2)
        self.assertEqual(first['preview'], 'a.pdf')
        self.api.deposits['1']['preview'] = 'a-companion.pdf'
        with self.assertRaises(ValueError):
            self.send('create')
        self.api.deposits['1']['metadata']['notes'] = 'Keep'
        self.meta['description'] += '<p>Correction</p>'
        edited, _ = self.send('edit')
        self.assertEqual(edited['doi'], first['doi'])
        self.assertEqual(edited['preview'], 'a.pdf')
        self.assertEqual(edited['metadata']['notes'], 'Keep')
        self.assertEqual(len(self.api.uploads), 2)
        second, _ = self.send('version', self.new)
        self.assertNotEqual(second['doi'], first['doi'])
        self.assertEqual(second['preview'], 'a.pdf')
        self.assertEqual(second['conceptrecid'], first['conceptrecid'])
        self.assertEqual(self.api.uploads[2:], ['a.pdf'])
        self.assertEqual(self.api.records['1']['bytes'], self.old)
        self.assertEqual(self.send('verify', self.new)[0]['id'], 2)
        with self.assertRaisesRegex(ValueError, 'production'):
            site_fields(self.root, second, self.new)

    def test_interrupted_publication_resumes(self):
        self.api.broken = True
        with self.assertRaisesRegex(ValueError, 'Published PDF'):
            self.send('create')
        self.api.broken = False
        self.assertEqual(self.send('create')[0]['id'], 1)
        self.assertEqual(len(self.api.deposits), 1)

    def test_draft_lock(self):
        self.send('create', publish=False)
        with self.assertRaisesRegex(ValueError, 'different draft'):
            self.send('create', self.new)
        self.assertFalse(self.api.records)

    def test_preview_is_independent_of_file_order(self):
        self.send('create', dict(reversed(self.old.items())))
        self.assertEqual(self.api.records['1']['preview'], 'a.pdf')
        self.api.records['1']['preview'] = 'a-companion.pdf'
        with patch('zenodo_api.time.sleep'), self.assertRaisesRegex(ValueError, 'published preview'):
            self.send('verify')

    def test_refused_preview_blocks_publication(self):
        request = self.api.request
        def ignore(method, path, *args, **kwargs):
            if method == 'PUT' and kwargs.get('invenio'):
                return {}
            return request(method, path, *args, **kwargs)
        self.api.request = ignore
        with self.assertRaisesRegex(ValueError, 'Main Paper preview'):
            self.send('create')
        self.assertFalse(self.api.records)

    def test_only_the_pdf_pair_can_be_uploaded(self):
        for bad in [{'a-companion.pdf': b'guide'}, {**self.old, 'source.tex': b'private'},
                    {'a.pdf': b'first', 'b-companion.pdf': b'guide'}]:
            with self.assertRaisesRegex(ValueError, 'slug.pdf'):
                self.send('create', bad)
        self.assertFalse(self.api.deposits)

    def test_wrong_reservation_stops_before_upload(self):
        self.api = Service('production')
        request = self.api.request
        def wrong(method, path, *args, **opts):
            result = request(method, path, *args, **opts)
            if method == 'GET':
                result['metadata']['prereserve_doi'] = {'doi': '10.5072/zenodo.1'}
            return result
        self.api.request = wrong
        with self.assertRaisesRegex(ValueError, 'reservation'):
            self.send('create')
        self.assertFalse(self.api.uploads)
        self.assertFalse(self.api.records)

    def test_default_release(self):
        def options(**overrides):
            args = SimpleNamespace(action='create', publish=True, production=True,
                                   original=False, write_site=False, push=False, defer_site=False)
            vars(args).update(overrides)
            release_options(args)
            return args.write_site, args.push
        self.assertEqual(options(), (True, True))
        self.assertEqual(options(action='version'), (True, True))
        self.assertEqual(options(write_site=True), (True, False))
        for case in [dict(action='edit'), dict(production=False), dict(publish=False),
                     dict(original=True), dict(defer_site=True), dict(action='verify', publish=False)]:
            self.assertEqual(options(**case), (False, False))
        with self.assertRaises(ValueError):
            options(production=False, write_site=True, push=True)

    def test_legacy_date_on_edit(self):
        self.send('create')
        self.api.deposits['1']['metadata']['dates'] = [{'type': 'submitted'}]
        request = self.api.request
        def read_full_date(method, path, *args, **kwargs):
            data = request(method, path, *args, **kwargs)
            if kwargs.get('invenio') and method == 'GET':
                data['metadata']['dates'] = [{'type': {'id': 'submitted'}, 'date': '2026-12-20'}]
            return data
        self.api.request = read_full_date
        record, _ = self.send('edit')
        self.assertEqual(record['metadata']['dates'][0]['start'], '2026-12-20')

    def test_private_inputs_and_urls(self):
        with patch.dict('os.environ', {}, clear=True):
            (self.root/'.env').write_text('ZENODO_ACCESS_TOKEN=production\n')
            with self.assertRaisesRegex(ValueError, 'SANDBOX'):
                credential(self.root,'sandbox')
            (self.root/'.env').write_text('ZENODO_SANDBOX_TOKEN = "sample"\n')
            self.assertEqual(credential(self.root,'sandbox'),'sample')
        for url in ('https://zenodo.org/api/files/a', 'https://sandbox.zenodo.org@evil.example/api/a',
                    'http://sandbox.zenodo.org/api/files/a'):
            with self.assertRaises(ValueError):
                self.api.local_path(url)
        with self.assertRaises(ValueError):
            article_links('math-pure/../../.env')
        for file in ROOT.glob('math-*/*/dashboard.html'):
            readme = (file.parent/'README.md').read_text()
            for url in article_links(file.parent.relative_to(ROOT).as_posix()):
                self.assertIn('<'+url+'>', readme)

    def test_public_download_redirect(self):
        api = API('sandbox', 'private')
        path = '/api/records/1/files/a.pdf/content'
        source, target = Mock(), Mock()
        redirect = source.getresponse.return_value
        redirect.status = 302
        redirect.getheader.return_value = 'https://zenodo-download-test.cern.ch/path/data?signature=test'
        target.getresponse.return_value.status = 200
        target.getresponse.return_value.read.return_value = b'PDF'
        with patch('zenodo_api.HTTPSConnection', side_effect=[source, target]):
            self.assertEqual(api.request('GET', path, download=True), b'PDF')
        self.assertNotIn('Authorization', source.request.call_args.kwargs['headers'])
        target.request.assert_called_once_with('GET', '/path/data?signature=test')
        with patch('zenodo_api.HTTPSConnection', return_value=source) as connect:
            with self.assertRaises(APIError):
                api.request('GET', '/api/deposit/depositions/1')
            redirect.getheader.return_value = 'https://zenodo-download-test.cern.ch.example.org/data'
            with self.assertRaisesRegex(ValueError, 'destination'):
                api.request('GET', path, download=True)
            self.assertEqual(connect.call_count, 2)

    def test_format(self):
        html = render(r"""**First** *part* $a_i < b_j$ and \(x^2 \le y\). 5\% \& more.

- [Test](https://example.org)
- `inline`

$$\frac{1}{2}$$

<script>alert()</script>""")
        for snippet in (r'\(a_i &lt; b_j\)', r'\(x^2 \le y\)', r'\[\frac{1}{2}\]',
                        '5% &amp; more', '<strong>First</strong>', '<ul>', '<code>inline</code>'):
            self.assertIn(snippet, html)
        self.assertNotIn('<script>',html)
        for source in (r'\(unclosed', r'$\href{bad}{x}$', r'\input{secret}', '![a](https://example.org)'):
            with self.assertRaises(ValueError):
                render(source)
        with self.assertRaises(ValueError):
            verify_metadata({**self.meta,'description':'removed formula'}, self.meta)

    def test_cas_receipt(self):
        slug = 'common-factors'
        path = 'math-pure/'+slug
        receipt = ''
        (self.root/'tex').mkdir()
        meta = {'title': 'Title', 'slug':slug, 'companion':'Guide', 'date':'2026-12-28',
                'credit': {'author':'Vadim Moldavsky','orcid':'https://orcid.org/0009-0003-6223-4785'}}
        for field,suffix in [('research_pdf','.pdf'),('companion_pdf','-companion.pdf')]:
            name = slug+suffix
            meta[field] = name
            source = 'tex/'+Path(name).stem+'.abs'
            data = (ROOT/path/name).read_bytes()
            (self.root/name).write_bytes(data)
            (self.root/source).write_text('Abstract of '+field+r' $x_1$')
            receipt += f'{digest(data)}  {name}\n{digest((self.root/source).read_bytes())}  {source}\n'
        save(self.root/'edition.json',meta)
        (self.root/'abstracts.sha256').write_text(receipt)
        fields = prepare(path,self.root)[0]
        self.assertEqual(fields['custom'], {'code:codeRepository': self.github})
        self.assertEqual(fields['references'], [self.site])
        self.assertNotIn('related_identifiers', fields)
        description = fields['description']
        for link in article_links(path):
            self.assertNotIn(link, description)
        self.assertIn('Abstract of research_pdf',description)
        self.assertIn('Abstract of companion_pdf',description)
        (self.root/source).write_text('edited')
        with self.assertRaisesRegex(ValueError,'Stale'):
            prepare(path,self.root)

    def test_production_pins_and_local_git(self):
        self.api = Service('production')
        self.send('create')
        record, files = self.send('version',self.new)
        repo = self.root/'work'
        origin = self.root/'git'
        def git(*args):
            return subprocess.check_output(['git',*args],cwd=repo,text=True).strip()
        repo.mkdir()
        git('init','-q','-b','main')
        git('config','user.name','Test')
        git('config','user.email','test@example.org')
        git('init','-q','--bare',str(origin))
        git('remote','add','origin',str(origin))
        folder = repo/'math-pure/a'
        folder.mkdir(parents=True)
        for name, data in files.items():
            (folder/name).write_bytes(data)
        site = folder/'site.json'
        save(site,{'custom':'unchanged'})
        _, url = article_links('math-pure/a')
        paper = folder/'README.md'
        paper.write_text(f'**Website** <{url}>\n\n@misc{{example,\n  year = {{2026}}\n}}\n')
        index = repo/'README.md'
        index.write_text(f'| [A]({url}) | Example | — |\n')
        git('add','math-pure', 'README.md')
        git('commit','-qm','Input')
        fields = site_fields(folder,record,files)
        self.assertEqual(fields['custom'],'unchanged')
        (folder/'a.pdf').write_bytes(self.old['a.pdf'])
        write_site('math-pure/a', self.api.records['1'], self.old, repo)
        (folder/'a.pdf').write_bytes(files['a.pdf'])
        for _ in range(2):
            write_site('math-pure/a',record,files,repo)
        self.assertEqual(paper.read_text().count(record['doi']), 2)
        self.assertNotIn('zenodo.1',paper.read_text())
        self.assertEqual(index.read_text().count('https://zenodo.org/records/2'), 1)
        self.assertNotIn('doi =', bibtex_doi(paper.read_text().split('@')[1], ''))
        (repo/'private.txt').write_text('unrelated')
        push_site('math-pure/a',record['doi'],root=repo)
        self.assertEqual(git('show','--format=','--name-only','HEAD').splitlines(),
                         ['README.md', 'math-pure/a/README.md', 'math-pure/a/site.json'])
        self.assertEqual(deposit_edition(folder/'a.pdf',fields),'deposited')
        (folder/'a-companion.pdf').write_bytes(b'changed')
        self.assertEqual(deposit_edition(folder/'a.pdf',fields),'changed')


if __name__ == '__main__':
    unittest.main()
