"""Check a Pages build locally, or compare its article URLs and PDFs with the live site."""
from codecs import BOM_UTF8
from collections import Counter
from html.parser import HTMLParser
import csv
import io
import json
import os
from pathlib import Path
import subprocess
import sys
from urllib.parse import urljoin, urlsplit
from urllib.request import urlopen
from xml.etree import ElementTree as ET

import pymupdf
from markdown_it import MarkdownIt

from build import BASE, ROOT, REPO, GUIDED_COMPANION, has_lab, deposit_edition
from subjects import Subjects, label


class Page(HTMLParser):
    def __init__(self, data):
        super().__init__()
        self.links = []
        self.options = []
        self.subjects = {}
        self.row = None
        self.tags = {}
        self.feed(data.decode())

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag == 'option' and a.get('value'):
            self.options.append(a['value'])
        if tag == 'li' and 'data-subject' in a:
            self.row = (a['data-subject'], a['data-keywords'])
        if tag == 'a' and a.get('class') == 'title':
            self.subjects[a['href']] = self.row
        if tag == 'meta' and 'name' in a:
            self.tags.setdefault(a['name'], []).append(a['content'])
        if tag == 'link' and a.get('rel') == 'canonical':
            self.canonical = a['href']
        if tag == 'a':
            self.links.append(a['href'])


def check_article_links(pdf, prefix):
    expected = [('GitHub', REPO + '/tree/main/' + prefix.rstrip('/')),
                ('Website', BASE + prefix)]
    with pymupdf.open(pdf) as doc:
        page = doc[-1]
        links = page.get_links()
        words = page.get_text('words')
        rows = []
        for label, url in expected:
            targets = [link['from'] for link in links if link.get('uri') == url]
            # Require an exact, single-line address with a matching clickable area.
            boxes = [pymupdf.Rect(w[:4]) for w in words if w[4] == url]
            matches = [box for box in boxes if any(
                (box.tl + box.br) / 2 in target and target.width >= box.width - 2
                for target in targets)]
            assert matches, (pdf, url)
            address = matches[-1]
            assert any(w[4] == label and w[2] < address.x0 and abs(w[3] - address.y1) < 4
                       for w in words), (pdf, label)
            rows.append(address)
        github, site = rows
        assert abs(github.x0 - site.x0) < 1 and site.y0 >= github.y0 + 8, pdf
        assert max(github.x1, site.x1) <= page.rect.x1, pdf


def check_readme_links(papers):
    """Check actual Markdown links, excluding URLs shown only in code examples."""
    folders = {pdf.parent.relative_to(ROOT) for pdf in papers}
    if (ROOT / '.git').exists():
        files = subprocess.check_output(
            ['git', 'ls-files', '-z', '--', ':(icase)README.md', ':(icase)*/README.md'], cwd=ROOT)
        paths = [Path(os.fsdecode(name)) for name in files.split(b'\0') if name]
    else:
        paths = [p.relative_to(ROOT) for p in ROOT.rglob('README.md')]
    markdown = MarkdownIt()
    for path in paths:
        project = Path(*path.parts[:2])
        expected = BASE + project.as_posix() + '/' if project in folders else BASE
        tokens = markdown.parse((ROOT / path).read_text(encoding='utf-8'))
        links = [t.attrGet('href') for block in tokens for t in block.children or []
                 if t.type == 'link_open']
        assert expected in links, f'{path} needs a clickable link to {expected}'
    print(f'Checked website links in {len(paths)} READMEs.')


def read_zenodo_csv(data, delimiter):
    assert data.startswith(BOM_UTF8), 'Missing UTF-8 marker in Zenodo CSV'
    stream = io.StringIO(data.decode('utf-8-sig'), newline='')
    reader = csv.DictReader(stream, delimiter=delimiter, strict=True)
    assert reader.fieldnames == ['Title', 'Zenodo', 'DOI', 'Article'], reader.fieldnames
    records = list(reader)
    assert all(None not in row and all(row.values()) for row in records), 'Malformed Zenodo row'
    return records


def check(target, live=False):
    def load(path):
        data = (target / path).read_bytes()
        if live:
            with urlopen(BASE + path.removesuffix('index.html'), timeout=30) as r:
                assert r.status == 200 and r.read() == data, path
        return data

    index = Page(load('index.html'))
    assert index.canonical == BASE
    urls = [e.text for e in ET.fromstring(load('sitemap.xml')).findall('./{*}url/{*}loc')]
    papers = [f for f in ROOT.glob('math-*/*/*.pdf') if f.stem == f.parent.name]
    check_readme_links(papers)
    assert len(urls) == len(papers) + 1 and len(set(urls)) == len(urls)
    records = read_zenodo_csv(load('zenodo.csv'), ';')
    assert records == read_zenodo_csv(load('zenodo-comma.csv'), ','), 'Zenodo exports differ'
    by_url = {r['Article']: r for r in records}
    assert len(records) == len(by_url) == len(set(r['DOI'] for r in records))
    primary = Counter()
    companions = guides = labs = 0
    for pdf in papers:
        prefix = pdf.parent.relative_to(ROOT).as_posix() + '/'
        assert index.links.count(prefix) == 1 and BASE + prefix in urls, prefix
        html = load(prefix + 'index.html')
        page = Page(html)
        readme = (pdf.parent / 'README.md').read_text()
        assert f'**GitHub** <{REPO}/tree/main/{prefix.rstrip("/")}>\\\n**Website** <{BASE}{prefix}>' in readme, prefix
        assert '](abstract.md)' not in readme and '](abstract-companion.md)' not in readme, prefix
        subject = Subjects.read(pdf.parent / 'README.md')
        primary[subject.primary] += 1
        code, search = index.subjects[prefix]
        assert code == subject.primary, prefix
        assert all(c in search.split() for c in (*subject.secondary, *subject.codes)), prefix
        expected = [label(c) for c in (subject.primary, *subject.secondary)]
        expected.extend('MSC2020 ' + c for c in subject.codes)
        assert page.tags['DC.subject'] == expected, prefix
        assert f'../../?subject={code}#archive' in page.links, prefix
        assert page.canonical == BASE + prefix and b'<h2>Abstract</h2><p>' in html
        for key in ['citation_title', 'citation_author', 'citation_publication_date']:
            assert all(page.tags[key]), prefix
        assert page.tags['citation_pdf_url'] == [BASE + prefix + pdf.name]
        assert pdf.name in page.links and load(prefix + pdf.name) == pdf.read_bytes()
        check_article_links(pdf, prefix)
        companion = pdf.with_name(pdf.stem + '-companion.pdf')
        if companion.is_file():
            assert companion.name in page.links and prefix + companion.name in index.links
            assert load(prefix + companion.name) == companion.read_bytes(), prefix
            check_article_links(companion, prefix)
            companions += 1
        guide = pdf.parent / GUIDED_COMPANION
        if guide.is_file():
            assert GUIDED_COMPANION in page.links and prefix + GUIDED_COMPANION in index.links, prefix
            assert load(prefix + GUIDED_COMPANION) == guide.read_bytes(), prefix
            with pymupdf.open(guide) as guided, pymupdf.open(companion) as original:
                assert len(guided) == len(original) + 1, prefix
                for leaf in guided:
                    for link in leaf.get_links():
                        if link.get('file'):
                            linked = (target / prefix / GUIDED_COMPANION).parent / link['file']
                            assert linked.resolve().is_relative_to((target / prefix).resolve()), linked
                            assert linked.is_file(), linked
            guides += 1
        if has_lab(pdf.parent):
            lab_path = prefix + 'dashboard.html'
            assert 'dashboard.html' in page.links and lab_path in index.links, prefix
            lab = Page(load(lab_path))
            if guide.is_file():
                assert GUIDED_COMPANION in lab.links, prefix
            for link in lab.links:
                path = urlsplit(link).path
                if link.startswith(REPO + '/blob/main/'):
                    assert (ROOT / path.split('/blob/main/', 1)[1]).is_file(), link
                elif path and not urlsplit(link).scheme:
                    assert (target / prefix / path).exists(), (prefix, link)
            labs += 1
        config = pdf.parent / 'site.json'
        fields = json.loads(config.read_text()) if config.exists() else {}
        doi = fields.get('doi')
        edition = deposit_edition(pdf, fields)
        if doi and edition == 'linked':
            assert b'The DOI identifies the archived version.' in html, prefix
        if edition == 'changed':
            doi = None
        assert page.tags.get('citation_doi') == ([doi] if doi else None), prefix
        if doi and doi.startswith('10.5281/zenodo.'):
            record = 'https://zenodo.org/records/' + doi.split('.')[-1]
            assert index.links.count(record) == 1 and record in page.links, prefix
            row = by_url.pop(page.canonical)
            assert page.tags['citation_title'] == [row['Title']], prefix
            assert row['Zenodo'] == record and row['DOI'] == doi, prefix
            if 'citation.bib' in page.links:
                field = ('doi = {' + doi + '}').encode()
                assert field in html and field in load(prefix + 'citation.bib'), prefix
        for link in page.links:
            url = urljoin(page.canonical, link)
            if url.startswith(BASE):
                assert (target / urlsplit(url[len(BASE):]).path).exists(), url
    assert not by_url
    assert len(index.subjects) == len(papers)
    assert sorted(index.options) == sorted(primary), 'Missing or duplicate primary subject'
    print(f'Checked {len(primary)} primary subjects across {sum(primary.values())} articles.')
    print(f'Checked {companions} companion PDFs, {guides} guided editions and {labs} dashboards.')
    print(f'Checked {len(records)} Zenodo records.')
    print(f'Checked {len(papers)} linked articles, metadata records and matching PDFs.')


if __name__ == '__main__':
    check(Path(sys.argv[1]), '--live' in sys.argv)
