"""Check a Pages build locally, or compare its article URLs and PDFs with the live site."""
from html.parser import HTMLParser
from pathlib import Path
import sys
from urllib.parse import urljoin
from urllib.request import urlopen
from xml.etree import ElementTree as ET

from build import BASE, ROOT


class Page(HTMLParser):
    def __init__(self, data):
        super().__init__()
        self.links = []
        self.tags = {}
        self.feed(data.decode())

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag == 'meta' and 'name' in a:
            self.tags.setdefault(a['name'], []).append(a['content'])
        if tag == 'link' and a.get('rel') == 'canonical':
            self.canonical = a['href']
        if tag == 'a':
            self.links.append(a['href'])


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
    assert len(urls) == len(papers) + 1 and len(set(urls)) == len(urls)
    for pdf in papers:
        prefix = pdf.parent.relative_to(ROOT).as_posix() + '/'
        assert index.links.count(prefix) == 1 and BASE + prefix in urls, prefix
        html = load(prefix + 'index.html')
        page = Page(html)
        assert page.canonical == BASE + prefix and b'<h2>Abstract</h2><p>' in html
        for key in ['citation_title', 'citation_author', 'citation_publication_date']:
            assert all(page.tags[key]), prefix
        assert page.tags['citation_pdf_url'] == [BASE + prefix + pdf.name]
        assert pdf.name in page.links and load(prefix + pdf.name) == pdf.read_bytes()
        for link in page.links:
            url = urljoin(page.canonical, link)
            if url.startswith(BASE):
                assert (target / url[len(BASE):]).exists(), url
    print(f'Checked {len(papers)} linked articles, metadata records and matching PDFs.')


if __name__ == '__main__':
    check(Path(sys.argv[1]), '--live' in sys.argv)
