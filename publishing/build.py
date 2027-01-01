"""Build the static preprint catalogue from the public manuscript packages."""
from collections import Counter
from datetime import datetime
from html import escape as esc
import base64
import csv
import hashlib
import json
from pathlib import Path
import re
import shutil
import sys
from urllib.parse import quote
from xml.etree import ElementTree as ET

import pymupdf

from subjects import GROUPS, Subjects, label

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
BASE = 'https://vasja34.github.io/preprints/'
REPO = 'https://github.com/vasja34/preprints'
GUIDED_COMPANION = 'visualizations/companion-with-guide.pdf'
LINKED_PDFS = json.loads((HERE / 'linked-pdfs.json').read_text())
AREAS = {'math-SO': 'Splitting and Observation', 'math-pure': 'Pure mathematics',
         'math-physics': 'Mathematical physics', 'math-applied': 'Applied mathematics',
         'math-biology': 'Mathematical biology', 'math-chemistry': 'Mathematical chemistry'}


def abstract(page):
    """Read the right-hand abstract between the abstract heading and contents."""
    parts = []
    active = False
    for block in page.get_text('dict', flags=pymupdf.TEXTFLAGS_DICT & ~pymupdf.TEXT_PRESERVE_IMAGES)['blocks']:
        spans = [s for line in block['lines'] for s in line['spans']]
        label = ''.join(s['text'] for s in spans).replace(' ', '')
        if label == 'ABSTRACT':
            active = True
            continue
        if not active:
            continue
        if label.startswith('Contents'):
            break
        parts.extend(spans)
    else:
        raise ValueError('Unknown abstract layout. Supply plain text in site.json (abstract).')
    # A plain PDF text dump flattens exponents and subscripts. Use glyph baselines.
    result = []
    baseline = right = 0
    for s in parts:
        x, y = s['origin']
        text = s['text']
        if not text.strip():
            result.append(' ')
            continue
        if y > baseline + 6 or x > right + 1.15:
            result.append(' ')
        if s['size'] > 7 and '√' not in text:
            baseline = y
        tag = None
        if s['size'] < 7 and abs(y - baseline) > .8:
            tag = 'sup' if y < baseline else 'sub'
        value = esc(text)
        result.append(f'<{tag}>{value}</{tag}>' if tag else value)
        right = s['bbox'][2]
    body = ' '.join(''.join(result).split())
    if len(body) < 100 or '�' in body:
        raise ValueError('Check abstract or provide site.json')
    return body


def pdf_edition(source, expected):
    """Accept only the deposit itself or its reviewed, append-only reading copy."""
    if not expected:
        return 'unpinned'
    data = source.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    if digest == expected:
        return 'deposited'
    entry = LINKED_PDFS.get(source.parent.relative_to(ROOT).as_posix())
    if entry and digest == entry['linked_sha256']:
        size = entry['original_bytes']
        if 0 < size < len(data) and hashlib.sha256(data[:size]).hexdigest() == expected:
            return 'linked'
    return 'changed'


def deposit_edition(source, config):
    """New records pin both files. Older deposits pin the research PDF only."""
    edition = pdf_edition(source, config.get('doi_pdf_sha256'))
    expected = config.get('doi_companion_sha256')
    if expected:
        companion = source.with_name(source.stem + '-companion.pdf')
        if (edition != 'deposited' or not companion.is_file() or
                hashlib.sha256(companion.read_bytes()).hexdigest() != expected):
            return 'changed'
    return edition


def read(folder):
    name = folder.name
    path = folder.relative_to(ROOT).as_posix()
    if not re.fullmatch(r'math-[a-zA-Z0-9-]+/[a-zA-Z0-9_-]+', path):
        raise ValueError(path)
    source = folder / (name + '.pdf')
    config = folder / 'site.json'
    overrides = json.loads(config.read_text()) if config.exists() else {}
    subjects = Subjects.read(folder / 'README.md')
    with pymupdf.open(source) as doc:
        page = doc[0]
        # Older editions sometimes label two primary codes or give an unlabelled list.
        # The catalogue keeps the printed order with the first code as primary.
        match = re.search(r'MSC 2020\. ((?:Primary|Secondary|\d\d[A-Z-]\d\d|[.,; ])+)',
                          ' '.join(page.get_text().split()))
        if match and tuple(re.findall(r'\d\d[A-Z-]\d\d', match[1])) != subjects.codes:
            raise ValueError(f'{path}: README and PDF disagree on MSC2020 codes')
        meta = doc.metadata
        date = overrides.get('date')
        if not date:
            match = re.search(r'\b(\d{1,2} [A-Za-z]+ 20\d\d)\b', page.get_text()[-160:])
            if not match:
                raise ValueError(f'{path}: provide date in site.json')
            date = datetime.strptime(match[1], '%d %B %Y').date().isoformat()
        body = esc(overrides['abstract']) if 'abstract' in overrides else abstract(page)
        pages = len(doc)
    title = overrides.get('title', meta['title'])
    authors = overrides.get('authors', meta['author'].split(' & '))
    keywords = overrides.get('keywords', meta['keywords'])
    doi = overrides.get('doi', '')
    if doi and not re.fullmatch(r'10\.\d{4,9}/[^\s]+', doi):
        raise ValueError(f'{path}: use a bare DOI')
    if doi.lower().startswith('10.5072/'):
        raise ValueError(f'{path}: sandbox DOI forbidden on Pages')
    edition = deposit_edition(source, overrides)
    if edition == 'changed':
        print(f'::warning::{path}: PDF changed. Withholding DOI until the Zenodo version is checked.')
        doi = ''
    zenodo = ''
    record = re.fullmatch(r'10\.5281/zenodo\.(\d+)', doi)
    if record:
        zenodo = 'https://zenodo.org/records/' + record[1]
    if not title or not isinstance(authors, list) or not authors or not all(authors) or not body:
        raise ValueError(f'{path}: missing title, authors or abstract')
    area = AREAS.get(folder.parent.name, folder.parent.name[5:].replace('-', ' ').title())
    return dict(folder=folder, path=path, name=name, source=source, date=datetime.strptime(date,'%Y-%m-%d'),
                title=title, authors=authors, keywords=keywords, doi=doi, zenodo=zenodo, body=body, pages=pages,
                area=area, subjects=subjects, edition=edition)


NAVIGATION = (HERE / 'navigation.js').read_text()
NAV_HASH = base64.b64encode(hashlib.sha256(NAVIGATION.encode()).digest()).decode()
FILTER_VERSION = hashlib.sha256((HERE / 'filter.js').read_bytes()).hexdigest()[:12]
STYLE_VERSION = hashlib.sha256((HERE / 'style.css').read_bytes()).hexdigest()[:12]


def frame(title, path, content, metadata='', script=''):
    prefix = '../../' if path else './'
    return f'''<!doctype html>
<html lang="en"><head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{esc(title)}</title>
<link rel="canonical" href="{BASE}{path}">
<link rel="stylesheet" href="{prefix}style.css?v={STYLE_VERSION}">
<link rel="icon" href="{prefix}mark.svg">
{metadata}
</head><body>
<header><nav><a class="brand" href="{prefix}"><img src="{prefix}mark.svg" width="35" height="35" alt="">Vadim Moldavsky</a>
<a href="https://orcid.org/0009-0003-6223-4785">ORCID ↗</a><a href="{REPO}">GitHub ↗</a></nav></header>
<main>{content}</main>
<footer><a href="{prefix}">Preprint archive</a><a href="mailto:vajsa34@gmail.com">Contact the author ↗</a></footer>
{script}<script>{NAVIGATION}</script></body></html>'''


def has_lab(folder):
    return (folder / 'dashboard.html').is_file()


def publish_resources(p, dest):
    folder = p['folder']
    companion = folder / (p['name'] + '-companion.pdf')
    if companion.is_file():
        shutil.copyfile(companion, dest / companion.name)
    if (folder / GUIDED_COMPANION).is_file():
        guide = dest / GUIDED_COMPANION
        guide.parent.mkdir(exist_ok=True)
        shutil.copyfile(folder / GUIDED_COMPANION, guide)
    if has_lab(folder):
        # Keep the lab's inline scripts, styles and CSP hashes intact.
        html = (folder / 'dashboard.html').read_text()
        nav = '<nav aria-label="Reading">'
        html = html.replace(nav, nav + '<a href="./">← Article</a>', 1)
        def source_link(match):
            if match[2] == GUIDED_COMPANION:
                return match[0]
            return f'{match[1]}{REPO}/blob/main/{p["path"]}/{match[2]}'
        html = re.sub(r'(<a\s+[^>]*?href=")((?:README\.md|src/|tests/|visualizations/)[^"#?]*)',
                      source_link, html)
        # Authorize only the extra navigation script under the lab's existing CSP.
        html = html.replace("script-src ", f"script-src 'sha256-{NAV_HASH}' ", 1)
        html = html.replace('</body>', f'<script>{NAVIGATION}</script></body>', 1)
        (dest / 'dashboard.html').write_text(html)


def buttons(p, catalogue=False):
    prefix = p['path'] + '/' if catalogue else ''
    title = esc(p['title'])
    items = [('primary', p['name'] + '.pdf', 'Main Paper PDF')]
    companion = p['name'] + '-companion.pdf'
    if (p['folder'] / companion).is_file():
        items.append(('companion', companion, 'Companion Paper PDF'))
    if (p['folder'] / GUIDED_COMPANION).is_file():
        items.append(('guide', GUIDED_COMPANION, 'Companion + Guide PDF'))
    if has_lab(p['folder']):
        items.append(('lab', 'dashboard.html', 'Interactive Dashboard'))
    links = []
    for kind, filename, label in items:
        links.append(f'<a class="action {kind}" href="{prefix}{filename}" aria-label="{label} · {title}">{label}</a>')
    return '<div class="actions">' + ''.join(links) + '</div>'


def bibtex_doi(entry, doi):
    # README citations may refer to a previous edition. Export only verified DOIs.
    entry = re.sub(r'(?im)^[ \t]*doi[ \t]*=.*\n', '', entry)
    if not doi:
        return entry
    if not re.fullmatch(r'[A-Za-z0-9./_:()+;-]+', doi):
        raise ValueError('Check DOI before BibTeX export')
    return entry.replace('\n', '\n  doi = {' + doi + '},\n', 1)


def paper(p, target):
    folder, name, path = p['folder'], p['name'], p['path']
    url = BASE + path + '/'
    pdf = name + '.pdf'
    dest = target / path
    dest.mkdir(parents=True)
    shutil.copyfile(p['source'], dest / pdf)
    publish_resources(p, dest)
    date = p['date']
    tags = [('citation_title', p['title']), *[('citation_author', a) for a in p['authors']],
            ('citation_publication_date', date.strftime('%Y/%m/%d')),
            ('citation_abstract_html_url', url), ('citation_pdf_url', url + pdf),
            ('citation_keywords', p['keywords']), ('keywords', p['keywords']),
            ('description', 'Research preprint. ' + p['title'])]
    subject = p['subjects']
    tags.extend(('DC.subject', label(code)) for code in (subject.primary, *subject.secondary))
    tags.extend(('DC.subject', 'MSC2020 ' + code) for code in subject.codes)
    secondary = ' · '.join(esc(label(code)) for code in subject.secondary)
    links = []
    if p['zenodo']:
        links.append(('View on Zenodo', p['zenodo']))
    if (folder / 'src/lean/results.csv').exists():
        links.append(('Lean proof index', f'{REPO}/blob/main/{path}/src/lean/results.csv'))
    links.append(('Project files', f'{REPO}/tree/main/{path}'))
    if p['doi']:
        tags.append(('citation_doi', p['doi']))
        links.append(('DOI ' + p['doi'], 'https://doi.org/' + quote(p['doi'])))
    metadata = '\n'.join(f'<meta name="{key}" content="{esc(value)}">' for key, value in tags if value)
    resources = ''.join(f'<a href="{link}">{esc(label)} <span>↗</span></a>' for label, link in links)
    authors = esc(' & '.join(p['authors']))
    credit = '<small>Codex provided AI assistance.</small>' if 'Codex' in authors else ''
    citation = ''
    readme = folder / 'README.md'
    if readme.exists():
        bib = re.search(r'^@\w+\{.*?^\}', readme.read_text(), re.M | re.S)
        if bib:
            entry = bibtex_doi(bib[0], p['doi'])
            (dest / 'citation.bib').write_text(entry + '\n')
            citation = f'''<details><summary>Cite this preprint · BibTeX</summary>
<pre>{esc(entry)}</pre><a download href="citation.bib">Download BibTeX ↓</a></details>'''
    note = ''
    if p['doi'] and p['edition'] == 'linked':
        note = '<small>The DOI identifies the archived version. This reading copy uses indigo accents and adds project links after the references.</small>'
    content = f'''<article>
<a class="back" href="../../">← All preprints</a>
<div class="label">{esc(p['area'])} &nbsp; / &nbsp; {date:%d %B %Y}</div>
<h1>{esc(p['title'])}</h1>
<div class="byline">{authors}</div>{credit}
<div class="columns"><aside>
{buttons(p)}
{resources}{note}</aside>
<section><h2>Abstract</h2><p>{p['body']}</p>
<div class="terms"><b>Keywords</b> &nbsp; {esc(p['keywords'])}</div>
<dl class="classification">
<dt>Primary Subject</dt><dd><a href="../../?subject={subject.primary}#archive">{esc(label(subject.primary))}</a></dd>
<dt>Secondary Subjects</dt><dd>{secondary}</dd>
<dt><a href="https://msc2020.org/">MSC2020 ↗</a></dt><dd>Primary {subject.codes[0]} · Secondary {', '.join(subject.codes[1:])}</dd>
</dl>
{citation}</section></div></article>'''
    (dest / 'index.html').write_text(frame(p['title'], path + '/', content, metadata))


def catalogue(papers):
    counts = Counter(p['subjects'].primary for p in papers)
    rows = []
    for p in papers:
        href = p['path'] + '/'
        date = p['date']
        record = ''
        if p['zenodo']:
            record = f'<i>·</i> <a class="zenodo" href="{p["zenodo"]}">Zenodo ↗</a>'
        subject = p['subjects']
        keywords = ' '.join([p['keywords'], p['area'], *(label(c) for c in subject.secondary), *subject.codes])
        rows.append(f'''<li data-subject="{subject.primary}" data-keywords="{esc(keywords)}">
<time datetime="{date:%Y-%m-%d}">{date:%d %b %Y}</time>
<div><a class="title" href="{href}">{esc(p['title'])}</a><small><span class="subject">{esc(label(subject.primary))}</span> <i>·</i> {p['pages']} pages {record}</small></div>
{buttons(p, catalogue=True)}</li>''')
    options = []
    for group, choices in GROUPS.items():
        items = [f'<option value="{code}">{esc(label(code))} ({counts[code]})</option>'
                 for code in choices if counts[code]]
        if items:
            options.append(f'<optgroup label="{esc(group)}">{"".join(items)}</optgroup>')
    content = f'''<div class="hero">
<div><div class="label">Independent research</div>
<h1>Mathematical<br><em>Preprints</em></h1></div>
<img src="orbit.svg" alt=""></div>
<section id="archive">
<div class="tools"><h2>Publications <span id="count" aria-live="polite">{len(rows)}</span></h2>
<div hidden id="filters"><label><svg width="20" height="20" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" aria-hidden="true"><circle cx="10" cy="10" r="7"/><path d="M15 15l6 6"/></svg>
<input type="search" placeholder="Search titles, subjects or MSC" aria-label="Search titles, keywords, subjects or MSC codes"></label>
<select aria-label="Primary Subject"><option value="">Primary Subject</option>{''.join(options)}</select></div></div>
<ul>{''.join(rows)}</ul>
<p hidden id="empty">No matching preprints. <button>Clear filters</button></p>
</section>'''
    if any(p['zenodo'] for p in papers):
        content += '<p><a class="zenodo" download href="zenodo.csv">Download Zenodo links and DOIs (CSV) ↓</a></p>'
    return frame('Mathematical Preprints · Vadim Moldavsky', '', content,
                 script=f'<script src="filter.js?v={FILTER_VERSION}"></script>')


def write_zenodo_csv(target, papers):
    rows = [('Title', 'Zenodo', 'DOI', 'Article')]
    rows.extend((p['title'], p['zenodo'], p['doi'], BASE + p['path'] + '/')
                for p in papers if p['zenodo'])
    # Calc can import with its string delimiter disabled. Keep commas in titles
    # separate from the field delimiter and retain the original format for scripts.
    for name, delimiter, ending in [('zenodo.csv', ';', '\r\n'), ('zenodo-comma.csv', ',', '\n')]:
        with (target / name).open('w', encoding='utf-8-sig', newline='') as stream:
            csv.writer(stream, delimiter=delimiter, lineterminator=ending).writerows(rows)


def build(target):
    if target.exists() and any(target.iterdir()):
        raise ValueError('Use an empty output directory')
    target.mkdir(parents=True, exist_ok=True)
    papers = []
    for folder in sorted(ROOT.glob('math-*/*')):
        if not folder.is_dir():
            continue
        if not (folder / (folder.name + '.pdf')).exists():
            if list(folder.glob('*.pdf')) or (folder / 'site.json').exists():
                raise ValueError(f'Missing {folder.name}.pdf in {folder}')
            continue
        print(folder.relative_to(ROOT))
        p = read(folder)
        paper(p, target)
        papers.append(p)
    if not papers:
        raise ValueError('No manuscripts found')
    papers.sort(key=lambda p: (-p['date'].toordinal(), p['title']))
    write_zenodo_csv(target, papers)
    (target / 'index.html').write_text(catalogue(papers))
    for asset in ['style.css', 'filter.js', 'mark.svg', 'orbit.svg']:
        shutil.copyfile(HERE / asset, target / asset)
    sitemap = ET.Element('urlset', xmlns='http://www.sitemaps.org/schemas/sitemap/0.9')
    for path in [''] + [p['path'] + '/' for p in papers]:
        ET.SubElement(ET.SubElement(sitemap, 'url'), 'loc').text = BASE + path
    ET.ElementTree(sitemap).write(target / 'sitemap.xml', encoding='utf-8', xml_declaration=True)
    print(f'Built {len(papers)} preprint pages.')


if __name__ == '__main__':
    build(Path(sys.argv[1]))
