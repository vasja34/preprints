"""Convert verified CAS abstracts to Zenodo's restricted HTML with MathJax."""
from hashlib import sha256
from html import escape
import json
from pathlib import Path
import re

from markdown_it import MarkdownIt

from build import BASE, REPO, ROOT
from subjects import Subjects


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return sha256(data).hexdigest()


def article_links(path):
    require(re.fullmatch(r'math-[A-Za-z0-9-]+/[a-z][a-z0-9-]*', path), 'Invalid article path')
    return f'{REPO}/tree/main/{path}', f'{BASE}{path}/'


def render(text):
    """Shield math before Markdown handles escapes, emphasis or HTML entities."""
    expressions = []
    require('ZENDOMATH' not in text, 'Reserved marker in abstract')
    delimiters = {'$$': '$$', '$': '$', r'\(': r'\)', r'\[': r'\]'}
    parts = []
    start = 0
    opening = re.compile(r'(?<!\\)(?:\$\$?|\\[\(\[])')
    while match := opening.search(text, start):
        close = delimiters[match[0]]
        end = re.compile(r'(?<!\\)' + re.escape(close)).search(text, match.end())
        require(end is not None, 'Unclosed math delimiter in abstract')
        parts.extend([text[start:match.start()], f'ZENDOMATH{len(expressions)}END'])
        formula = text[match.end():end.start()]
        require(formula.strip() and not re.search(
            r'\\(?:href|url|class|style|cssId|require|input|include|html\w*)\b', formula),
            'Unsupported command or empty formula')
        left, right = (r'\[', r'\]') if close in ('$$', r'\]') else (r'\(', r'\)')
        expressions.append(escape(left + formula + right, quote=False))
        start = end.end()
    parts.append(text[start:])
    prose = ''.join(parts).replace('~', ' ').replace(r'\%', '%').replace(r'\&', '&')
    prose = prose.replace(r'\,', ' ').replace(r'\ ', ' ').replace(r'\@', '')
    for command, mark in [('emph', '*'), ('textit', '*'), ('textbf', '**'), ('texttt', '`')]:
        prose = re.sub(r'\\' + command + r'\{([^{}]*)\}', lambda m: mark+m[1]+mark, prose)
    require(not re.search(r'\\[A-Za-z]+|\\[\]\)]', prose), 'Unresolved LaTeX outside math')
    md = MarkdownIt('commonmark', {'html': False}).enable('table')
    tokens = md.parse(prose)
    for item in tokens:
        for token in [item, *(item.children or [])]:
            require(token.type not in ('image', 'hr', 'html_block', 'html_inline'),
                    'Unsupported Zenodo markup')
            if token.type == 'link_open':
                url = token.attrGet('href')
                require(url.startswith(('https://', 'http://')) and 'ZENDOMATH' not in url,
                        'Use absolute web links outside math')
            if token.type in ('heading_open', 'heading_close'):
                token.tag = 'p'
            if token.tag in ('th', 'td'):
                token.attrs.pop('style', None)
    html = md.renderer.render(tokens, md.options, {}).strip()
    for i, formula in enumerate(expressions):
        marker = f'ZENDOMATH{i}END'
        require(html.count(marker) == 1, 'Math lost while rendering Markdown')
        html = html.replace(marker, formula)
    require(html, 'Empty abstract')
    return html


def prepare(path, printed, *, original=False, note='', sandbox=True, root=ROOT):
    github, site = article_links(path)
    folder = root/path
    slug = folder.name
    meta = json.loads((printed/'edition.json').read_text())
    require(meta['slug'] == slug and meta.get('archive_area', folder.parent.name) == folder.parent.name,
            'Edition belongs to another article')
    require(meta['credit']['author'] == 'Vadim Moldavsky' and
            meta['credit']['orcid'].endswith('/0009-0003-6223-4785'), 'Review creator identity')
    receipt, bodies, files, originals = [], [], {}, {}
    for field, suffix in [('research_pdf', '.pdf'), ('companion_pdf', '-companion.pdf')]:
        name = slug + suffix
        require(meta[field] == name, 'Unexpected PDF filename')
        source = Path('tex')/Path(name).with_suffix('.abs')
        body = (printed/source).read_bytes()
        paper = (printed/name).read_bytes()
        require(paper.startswith(b'%PDF-') and not (folder/name).is_symlink(), 'Invalid PDF')
        for data, relative in [(paper, name), (body, source.as_posix())]:
            receipt.append(f'{digest(data)}  {relative}\n')
        local = (folder/name).read_bytes()
        # Reviewed historical PDFs have two append-only revisions (links and color).
        require(local.startswith(paper), f'{name} does not match this print')
        if local != paper:
            import pymupdf
            with pymupdf.open(stream=paper, filetype='pdf') as old, pymupdf.open(folder/name) as new:
                appendix = f'GitHub\n{github}\nWebsite\n{site}\n'
                require(len(old) == len(new) and old.metadata['title'] == new.metadata['title']
                        and all(b.get_text() in (a.get_text(), a.get_text()+appendix)
                                for a, b in zip(old, new)),
                        'Reading copy differs from the approved text')
        files[name] = paper if original else local
        originals[name] = paper
        bodies.append(render(body.decode('utf-8')))
    require(''.join(receipt) == (printed/'abstracts.sha256').read_text(), 'Stale CAS receipt')
    subjects = Subjects.read(folder/'README.md')
    sections = ['<p><strong>Main Paper</strong></p>', bodies[0],
                '<p><strong>Illustrated Companion</strong> — ' + escape(meta['companion']) + '</p>', bodies[1]]
    if note.strip():
        sections.append(render(note))
    sections.extend(f'<p><strong>{label}</strong> <a href="{url}">{url}</a></p>'
                    for label, url in [('GitHub', github), ('Website', site)])
    metadata = {
        'title': ('[Sandbox test] ' if sandbox else '') + meta['title'],
        'description': '\n'.join(sections),
        'upload_type': 'publication', 'publication_type': 'preprint',
        'creators': [{'name': 'Moldavsky, Vadim', 'orcid': '0009-0003-6223-4785'}],
        'publication_date': meta['date'], 'access_right': 'open', 'license': 'cc-by-4.0',
        'keywords': [subjects.primary, *subjects.secondary, *('MSC2020 '+c for c in subjects.codes)],
        'related_identifiers': [
            {'identifier': github, 'relation': 'isSupplementedBy', 'scheme': 'url'},
            {'identifier': site, 'relation': 'isDescribedBy', 'scheme': 'url'}]}
    return metadata, files, originals
