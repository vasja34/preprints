"""Zenodo deposit lifecycle. Only the two fixed HTTPS hosts can receive credentials."""
from hashlib import md5
from html.parser import HTMLParser
from http.client import HTTPSConnection
import json
import os
import re
import time
from urllib.parse import quote, urlsplit

from zenodo_description import digest, require

DEPOSITS = '/api/deposit/depositions'
HOSTS = {'sandbox': 'sandbox.zenodo.org', 'production': 'zenodo.org'}
DOWNLOAD_HOSTS = {'sandbox.zenodo.org': 'zenodo-download-test.cern.ch',
                  'zenodo.org': 'zenodo-download.cern.ch'}


def credential(root, environment):
    key = 'ZENODO_SANDBOX_TOKEN' if environment == 'sandbox' else 'ZENODO_ACCESS_TOKEN'
    token = os.environ.get(key)
    if not token and (root/'.env').is_file():
        require(not (root/'.env').is_symlink(), 'Use a regular .env file')
        matches = re.findall(r'(?m)^[ \t]*(?:export[ \t]+)?'+key+r'[ \t]*=[ \t]*([^\r\n]*)',
                             (root/'.env').read_text())
        require(len(matches) <= 1, f'Duplicate {key}')
        if matches:
            token = matches[0].split('#', 1)[0].strip().strip('"\'')
    require(token and token.isascii() and token.isprintable() and not re.search(r'\s', token),
            f'Set {key} for {HOSTS[environment]}')
    return token


class APIError(Exception):
    def __init__(self, method, code, details=''):
        self.code = code
        super().__init__(f'Zenodo {method} returned HTTP {code}. {details}')


class API:
    def __init__(self, environment, token):
        self.host = HOSTS[environment]
        self.token = token

    def local_path(self, url):
        location = urlsplit(url)
        require(location.scheme == 'https' and location.netloc == self.host and
                not location.query and not location.fragment and
                re.fullmatch(r'/api/[A-Za-z0-9/_-]+', location.path), 'Unexpected Zenodo URL')
        return location.path

    def request(self, method, path, body=None, *, download=False, invenio=False):
        require(path.startswith('/api/') and '..' not in path, 'Invalid API path')
        headers = {'User-Agent': 'Preprints/1.0 (+https://github.com/vasja34/preprints)'}
        if not download:
            headers['Authorization'] = 'Bearer '+self.token
        if invenio:
            headers['Accept'] = 'application/vnd.inveniordm.v1+json'
        if isinstance(body, bytes):
            headers['Content-Type'] = 'application/octet-stream'
        elif body is not None:
            headers['Content-Type'] = 'application/json'
            body = json.dumps(body).encode()
        # Never redirect credentials or automatically retry a mutation.
        conn = HTTPSConnection(self.host, timeout=90)
        try:
            conn.request(method, path, body=body, headers=headers)
            res = conn.getresponse()
            data = res.read()
        finally:
            conn.close()
        if download and method == 'GET' and res.status in (301, 302, 303, 307, 308):
            target = urlsplit(res.getheader('Location', ''))
            require(target.scheme == 'https' and target.netloc == DOWNLOAD_HOSTS[self.host]
                    and target.path.startswith('/') and not target.fragment,
                    'Unexpected Zenodo download destination')
            # The signed URL is short-lived. Keep it out of the log and journal.
            conn = HTTPSConnection(target.netloc, timeout=90)
            try:
                conn.request('GET', target.path + ('?' + target.query if target.query else ''))
                res = conn.getresponse()
                data = res.read()
            finally:
                conn.close()
        if res.status not in (200, 201, 202, 204):
            reason = {401: 'Check the token for this environment.',
                      403: 'Check account and deposit:write / deposit:actions permissions.',
                      429: 'Wait for the Zenodo rate limit to reset.'}.get(res.status, '')
            if res.status in (400, 422):
                # Show only field names. Do not echo private payloads or credentials.
                try:
                    errors = json.loads(data).get('errors', [])
                    reason = ', '.join(i['field'] for i in errors
                                       if re.fullmatch(r'[\w.\[\]-]+', i.get('field', '')))
                except (ValueError, AttributeError, TypeError):
                    pass
            raise APIError(method, res.status, reason)
        if download:
            return data
        return json.loads(data) if data else {}


class Content(HTMLParser):
    def __init__(self, text):
        super().__init__()
        self.words, self.urls = [], []
        self.feed(text)
        self.close()

    def handle_starttag(self, tag, attrs):
        if tag == 'a':
            self.urls.append(dict(attrs).get('href'))

    def handle_data(self, data):
        self.words.extend(data.split())


def verify_metadata(actual, expected):
    require(actual['title'] == expected['title'], 'Zenodo title differs')
    remote = Content(actual['description'])
    local = Content(expected['description'])
    require(remote.words == local.words and remote.urls == local.urls,
            'Zenodo altered the abstract, math or links. Inspect the draft before publishing.')
    require(set(expected['keywords']) <= set(actual.get('keywords', [])), 'Missing keywords')
    require(actual.get('custom', {}).get('code:codeRepository') == expected['custom']['code:codeRepository'],
            'Missing or incorrect Repository URL')
    references = actual.get('references', [])
    require(all(ref in references for ref in expected['references']), 'Missing entry in References')
    site = expected['references'][-1]
    require(sum(ref.strip().rstrip('/') == site.rstrip('/') for ref in references) == 1,
            'Duplicate article URL in References')
    links = {i['identifier'] for i in actual.get('related_identifiers', [])}
    require(all(i['identifier'] in links for i in expected.get('related_identifiers', [])),
            'Missing related identifier')


def inventory(data):
    return {f.get('filename') or f['key']: f for f in data.get('files', [])}


def matches(info, data):
    return (info['checksum'].removeprefix('md5:') == md5(data, usedforsecurity=False).hexdigest()
            and int(info.get('filesize', info.get('size', -1))) == len(data))


def same_files(record, files):
    stored = inventory(record)
    return stored.keys() == files.keys() and all(matches(stored[n], b) for n,b in files.items())


def main_pdf(files):
    """Accept just the two reader PDFs. Never rely on Zenodo's alphabetical order."""
    for name in files:
        if (re.fullmatch(r'[a-z][a-z0-9-]*\.pdf', name)
                and set(files) == {name, name[:-4]+'-companion.pdf'}):
            return name
    raise ValueError('Expected only slug.pdf and slug-companion.pdf')


def select_preview(api, record_id, files):
    """The legacy deposit schema omits the default preview. Use the Invenio draft."""
    path = '/api/records/'+numeric(record_id)+'/draft'
    main = main_pdf(files)
    draft = api.request('GET', path, invenio=True)
    require(draft['is_draft'] and numeric(draft['id']) == str(record_id), 'Unexpected preview draft')
    listing = draft['files']
    require(listing['enabled'] and listing['entries'].keys() == files.keys()
            and all(matches(listing['entries'][n], data) for n, data in files.items()),
            'Preview files differ from the approved PDF pair')
    if listing.get('default_preview') == main:
        return
    fields = ('metadata', 'custom_fields', 'access', 'pids')
    payload = {key: draft[key] for key in fields if key in draft}
    payload['files'] = {'enabled': True, 'default_preview': main}
    api.request('PUT', path, payload, invenio=True)
    saved = api.request('GET', path, invenio=True)
    require(saved['files'].get('default_preview') == main, 'Zenodo did not save the Main Paper preview')
    require(all(saved.get(k) == draft.get(k) for k in fields),
            'Record metadata changed while selecting the preview')


def merge(existing, desired, action):
    if action == 'create':
        return dict(desired, prereserve_doi=True)
    # Let Zenodo manage all DOI and version relationships. Keep author corrections,
    # funding, licenses, communities, notes and unrelated resources.
    updated = dict(existing)
    for key in ('doi', 'prereserve_doi', 'conceptdoi', 'relations'):
        updated.pop(key, None)
    updated.update(title=desired['title'], description=desired['description'])
    if action == 'version':
        updated.update(publication_date=desired['publication_date'],
                       prereserve_doi=True)
    github = desired['custom']['code:codeRepository']
    site = desired['references'][-1]
    updated['custom'] = {**existing.get('custom', {}), **desired['custom']}
    updated['references'] = [ref for ref in existing.get('references', [])
                             if ref.strip().rstrip('/') != site.rstrip('/')] + [site]
    # Remove only the two relationships the earlier publisher generated.
    if 'related_identifiers' in existing:
        old = {(github, 'isSupplementedBy'), (site, 'isDescribedBy')}
        updated['related_identifiers'] = [
            item for item in existing['related_identifiers']
            if (item['identifier'], item.get('relation')) not in old]
    updated['keywords'] = list(dict.fromkeys([*existing.get('keywords', []), *desired['keywords']]))
    return updated


def numeric(value):
    require(re.fullmatch(r'[1-9]\d*', str(value)), 'Invalid Zenodo record id')
    return str(value)


def begin(api, action, parent, files, originals, journal):
    if action == 'create':
        journal()
        return numeric(api.request('POST', DEPOSITS, {})['id'])
    path = DEPOSITS+'/'+numeric(parent)
    current = api.request('GET', path)
    require(current.get('submitted') and current.get('state') == 'done',
            'The source must be published and have no pending edits')
    require(inventory(current).keys() == files.keys(), 'Different article or extra deposit files')
    if action == 'edit':
        require(same_files(current, files) or same_files(current, originals),
                'Published PDFs differ. Use version for changed files.')
        journal()
        api.request('POST', path+'/actions/edit')
        return str(parent)
    require(action == 'version' and not same_files(current, files),
            'Use edit when the PDFs have not changed')
    journal()
    result = api.request('POST', path+'/actions/newversion')
    draft = api.local_path(result['links']['latest_draft'])
    match = re.fullmatch(r'/api/(?:deposit/depositions/(\d+)|records/(\d+)/draft)', draft)
    require(match, 'Check latest_draft in Zenodo')
    record = numeric(match[1] or match[2])
    require(record != str(parent), 'Version must have a distinct record id')
    return record


def reserved_doi(api, draft):
    # Sandbox may use a provisional production prefix until the record is public.
    reservation = draft.get('metadata', {}).get('prereserve_doi')
    doi = reservation.get('doi') if isinstance(reservation, dict) else None
    prefixes = ['10.5281', '10.5072'] if api.host == HOSTS['sandbox'] else ['10.5281']
    require(doi in {f"{prefix}/zenodo.{numeric(draft['id'])}" for prefix in prefixes},
            'Missing or incorrect Zenodo DOI reservation')
    return doi


def draft_dates(api, record_id):
    """The legacy API can return only a date type for a single-day event."""
    draft = api.request('GET', '/api/records/'+numeric(record_id)+'/draft', invenio=True)
    dates = []
    for item in draft['metadata']['dates']:
        value = item['date']
        require(re.fullmatch(r'\d{4}-\d{2}-\d{2}', value), 'Review partial dates or ranges in Zenodo')
        entry = dict(type=item['type']['id'], date=value, start=value, end=value)
        if item.get('description'):
            entry['description'] = item['description']
        dates.append(entry)
    return dates


def prepare_draft(api, record_id, action, metadata, files, originals):
    path = DEPOSITS+'/'+numeric(record_id)
    draft = api.request('GET', path)
    require(numeric(draft['id']) == str(record_id) and draft['state'] in ('unsubmitted', 'inprogress'),
            'Expected a writable draft')
    stored = inventory(draft)
    require(stored.keys() <= files.keys(), 'Unexpected files in draft')
    desired = merge(draft.get('metadata', {}), metadata, action)
    dates = desired.get('dates', [])
    restore_dates = any(not d.get('start') and not d.get('date') for d in dates)
    if restore_dates:
        desired['dates'] = draft_dates(api, record_id)
        require([d['type'] for d in dates] == [d['type'] for d in desired['dates']],
                'Check the date types in Zenodo')
    if action == 'edit':
        require(same_files(draft, files) or same_files(draft, originals), 'Metadata edit cannot change files')
        if same_files(draft, originals):
            files = originals
    else:
        require(not draft.get('submitted'), 'Cannot replace files of a submitted deposition')
        if action == 'version' or not isinstance(draft.get('metadata', {}).get('prereserve_doi'), dict):
            api.request('PUT', path, {'metadata': desired})
            draft = api.request('GET', path)
        reservation = reserved_doi(api, draft)
        bucket = api.local_path(draft['links']['bucket'])
        require(re.fullmatch(r'/api/files/[\w-]+', bucket), 'Unexpected file bucket')
        for name, data in files.items():
            if name in stored:
                if matches(stored[name], data):
                    continue
                file_id = str(stored[name]['id'])
                require(re.fullmatch(r'[\w-]+', file_id), 'Unexpected file id')
                api.request('DELETE', path+'/files/'+file_id)
            info = api.request('PUT', bucket+'/'+quote(name), data)
            require(matches(info, data), f'Bad upload checksum for {name}')
    api.request('PUT', path, {'metadata': desired})
    select_preview(api, record_id, files)
    saved = api.request('GET', path)
    if restore_dates:
        require(draft_dates(api, record_id) == desired['dates'], 'Zenodo changed the original dates')
    if action != 'edit':
        require(reserved_doi(api, saved) == reservation, 'DOI reservation changed')
    verify_metadata(saved['metadata'], desired)
    require(same_files(saved, files), 'Draft file verification failed')
    return saved


def verify_public(api, record_id, metadata, files, originals, action):
    path = '/api/records/'+numeric(record_id)
    for attempt in range(6):
        try:
            record = api.request('GET', path)
            verify_metadata(record['metadata'], metadata)
            public = api.request('GET', path, invenio=True)
            require(public['files'].get('default_preview') == main_pdf(files),
                    'The published preview must be the Main Paper')
            break
        except (APIError, ValueError) as exc:
            if attempt == 5 or (isinstance(exc, APIError) and exc.code != 404):
                raise
            time.sleep(2 ** attempt)
    require(numeric(record['id']) == str(record_id), 'Wrong publication id')
    prefix = '10.5072' if api.host == HOSTS['sandbox'] else '10.5281'
    require(record['doi'] == f'{prefix}/zenodo.{record_id}', 'Expected a Zenodo version DOI')
    if action == 'edit' and same_files(record, originals):
        files = originals
    require(same_files(record, files), 'Published file inventory differs')
    for name, data in files.items():
        copy = api.request('GET', path+'/files/'+quote(name)+'/content', download=True)
        require(digest(copy) == digest(data), 'Published PDF differs from approved bytes')
    return record, files
