"""Browser regression for a running Pages preview. Usage: python test_filters.py BASE_URL."""
from pathlib import Path
import shutil
import sys
from urllib.parse import parse_qs, urlsplit

from playwright.sync_api import sync_playwright

from subjects import Subjects

ROOT = Path(__file__).resolve().parents[1]


def check(base):
    entries = {f.parent.relative_to(ROOT).as_posix() + '/': Subjects.read(f.parent / 'README.md')
               for f in ROOT.glob('math-*/*/*.pdf') if f.parent.name == f.stem}
    primaries = {entry.primary for entry in entries.values()}
    with sync_playwright() as pw:
        browser = pw.chromium.launch(executable_path=shutil.which('chromium'))
        page = browser.new_page()
        page.goto(base.rstrip('/') + '/#archive')
        select = page.get_by_label('Primary Subject', exact=True)
        search = page.locator('#filters input')
        trigger = page.locator('#filters button')

        def choose(code):
            trigger.click()
            select.locator(f'option[value="{code}"]').click()
            assert not select.is_visible()

        def expect(paths):
            actual = page.locator('li:visible .title').evaluate_all(
                "items => items.map(a => a.getAttribute('href'))")
            assert sorted(actual) == sorted(paths), (select.input_value(), search.input_value(), actual)
            assert page.locator('#count').inner_text() == str(len(actual))

        expect(entries)
        # A second click or search.fill() would hide regressions in focus transfer.
        for target in (search, page.locator('#filters svg')):
            trigger.click()
            assert select.is_visible()
            target.click()
            page.keyboard.type('coupling')
            assert search.input_value() == 'coupling' and not select.is_visible()
            search.clear()
        trigger.click()
        page.keyboard.press('Escape')
        assert not select.is_visible()
        for code in sorted(primaries):
            choose(code)
            assert parse_qs(urlsplit(page.url).query)['subject'] == [code]
            expect(path for path, item in entries.items() if item.primary == code)
        choose('')
        for code in sorted({c for item in entries.values() for c in (*item.codes, *item.secondary)}):
            search.fill(code)
            expect(path for path, item in entries.items() if code in (item.primary, *item.secondary, *item.codes))
        search.fill('no-match-for-this-publication-filter')
        expect([])
        page.locator('#empty button').click()
        expect(entries)
        browser.close()
    print(f'Checked {len(entries)} preprints in {len(primaries)} primary subjects.')


if __name__ == '__main__':
    check(sys.argv[1])
