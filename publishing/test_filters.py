"""Browser regression for a running Pages preview. Usage: python test_filters.py BASE_URL."""
from pathlib import Path
import shutil
import sys
from urllib.parse import parse_qs, urlsplit

from playwright.sync_api import sync_playwright

from subjects import Subjects

ROOT = Path(__file__).resolve().parents[1]


def check_focus(browser, base, *, touch=False, legacy=False):
    page = browser.new_page(has_touch=touch, viewport={'width': 390 if touch else 1280, 'height': 800})
    if legacy:
        page.add_init_script('delete HTMLElement.prototype.showPopover')
    page.goto(base.rstrip('/') + '/#archive')
    trigger = page.locator('#filters button')
    select = page.get_by_label('Primary Subject', exact=True)
    search = page.locator('#filters input')
    assert trigger.count() == 1, 'Native dropdowns capture the first outside click'
    open_list = trigger.tap if touch else trigger.click
    press = page.touchscreen.tap if touch else page.mouse.click
    for target in (search, page.locator('#filters svg')):
        open_list()
        assert select.is_visible()
        # One physical action at the target coordinates. No retries or focus helpers.
        rect = target.bounding_box()
        press(rect['x'] + rect['width'] / 2, rect['y'] + rect['height'] / 2)
        page.keyboard.type('coupling')
        assert search.input_value() == 'coupling' and not select.is_visible()
        assert search.evaluate('input => input === document.activeElement')
        assert trigger.get_attribute('aria-expanded') == 'false'
        search.clear()
    open_list()
    page.keyboard.press('Shift+Tab')
    assert not select.is_visible() and search.evaluate('input => input === document.activeElement')
    open_list()
    page.keyboard.press('Escape')
    assert not select.is_visible() and trigger.evaluate('button => button === document.activeElement')
    page.close()


def check_buttons(browser, base):
    """Compare each catalogue layout with the corresponding article controls."""
    page = browser.new_page()
    page.goto(base)
    samples = page.locator('li').evaluate_all("""rows => Object.values(Object.fromEntries(
        rows.map(row => [row.querySelectorAll('.action').length, row.querySelector('.title').href])
    ))""")
    for width in (320, 390, 900, 1280):
        page.set_viewport_size({'width': width, 'height': 800})
        size = None
        for url in [base, *samples]:
            page.goto(url)
            groups = page.locator('.actions').evaluate_all("""groups => groups.map(group =>
                Array.from(group.children, link => link.getBoundingClientRect().toJSON()))""")
            assert groups, url
            for buttons in groups:
                first = buttons[0]
                size = size or (first['width'], first['height'])
                for i, box in enumerate(buttons):
                    assert abs(box['width'] - size[0]) < 1 and abs(box['height'] - size[1]) < 1, (url, width)
                    assert box['x'] == buttons[i % 2]['x'] and box['right'] <= width, (url, width)
                    assert box['y'] == buttons[i - i % 2]['y'], (url, width)
                    if i % 2:
                        assert box['x'] > first['right'], (url, width)
                    if i >= 2:
                        assert box['y'] > first['bottom'], (url, width)
    page.close()


def check(base):
    entries = {f.parent.relative_to(ROOT).as_posix() + '/': Subjects.read(f.parent / 'README.md')
               for f in ROOT.glob('math-*/*/*.pdf') if f.parent.name == f.stem}
    primaries = {entry.primary for entry in entries.values()}
    with sync_playwright() as pw:
        browser = pw.chromium.launch(executable_path=shutil.which('chromium'))
        check_buttons(browser, base)
        check_focus(browser, base)
        check_focus(browser, base, legacy=True)
        check_focus(browser, base, touch=True)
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
