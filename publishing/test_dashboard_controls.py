"""Measure the offline Reader Labs. Run with optional Playwright browser names."""
from pathlib import Path
import shutil
import sys

from playwright.sync_api import sync_playwright


ROOT = Path(__file__).resolve().parents[1]
WIDTHS = (1505, 1366, 1212, 1111, 1110, 960, 768, 680, 580, 430, 390, 360, 320)

MEASURE = """() => {
  const selector = 'button, select, input:not([type]), input[type=text], input[type=number]';
  const rows = new Map(), problems = [];
  let count = 0;
  for (const el of document.querySelectorAll('main :is(' + selector + ')')) {
    const box = el.getBoundingClientRect();
    if (!box.width || !box.height) continue;
    count++;
    const name = el.id || el.textContent.trim().slice(0, 24) || el.tagName;
    if (box.height < 43.5 || (el.tagName !== 'BUTTON' && box.height > 44.5))
      problems.push([name, 'height', box.height]);
    if (el.tagName === 'BUTTON' && (el.scrollWidth > el.clientWidth + 1 ||
                                    el.scrollHeight > el.clientHeight + 1))
      problems.push([name, 'clipped text']);

    // Compare the actual controls, skipping the extra height of a caption.
    const group = (el.closest('label') || el).parentElement;
    if (!rows.has(group)) rows.set(group, []);
    const peers = rows.get(group);
    for (const peer of peers) {
      const xGap = Math.max(box.left - peer.right, peer.left - box.right);
      const yGap = Math.max(box.top - peer.bottom, peer.top - box.bottom);
      if (Math.max(xGap, yGap) < 1) problems.push([peer.name, name, 'touching']);
      if (yGap < -1 && (Math.abs(box.top - peer.top) > 0.5 ||
                        Math.abs(box.bottom - peer.bottom) > 0.5))
        problems.push([peer.name, name, 'uneven row', box.top - peer.top, box.height - peer.height]);
    }
    peers.push({name, ...box.toJSON()});
  }
  if (document.documentElement.scrollWidth > innerWidth) problems.push('horizontal overflow');
  return {count, problems};
}"""


def check(engine, dashboards):
    options = {'executable_path': shutil.which('chromium')} if engine.name == 'chromium' else {}
    browser = engine.launch(**options)
    page = browser.new_page(offline=True)
    errors = []
    page.on('pageerror', lambda error: errors.append(str(error)))
    total = 0
    for path in dashboards:
        page.goto(path.as_uri())
        page.evaluate("document.querySelectorAll('main details').forEach(d => d.open = true)")
        for width in WIDTHS:
            page.set_viewport_size({'width': width, 'height': 900})
            result = page.evaluate(MEASURE)
            assert result['count'] and not result['problems'] and not errors, (
                engine.name, path.parent.name, width, result, errors)
            total += result['count']
    browser.close()
    print(f'{engine.name} checked {len(dashboards)} dashboards at {len(WIDTHS)} widths '
          f'({total} control measurements).')


if __name__ == '__main__':
    dashboards = sorted(ROOT.glob('math-*/*/dashboard.html'))
    assert dashboards, 'No dashboards found'
    with sync_playwright() as pw:
        for name in sys.argv[1:] or ['chromium']:
            check(getattr(pw, name), dashboards)
