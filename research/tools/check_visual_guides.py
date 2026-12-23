"""Browser smoke tests for the visual guide, run against a served copy of the site.

Install Python Playwright with Chromium, serve the repo root on port 8123
and run python research/tools/check_visual_guides.py. Pass a base URL for
a deployed copy. Optional following arguments restrict the reader slugs.
"""
import asyncio
import os
from pathlib import Path
import sys

from playwright.async_api import async_playwright

ROOT = Path(__file__).resolve().parents[2]
BASE = sys.argv[1].rstrip("/") if len(sys.argv) > 1 else "http://localhost:8123"


async def check(browser, slug):
    page = await browser.new_page(viewport={"width": 320, "height": 720}, reduced_motion="reduce")
    errors = []
    page.on("pageerror", lambda error: errors.append(str(error)))
    try:
        await page.goto(f"{BASE}/read/{slug}.html", wait_until="domcontentloaded")
        await page.wait_for_function("document.querySelector('.vg select')?.options.length > 1",
                                     timeout=60000)
        await page.locator(".vg-open").click()
        count = await page.evaluate("""() => {
          const dialog = document.querySelector('dialog.vg');
          const get = selector => dialog.querySelector(selector);
          const menu = get('select');
          function fits() {
            const box = get('.vg-scroll');
            if (!dialog.open || box.scrollWidth > box.clientWidth + 2) {
              throw Error('Missing or overflowing picture: ' + menu.value);
            }
          }
          for (let i = 0; i < 4; i++) {
            fits();
            if (!get('.vg-words p').textContent || !get('.vg-stage svg').childElementCount)
              throw Error('Missing explanation or picture at step ' + i);
            if (i === 2) get('.vg-answer button').click();
            else if (i < 2) get('.vg-next').click();
          }
          if (dialog.querySelectorAll('.vg-more button').length !== 3)
            throw Error('Incomplete path through the paper');
          for (const opt of [...menu.options].slice(1)) {
            menu.value = opt.value;
            menu.dispatchEvent(new Event('change'));
            fits();
            if (!get('#viz')?.childElementCount || !get('details .p-say')?.textContent)
              throw Error('Missing activity or explanation: ' + opt.value);
          }
          get('.vg-read').click();
          if (dialog.open || !document.querySelector('#panelIn #viz'))
            throw Error('Did not restore the illustration');
          return menu.options.length - 1;
        }""")
        await page.set_viewport_size({"width": 1366, "height": 850})
        await page.locator(".vg-open").click()
        await page.keyboard.press("Escape")
        assert not await page.locator("dialog.vg").is_visible(), slug
        assert not errors, (slug, errors)
        print(slug, count, flush=True)
        return count
    finally:
        await page.close()


async def main():
    slugs = sys.argv[2:] or sorted(f.stem for f in (ROOT / "read").glob("*.html")
                                  if 'id="start"' in f.read_text(encoding="utf-8"))
    async with async_playwright() as p:
        browser = await p.chromium.launch(executable_path=os.getenv("CHROMIUM"))
        total = 0
        for slug in slugs:
            total += await check(browser, slug)
        print(f"{len(slugs)} guides, {total} illustrations")
        await browser.close()


if __name__ == "__main__":
    asyncio.run(main())
