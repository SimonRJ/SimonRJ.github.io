"""Run against a served copy of the paper library using Python Playwright."""
import asyncio
import os
import sys
from pathlib import Path
from playwright.async_api import async_playwright

ROOT = Path(__file__).resolve().parents[2]
BASE = sys.argv[1].rstrip('/') if len(sys.argv) > 1 else 'http://localhost:8000'


async def check(browser, slug):
    page = await browser.new_page(viewport={'width': 390, 'height': 844})
    errors = []
    page.on('pageerror', lambda error: errors.append(str(error)))
    try:
        await page.goto(f'{BASE}/read/{slug}.html', wait_until='domcontentloaded')
        await page.wait_for_selector('#paper :is(.fw-target,[data-tex])[tabindex]', state='attached', timeout=60000)
        count = await page.evaluate(r"""slug => {
          const all = [...document.querySelectorAll('#paper :is(.fw-target,[data-tex])[tabindex]')];
          const src = el => el.dataset.tex || el.querySelector('annotation')?.textContent || '';
          const sample = new Set([all[0], all[Math.floor(all.length / 2)],
            all.find(e=>src(e).includes('=') && src(e).length>8),
            all.find(e=>src(e).includes('\\sum')),
            all.find(e=>src(e).includes('N_-(') && src(e).includes('='))]);
          for (const el of sample) {
            if (!el) continue;
            el.dispatchEvent(new MouseEvent('click', {bubbles:true}));
            const ui = document.querySelector('.fw');
            if (!ui || ui.scrollWidth > ui.clientWidth+3) throw Error('Missing or overflowing formula guide');
            for (const box of [ui.closest('.panel'), ui.querySelector('.fw-info math')]) {
              if (box && getComputedStyle(box).scrollbarWidth !== 'none' &&
                  getComputedStyle(box, '::-webkit-scrollbar').display !== 'none')
                throw Error('Visible scrollbar in formula walkthrough');
            }
            const viewport = ui.querySelector('.fw-equation');
            const pan = ui.querySelector('.fw-pan');
            if (getComputedStyle(viewport).overflowX !== 'auto') throw Error('Horizontal scrolling disabled');
            const original = el.matches('.katex') ? el : el.querySelector('.katex');
            if (original) {
              const copy = [...viewport.querySelectorAll('.katex')].find(k =>
                k.querySelector('.katex-html').textContent===original.querySelector('.katex-html').textContent);
              if (!copy || getComputedStyle(copy).fontSize !== getComputedStyle(original).fontSize)
                throw Error('Mismatched formula or font size');
              if (getComputedStyle(copy.querySelector('.katex-html')).whiteSpace!=='nowrap')
                throw Error('Formula can wrap');
            }
            const end = viewport.scrollWidth-viewport.clientWidth;
            if (end > 1) {
              if (!pan.hidden) {
                pan.value=pan.max;
                pan.dispatchEvent(new Event('input'));
              } else viewport.scrollLeft=end;
              if (Math.abs(viewport.scrollLeft-end)>1) throw Error('Cannot reach formula end');
              viewport.scrollLeft=0;
            } else if (!pan.hidden) throw Error('Scrollbar on a short formula');
            const menu = ui.querySelector('select');
            for (const option of menu.options) {
              menu.value = option.value;
              menu.dispatchEvent(new Event('change'));
              if (!ui.querySelector('.fw-info').textContent) throw Error('Empty explanation');
              if (option.index < menu.length-2 && !ui.querySelector('.fw-lit')) throw Error('No highlight');
            }
            if (src(el).includes('N_-(') && slug === 'opac-038' && src(el).includes('=') && !ui.textContent.includes('negative'))
              throw Error('Missing character table explanation');
          }
          return all.length;
        }""", slug)
        await page.set_viewport_size({'width': 1366, 'height': 850})
        await page.locator('.fw-tabs button').nth(1).click()
        assert await page.locator('.fw-info p').first.text_content()
        assert not errors, (slug, errors)
        print(slug, count, flush=True)
    finally:
        await page.close()


async def main():
    slugs = sys.argv[2:] or sorted(f.stem for f in (ROOT / 'read').glob('*.html'))
    async with async_playwright() as pw:
        browser = await pw.chromium.launch(executable_path=os.getenv('CHROMIUM'))
        for slug in slugs:
            await check(browser, slug)
        await browser.close()


if __name__ == '__main__':
    asyncio.run(main())
