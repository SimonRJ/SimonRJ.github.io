#!/usr/bin/env python3
"""Plays the long films (assets/long) in a real browser and looks at them every half second.
Reports: errors, mathematics that does not typeset, notes that leave the picture or cover each other, and the length.
  python3 research/tools/check_long.py [film ...] [--sheet DIR]    # --sheet also saves contact sheets to look at"""
import argparse, functools, io, threading
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from playwright.sync_api import sync_playwright
ROOT = Path(__file__).resolve().parents[2]
ap = argparse.ArgumentParser(); ap.add_argument('films', nargs='*'); ap.add_argument('--sheet'); ap.add_argument('--every', type=float, default=0); ap.add_argument('--at', type=float, nargs='*'); ap.add_argument('--width', type=int, default=640)
a = ap.parse_args(); films = a.films or sorted(f.stem for f in (ROOT/'assets/long').glob('*.js') if f.stem != 'kit')
class Quiet(SimpleHTTPRequestHandler):
    def log_message(self, *x): pass
server = ThreadingHTTPServer(('127.0.0.1', 0), functools.partial(Quiet, directory=str(ROOT))); threading.Thread(target=server.serve_forever, daemon=True).start()
base = f'http://127.0.0.1:{server.server_port}/'
HTML = '<!DOCTYPE html><base href="%s"><link rel=stylesheet href="assets/site.css"><link rel=stylesheet href="assets/theme.css"><link rel=stylesheet href="assets/katex/katex.min.css"><link rel=stylesheet href="assets/long/kit.css"><script src="assets/katex/katex.min.js"></script><script src="assets/films/kit.js"></script><script src="assets/long/kit.js"></script><body style="margin:0;background:#fff"><div id=x style="width:%dpx"></div>' % (base, a.width)
LOOK = """v => { const f = F.film; f.seek(v); const box = document.querySelector('.long-stage').getBoundingClientRect(), u = box.width / 640, out = [];
 const ns = [...document.querySelectorAll('.fn')].filter(e => e.style.display !== 'none' && +e.style.opacity > .6).map(e => { const r = e.getBoundingClientRect(), b = e.classList.contains('bare') || e.classList.contains('big') ? 2 : 0; return {over: e.classList.contains('over'), t: e.textContent.slice(0, 34), l: r.left - box.left + b, r: r.right - box.left - b, a: r.top - box.top + b, b: r.bottom - box.top - b}; });
 for (const e of document.querySelectorAll('.fn')) if (e.style.display !== 'none' && +e.style.opacity > .6) { const b = e.getBoundingClientRect(); for (const k of e.querySelectorAll('.katex-html .base')) { const r = k.getBoundingClientRect(); if (r.right > b.right - 1 || r.left < b.left + 1 && !e.classList.contains('bare')) { out.push('formula cut off: ' + e.textContent.slice(0, 34)); break; } } }
 for (const n of ns) if (n.l < 1 || n.a < 1 || n.r > box.width - 1 || n.b > box.height - 1) out.push('outside: ' + n.t + ' ' + [n.l, n.a, n.r, n.b].map(q => Math.round(q / u)));
 ns.forEach((n, i) => ns.slice(i + 1).forEach(m => { const w = Math.min(n.r, m.r) - Math.max(n.l, m.l), h = Math.min(n.b, m.b) - Math.max(n.a, m.a); if (w > 1 && h > 1) out.push('overlap: ' + n.t + ' / ' + m.t); }));
 const c = f.pen.canvas, z = c.width / box.width, x = c.getContext('2d');
 for (const n of ns) { if (n.over) continue; const w = Math.floor((n.r - n.l - 4) * z), h = Math.floor((n.b - n.a - 4) * z); if (w < 2 || h < 2) continue; const d = x.getImageData(Math.floor((n.l + 2) * z), Math.floor((n.a + 2) * z), w, h).data; let k = 0; for (let i = 3; i < d.length; i += 16) if (d[i] > 90) k++; if (k > d.length / 16 * .012) out.push('covers a drawing: ' + n.t); }
 if (document.querySelector('.katex-error')) out.push('bad mathematics: ' + document.querySelector('.katex-error').textContent); return out; }"""
LONGER = {'stanley-11-problem': 540, 'stanley-11-solution': 800, 'stanley-12-problem': 540, 'stanley-12-partial': 800, 'stanley-13-problem': 540, 'stanley-13-solution': 800, 'stanley-14-problem': 540, 'stanley-14-solution': 800, 'stanley-15-problem': 540, 'stanley-15-solution': 800, 'stanley-16-problem': 540, 'stanley-16-partial': 800, 'stanley-17-problem': 540, 'stanley-17-partial': 800, 'stanley-18-problem': 540, 'stanley-18-partial': 800, 'stanley-19-problem': 540, 'stanley-19-partial': 800, 'stanley-20-problem': 540, 'stanley-20-solution': 800, 'stanley-21-problem': 540, 'stanley-21-solution': 800, 'stanley-22-problem': 540, 'stanley-22-solution': 800, 'stanley-23-problem': 540, 'stanley-23-solution': 800, 'stanley-24-problem': 540, 'stanley-24-solution': 800, 'stanley-25-problem': 540, 'stanley-25-solution': 800, 'stanley-07-solution': 800, 'stanley-07-problem': 540, 'stanley-08-partial': 800, 'stanley-08-problem': 540, 'stanley-09-partial': 800, 'stanley-09-problem': 540, 'stanley-10-partial': 800, 'stanley-10-problem': 540, 'stanley-03-problem': 480, 'stanley-03-partial': 720, 'stanley-04-problem': 540, 'stanley-04-partial': 720, 'stanley-06-problem': 540, 'stanley-06-solution': 780, 'stanley-05-problem': 540, 'stanley-05-solution': 780, 'stanley-02-problem': 540, 'stanley-02-solution': 780, 'stanley-01-problem': 540, 'stanley-01-solution': 700, 'opac-002-problem': 480, 'opac-002-solution': 740, 'opac-001-problem': 410, 'opac-001-solution': 670, 'opac-038-problem': 360, 'opac-038-solution': 560, 'other-20-partial': 820, 'ss-01-problem': 500, 'ss-02-problem': 420, 'ss-03-problem': 420, 'ss-04-problem': 420, 'ss-05-problem': 460, 'ss-06-problem': 420, 'other-01-problem': 450, 'other-01-solution': 480, 'other-02-problem': 420, 'other-02-solution': 450, **dict.fromkeys(['other-03-problem', 'other-03-solution', 'other-04-problem', 'other-04-solution'], 490)}   # films that may last longer than about five minutes, because there is much to show
bad = 0
with sync_playwright() as pw:
    b = pw.chromium.launch()
    for film in films:
        errors = []; page = b.new_page(viewport={'width': a.width, 'height': int(a.width*430/640)+4}); page.on('pageerror', lambda e: errors.append(str(e))); page.on('console', lambda m: m.type == 'error' and errors.append(m.text))
        page.goto(base+'404.html'); page.set_content(HTML); page.wait_for_function('window.longFilms'); page.add_script_tag(url=base+f'assets/long/{film}.js')
        page.evaluate("async id => { window.F = {film: longFilms.play(document.getElementById('x'), longFilms.LONG[id])}; await document.fonts.ready; await Promise.all([...document.fonts].map(f => f.load().catch(() => 0))); F.film.seek(0); window.dispatchEvent(new Event('resize')); F.film.pen.fit(); }", film)
        total, starts = page.evaluate('[F.film.total, F.film.starts]'); seen = {}
        v = 0
        while v <= total:
            for x in page.evaluate(LOOK, v): seen.setdefault(x, v)
            v += .5
        for e in dict.fromkeys(errors): print(film, 'ERROR', e)
        for x, v in seen.items(): i = max(k for k, q in enumerate(starts) if q <= v); print(f'{film} scene {i+1} at {v-starts[i]:.1f} s ({v:.1f}): {x}')
        if not 270 <= total <= LONGER.get(film, 345): seen['length'] = 0; print(film, 'lasts', total, 'seconds, which is not the length it should have')
        bad += len(seen)+len(errors); print(film, f'{int(total//60)}:{int(total%60):02d}', len(starts), 'scenes', 'ok' if not seen and not errors else 'PROBLEMS')
        if a.sheet:
            from PIL import Image, ImageDraw
            stage = page.locator('.long-stage'); times = a.at or ([k*a.every for k in range(int(total/a.every)+1)] if a.every else [x for i, q in enumerate(starts) for d in [(starts+[total])[i+1]-q] for x in (q+d*.36, q+d*.68, q+d-.6)])
            shots = []
            for v in times:
                page.evaluate('v => F.film.seek(v)', v); im = Image.open(io.BytesIO(stage.screenshot())).convert('RGB'); ImageDraw.Draw(im).text((4, 2), f'{v:.1f}', fill='red'); shots.append(im)
            w, h = shots[0].size
            for n in range(0, len(shots), 9):
                part = shots[n:n+9]; sheet = Image.new('RGB', (w*3, h*((len(part)+2)//3)), 'white')
                for i, im in enumerate(part): sheet.paste(im, (i%3*w, i//3*h))
                sheet.save(f'{a.sheet}/{film}-{n//9+1}.png')
        page.close()
    b.close()
raise SystemExit(1 if bad else 0)
