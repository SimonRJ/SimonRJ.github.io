#!/usr/bin/env python3
"""Plays the films of about one minute on the overview page (assets/films) in a real browser and looks at them every half second.
Reports: errors, mathematics that does not typeset, notes that leave the stage, wrap or cover each other or a drawing, and the length.
  python3 research/tools/check_short.py [film ...] [--sheet FILE]     # --sheet also saves one picture with two moments of every scene"""
import argparse, functools, io, threading
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from playwright.sync_api import sync_playwright
ROOT = Path(__file__).resolve().parents[2]
ap = argparse.ArgumentParser(); ap.add_argument('films', nargs='*'); ap.add_argument('--sheet'); ap.add_argument('--shot', type=int, default=320)
a = ap.parse_args(); films = a.films or sorted(f.stem for f in (ROOT/'assets/films').glob('*.js') if 'films.short(' in f.read_text(encoding='utf-8') and f.stem != 'stage')
class Quiet(SimpleHTTPRequestHandler):
    def log_message(self, *x): pass
server = ThreadingHTTPServer(('127.0.0.1', 0), functools.partial(Quiet, directory=str(ROOT))); threading.Thread(target=server.serve_forever, daemon=True).start()
base = f'http://127.0.0.1:{server.server_port}/'
HTML = '<!DOCTYPE html><base href="%s"><link rel=stylesheet href="assets/site.css"><link rel=stylesheet href="assets/theme.css"><link rel=stylesheet href="assets/katex/katex.min.css"><link rel=stylesheet href="assets/long/kit.css">' % base + ''.join(f'<script src="assets/{n}.js"></script>' for n in ['films/kit', 'katex/katex.min', 'long/kit', 'films/stage']) + '<body style="margin:0"><div id=x style="width:640px"></div>'
LOOK = """v => { const f = F; f.seek(v); const box = document.querySelector('.long-stage').getBoundingClientRect(), u = box.width / 640, out = [];
 const ns = [...document.querySelectorAll('.fn')].filter(e => e.style.display !== 'none' && +e.style.opacity > .6).map(e => { const r = e.getBoundingClientRect(), b = e.classList.contains('bare') || e.classList.contains('big') ? 2 : 0; return {over: e.classList.contains('over'), t: e.textContent.slice(0, 34), l: r.left - box.left + b, r: r.right - box.left - b, a: r.top - box.top + b, b: r.bottom - box.top - b}; });
 for (const e of document.querySelectorAll('.fn')) if (e.style.display !== 'none' && +e.style.opacity > .6) { const b = e.getBoundingClientRect(); for (const k of e.querySelectorAll('.katex-html .base')) { const r = k.getBoundingClientRect(); if (r.right > b.right - 1 || r.left < b.left + 1 && !e.classList.contains('bare')) { out.push('formula cut off: ' + e.textContent.slice(0, 34)); break; } } }
 for (const n of ns) if (n.l < 1 || n.a < 1 || n.r > box.width - 1 || n.b > box.height - 1) out.push('outside: ' + n.t + ' ' + [n.l, n.a, n.r, n.b].map(q => Math.round(q / u)));
 ns.forEach((n, i) => ns.slice(i + 1).forEach(m => { const w = Math.min(n.r, m.r) - Math.max(n.l, m.l), h = Math.min(n.b, m.b) - Math.max(n.a, m.a); if (w > 1 && h > 1) out.push('overlap: ' + n.t + ' / ' + m.t); }));
 const c = f.pen.canvas, z = c.width / box.width, x = c.getContext('2d');
 for (const n of ns) { if (n.over) continue; const w = Math.floor((n.r - n.l - 4) * z), h = Math.floor((n.b - n.a - 4) * z); if (w < 2 || h < 2) continue; const d = x.getImageData(Math.floor((n.l + 2) * z), Math.floor((n.a + 2) * z), w, h).data; let k = 0; for (let i = 3; i < d.length; i += 16) if (d[i] > 90) k++; if (k > d.length / 16 * .012) out.push('covers a drawing: ' + n.t); }
 for (const e of document.querySelectorAll('.fn')) if (e.style.display !== 'none' && +e.style.opacity > .6 && e.offsetHeight > 2.1 * parseFloat(getComputedStyle(e).fontSize) * (e.querySelector('.katex') ? 1.15 : 1)) out.push('two lines: ' + e.textContent.slice(0, 40));
 if (document.querySelector('.katex-error')) out.push('bad mathematics: ' + document.querySelector('.katex-error').textContent); return out; }"""
bad, rows = 0, []
with sync_playwright() as pw:
    b = pw.chromium.launch()
    for film in films:
        errors = []; page = b.new_page(viewport={'width': 640, 'height': 600}); page.on('pageerror', lambda e: errors.append(str(e))); page.on('console', lambda m: m.type == 'error' and errors.append(m.text))
        page.goto(base+'404.html'); page.set_content(HTML); page.wait_for_function('!!(window.films && window.films.onStage)'); page.add_script_tag(url=base+f'assets/films/{film}.js')
        n = page.evaluate("async id => { window.F = films.onStage(document.getElementById('x'), films.FILMS[id], {}); await document.fonts.ready; await Promise.all([...document.fonts].map(f => f.load().catch(() => 0))); F.seek(0); F.pen.fit(); return F.starts.concat(F.total); }", film); seen, v = {}, 0
        while v <= n[-1]:
            for x in page.evaluate(LOOK, v): seen.setdefault(x, v)
            v += .5
        for e in dict.fromkeys(errors): print(film, 'ERROR', e)
        for x, v in seen.items(): i = max(k for k, q in enumerate(n[:-1]) if q <= v); print(f'{film} scene {i+1} at {v-n[i]:.1f} s: {x}')
        if not 50 <= n[-1] <= 70: seen['length'] = 0; print(film, 'lasts', n[-1], 'seconds, not about one minute')
        bad += len(seen)+len(errors); print(film, n[-1], 's', len(n)-1, 'scenes', 'ok' if not seen and not errors else 'PROBLEMS', flush=True)
        if a.sheet:
            from PIL import Image, ImageDraw
            w = a.shot; h = round(w*430/640); strip = Image.new('RGB', (w*(len(n)-1), 2*h+14), 'white'); ImageDraw.Draw(strip).text((4, 1), film, fill='red')
            for i in range(len(n)-1):
                for j, k in enumerate((.45, .94)): page.evaluate('v => F.seek(v)', n[i]+(n[i+1]-n[i])*k if k < .9 else n[i+1]-.5); strip.paste(Image.open(io.BytesIO(page.locator('.long-stage').screenshot())).convert('RGB').resize((w, h)), (i*w, 14+j*h))
            rows.append(strip)
        page.close()
    b.close()
if rows:
    sheet = Image.new('RGB', (max(r.width for r in rows), sum(r.height for r in rows)), 'white'); y = 0
    for r in rows: sheet.paste(r, (0, y)); y += r.height
    sheet.save(a.sheet)
raise SystemExit(1 if bad else 0)
