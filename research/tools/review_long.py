#!/usr/bin/env python3
"""Watches long films the way a strict viewer would, and says which ones look like slides.
  python3 research/tools/review_long.py [film ...] [--json FILE]
For every scene it measures, in a real browser:
  move   share of the seconds in which the drawing itself moves (text fading in does not count)
  point  arrows from a note, pulsing frames, rings and brackets
  bare   no drawing to speak of, only text
  side   the notes stand one under another in one column beside the picture
The pass line is set by the approved model, OPAC-001: the drawing moves in at least 35% of the time, at least 37% of the
scenes point at something, no more than one scene is bare, no more than a quarter of the scenes use the side column.
New films should do clearly better than that: 50% movement.
Films on the dark stage don't use rings, pulsing frames, balls or marbles at all (Simon, 1 January 2027): they distract. A film that does, fails.
They show what matters by its colour, by an arrow from the note, or by the movement of the thing itself. So "point" is only reported for them."""
import argparse, functools, json, re, sys, threading
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from playwright.sync_api import sync_playwright
ROOT = Path(__file__).resolve().parents[2]
JS = """async ([id, step]) => {
 const f = longFilms.LONG[id], h = document.getElementById('x'), F = longFilms.play(h, f), pen = F.pen, starts = F.starts, out = [];
 await document.fonts.ready; pen.fit(); const c = document.createElement('canvas'); c.width = 160; c.height = 108; const x = c.getContext('2d', {willReadFrequently: true});
 let hits = 0; const proto = Object.getPrototypeOf(pen); for (const n of ['glow', 'halo', 'span']) { const was = proto[n]; pen[n] = function (k, ...r) { if (k > .5) hits++; return was.call(this, k, ...r); }; }
 const say = proto.say; pen.say = function (k, X, Y, w, o = {}) { if (k > .5 && o.to) hits++; return say.call(this, k, X, Y, w, o); };
 const snap = v => { F.seek(v); x.clearRect(0, 0, 160, 108); x.drawImage(pen.canvas, 0, 0, 160, 108); return x.getImageData(0, 0, 160, 108).data; };
 for (let i = 0; i < f.scenes.length; i++) { const T = f.scenes[i][0]; let last = null, moved = 0, n = 0, point = 0, ink = 0, side = 0, looks = 0;
  for (let s = .6; s < T - .1; s += step) { hits = 0; const d = snap(starts[i] + s); if (hits) point++; let on = 0, diff = 0; for (let j = 3; j < d.length; j += 4) { if (d[j] > 60) on++; if (last && Math.abs(d[j] - last[j]) + Math.abs(d[j - 1] - last[j - 1]) + Math.abs(d[j - 2] - last[j - 2]) + Math.abs(d[j - 3] - last[j - 3]) > 60) diff++; } if (last) { n++; if (diff > 14) moved++; } last = d; ink = Math.max(ink, on / 17280);
   const b = [...h.querySelectorAll('.fn')].filter(e => e.style.display !== 'none' && +e.style.opacity > .6 && !e.classList.contains('big')).map(e => [parseFloat(e.style.left), parseFloat(e.style.top)]); if (b.length > 1) { looks++; const L = b.filter(p => p[0] > 74 || p[0] < 26), same = L.filter(p => Math.abs(p[0] - L[0][0]) < 2).length; if (same > 1 && same >= b.length * .7) side++; } }
  out.push({t: T, move: moved / Math.max(1, n), point: point > 0, ink, side: looks > 0 && side / looks > .5}); }
 return out; }"""

def judge(sc, film=''):
    code = (ROOT/f'assets/long/{film}.js').read_text() if film else ''; night = 'night: true' in code; rings = len(re.findall(r'(?<![\w])(?:halo|glow|marbles|ball\.draw)\(', code)) if night else 0
    n = len(sc); t = sum(q['t'] for q in sc); move = sum(q['move']*q['t'] for q in sc)/t; point = sum(q['point'] for q in sc)/n
    bare = sum(q['ink'] < .012 for q in sc); side = sum(q['side'] for q in sc)
    why = [w for w, bad in [(f'moves only {move:.0%}', move < .35), (f'points in {point:.0%} of scenes', point < .37 and not night), (f'{rings} rings, frames or balls', rings > 0), (f'{bare} text-only scenes', bare > 1), (f'{side} of {n} scenes use the side column', side > n/4)] if bad]
    return dict(move=round(move, 2), point=round(point, 2), bare=bare, side=side, scenes=n, why=why)

def watch(films, step=.5):
    class Quiet(SimpleHTTPRequestHandler):
        def log_message(self, *x): pass
    server = ThreadingHTTPServer(('127.0.0.1', 0), functools.partial(Quiet, directory=str(ROOT))); threading.Thread(target=server.serve_forever, daemon=True).start()
    base = f'http://127.0.0.1:{server.server_port}/'
    html = '<!DOCTYPE html><base href="%s"><link rel=stylesheet href="assets/katex/katex.min.css"><link rel=stylesheet href="assets/long/kit.css"><script src="assets/katex/katex.min.js"></script><script src="assets/films/kit.js"></script><script src="assets/long/kit.js"></script><body style="margin:0"><div id=x style="width:640px"></div>' % base
    with sync_playwright() as pw:
        b = pw.chromium.launch()
        for film in films:
            page = b.new_page(viewport={'width': 640, 'height': 700}); page.goto(base+'404.html'); page.set_content(html); page.wait_for_function('window.longFilms'); page.add_script_tag(url=base+f'assets/long/{film}.js')
            sc = page.evaluate(JS, [film, step]); page.close(); yield film, sc, judge(sc, film)
        b.close()

if __name__ == '__main__':
    ap = argparse.ArgumentParser(); ap.add_argument('films', nargs='*'); ap.add_argument('--json'); ap.add_argument('--scenes', action='store_true'); a = ap.parse_args()
    films = a.films or sorted(f.stem for f in (ROOT/'assets/long').glob('*.js') if f.stem != 'kit'); all_, bad = {}, 0
    for film, sc, r in watch(films):
        all_[film] = r; bad += bool(r['why']); print(film, 'PASSES' if not r['why'] else 'FAILS', f"move {r['move']:.0%} point {r['point']:.0%} bare {r['bare']} side {r['side']}/{r['scenes']}" + ''.join('  ' + w for w in r['why']), flush=True)
        if a.scenes: [print(f"   {i+1:2} move {q['move']:.0%} point {'yes' if q['point'] else 'NO'} ink {q['ink']:.2f}{' SIDE' if q['side'] else ''}") for i, q in enumerate(sc)]
    if a.json: Path(a.json).write_text(json.dumps(all_, indent=1)+'\n')
    sys.exit(bad > 0)
