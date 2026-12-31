// The long films on the problem pages. They are drawn live, like the short films, with the drawing kit of assets/films/kit.js.
// New here: notes with real mathematics that stand inside the picture, can move, and can point at things; chapters; a script.
// A film is {name, scenes: [[seconds, chapter, paint(g, s)], ...], poster: seconds}. Nothing is recorded.
(() => {
'use strict';
const {K, node} = window.films, {C, ease, go, mix, sum, Pen} = K, W = 640, H = 430, LONG = {};
const on = (s, a, b, d = .5) => go(s, a, a + d) * (b === undefined ? 1 : 1 - go(s, b, b + .4));
const tex = t => window.katex ? window.katex.renderToString(t, {throwOnError: false, output: 'htmlAndMathml'}) : t;
const safe = t => t.replace(/&/g, '&amp;').replace(/</g, '&lt;');
const rich = t => t.split(/(\$[^$]+\$)/).map(p => p[0] === '$' && p.length > 2 ? tex(p.slice(1, -1)) : safe(p).replace(/\*\*(.+?)\*\*/g, '<b>$1</b>').replace(/\n/g, '<br>')).join('');
class Long extends Pen {
  constructor(canvas, layer) { super(canvas, 1); this.layer = layer; this.notes = new Map(); this.used = new Set(); this.log = null; this.fit(); }
  fit() { const wide = this.canvas.clientWidth || W, f = Math.min(4, Math.max(1.5, wide / W * (window.devicePixelRatio || 1))); this.unit = wide / W; if (Math.abs(f - this.fine) > .01 || this.canvas.height !== Math.round(H * f)) { this.fine = f; this.canvas.width = Math.round(W * f); this.canvas.height = Math.round(H * f); } for (const n of this.notes.values()) n.size = null; }
  start() { const c = this.c; c.setTransform(this.fine, 0, 0, this.fine, 0, 0); c.globalAlpha = 1; c.clearRect(0, 0, W, H); this.used.clear(); }
  end() { for (const [k, n] of this.notes) if (!this.used.has(k)) n.el.style.display = 'none'; }
  // Make a note once and measure it: half its width and height are in n.size.
  note(words, o = {}) {
    const {w = 250, size = 18.5, tone = '', align = 'center'} = o, key = words + '|' + size + tone + w + (o.over ? 'o' : '');
    let n = this.notes.get(key);
    if (!n) { const el = node('div', {class: 'fn ' + tone + (o.over ? ' over' : '')}, this.layer); el.innerHTML = rich(words); el.style.cssText = `max-width:${w / W * 100}cqw;font-size:${size / W * 100}cqw;text-align:${align}`; this.notes.set(key, n = {el, size: null}); }
    this.used.add(key); if (n.el.style.display) n.el.style.display = ''; n.size ??= [n.el.offsetWidth / this.unit / 2, n.el.offsetHeight / this.unit / 2]; return n;
  }
  // A note centred on (x, y), shown with strength k. o: w widest, size, tone ('' box, 'bare' no box, 'gold', 'blue', 'red', 'big'), to: [x, y] an arrow to there, bend, align, over: true if it is meant to lie on top of the picture
  say(k, x, y, words, o = {}) {
    if (this.log) { if (k > .5) this.log(words); return; }
    if (k <= 0) return;
    if (this.cam) { const cam = this.cam; [x, y] = cam([x, y]); if (o.to) o = {...o, to: cam(o.to)}; this.cam = null; this.c.save(); this.c.setTransform(this.fine, 0, 0, this.fine, 0, 0); this.say(k, x, y, words, o); this.c.restore(); this.cam = cam; return; }
    const {to, bend = 0, ink = C.rust} = o, n = this.note(words, o), st = n.el.style;
    st.left = x / W * 100 + '%'; st.top = y / H * 100 + '%'; st.opacity = Math.min(1, k * this.c.globalAlpha);
    if (to) { const [a, b] = n.size, dx = to[0] - x, dy = to[1] - y, f = Math.min((a + 3) / Math.max(1e-6, Math.abs(dx)), (b + 3) / Math.max(1e-6, Math.abs(dy))); if (f < 1) this.fade(k, () => this.hop([x + dx * f, y + dy * f], to, bend, Math.max(.05, ease(k)), ink, 2.6)); }
  }
  // Notes one under another, so that they never overlap. items: [[from, words, {tone, size, until, to, …}], ...]. o: x, top, bottom, w, gap.
  // When the column is full the oldest notes leave, and the others move up. until: leave by itself at that moment.
  stack(s, items, {x = 526, top = 20, bottom = 416, w = 206, gap = 10} = {}) {
    if (this.log) { for (const [from, words, o = {}] of items) this.say(on(s, from, o.until), 0, 0, words); return; }
    const all = items.map(([from, words, o = {}]) => { const full = {w, ...o}, n = this.note(words, full); n.el.style.opacity = 0; return {from, words, full, h: 2 * n.size[1], end: o.until}; });
    all.forEach((v, i) => { const here = all.slice(0, i).filter(u => u.end === undefined || u.end > v.from); let room = bottom - top - v.h - sum(here.map(u => u.h + gap)); for (const u of here) { if (room >= 0) break; u.end = v.from - .45; room += u.h + gap; } });
    let y = top; for (const v of all) { const k = on(s, v.from, v.end); if (k <= 0) continue; this.say(k, x, y + v.h / 2, v.words, v.full); y += (v.h + gap) * (v.end === undefined ? 1 : 1 - go(s, v.end, v.end + .4)); }
  }
  // A camera: everything drawn in f is seen zoom times as big, with the point (x, y) in the middle. Notes in f stay readable and keep pointing at the right place.
  view(zoom, x, y, f) { const c = this.c, was = this.cam, near = p => [(p[0] - x) * zoom + W / 2, (p[1] - y) * zoom + H / 2]; c.save(); c.translate(W / 2, H / 2); c.scale(zoom, zoom); c.translate(-x, -y); this.cam = was ? p => was(near(p)) : near; f(); c.restore(); this.cam = was; }
  // A spotlight: all but the frame [x, y, w, h] turns pale.
  dim(k, [x, y, w, h], much = .78) { this.fade(k * much, () => { this.box(0, 0, W, y, '#fff', null, 0); this.box(0, y + h, W, H - y - h, '#fff', null, 0); this.box(0, y, x, h, '#fff', null, 0); this.box(x + w, y, W - x - w, h, '#fff', null, 0); }); }
  // Attention: a soft pulsing frame, or ring, around something.
  glow(k, x, y, w, h, s = 0, colour = C.rust, r = 8) { const p = 2 + 2 * Math.sin(s * 4) ** 2; this.fade(k, () => { this.fade(.25, () => this.box(x - p - 2, y - p - 2, w + 2 * p + 4, h + 2 * p + 4, null, colour, r + 4, 5)); this.box(x - p, y - p, w + 2 * p, h + 2 * p, null, colour, r, 2.6); }); }
  halo(k, x, y, r, s = 0, colour = C.rust) { const p = 1.5 + 2 * Math.sin(s * 4) ** 2; this.fade(k, () => { this.fade(.25, () => this.disc(x, y, r + p + 3, null, colour, 5)); this.disc(x, y, r + p, null, colour, 2.6); }); }
  // A measuring bracket along (a) to (b), with small ends.
  span(k, a, b, colour = C.rust) { const d = Math.hypot(b[0] - a[0], b[1] - a[1]) || 1, u = [-(b[1] - a[1]) / d * 6, (b[0] - a[0]) / d * 6]; this.fade(k, () => { this.line([a, [mix(a[0], b[0], ease(k)), mix(a[1], b[1], ease(k))]], colour, 2.8); for (const p of [a, b]) this.line([[p[0] - u[0], p[1] - u[1]], [p[0] + u[0], p[1] + u[1]]], colour, 2.8); }); }
}
// The years that matter to a problem, along the foot of the picture. now: which one is lit.
function years(g, k, list, now, y = 402) {
  const X = i => 70 + i * 500 / (list.length - 1);
  g.fade(k, () => { g.line([[40, y - 12], [600, y - 12]], C.line, 3); list.forEach((t, i) => { const lit = i === now; g.disc(X(i), y - 12, lit ? 8 : 5.5, lit ? C.gold : i < now ? C.teal : C.paper, lit ? C.brown : C.teal, 2.4); g.text(X(i), y + 10, t, 16, lit ? C.ink : C.soft, 'center', lit ? 700 : 500); }); });
}
const clock = t => Math.floor(t / 60) + ':' + String(Math.floor(t % 60)).padStart(2, '0');
function longPlayer(panel, f) {
  const total = sum(f.scenes.map(x => x[0])), starts = f.scenes.map((_, i) => sum(f.scenes.slice(0, i).map(x => x[0]))), names = [...new Set(f.scenes.map(x => x[1]))], at = names.map(n => starts[f.scenes.findIndex(x => x[1] === n)]);
  const root = node('div', {class: 'long'}, panel), stage = node('div', {class: 'long-stage'}, root), canvas = node('canvas', {role: 'img', 'aria-label': f.name + '. An animation of ' + Math.round(total / 60) + ' minutes. Its text is under “Read the script”.'}, stage), layer = node('div', {class: 'long-notes'}, stage);
  if (f.night) root.classList.add('night');     // a dark stage: light text without boxes, see kit.css
  const big = node('button', {type: 'button', class: 'long-big', 'aria-label': 'Play ' + f.name}, stage); big.innerHTML = '<svg viewBox="0 0 64 64" aria-hidden="true"><path d="M24 17v30l25-15z" fill="currentColor"/></svg>';
  const row = node('div', {class: 'long-row'}, root), button = (cls, label, text, act) => { const b = node('button', {type: 'button', class: cls, 'aria-label': label}, row, text); b.onclick = act; return b; };
  const play = button('long-go', 'Play', 'Play', () => run(!live)); button('', 'Back 10 seconds', '−10 s', () => seek(t - 10)); button('', 'Forward 10 seconds', '+10 s', () => seek(t + 10));
  const bar = node('input', {type: 'range', min: 0, max: total, step: .1, value: 0, 'aria-label': 'Place in the film'}, row), time = node('span', {class: 'long-time'}, row);
  const SPEEDS = [1, 1.25, 1.5, .75]; let speed = 1; const pace = button('', 'Speed', '1×', () => { speed = SPEEDS[(SPEEDS.indexOf(speed) + 1) % 4]; pace.textContent = speed + '×'; });
  button('long-full', 'Full screen', 'Full screen', () => wide(!root.classList.contains('wide')));
  // Full screen: the film is lifted out of the page. On a phone held upright it is turned on its side, so the text is much bigger.
  const full = row.lastChild, place = document.createComment('film');
  const esc = e => { if (e.key === 'Escape') wide(false); };
  function wide(yes) { if (yes === root.classList.contains('wide')) return; if (yes) { root.before(place); document.body.append(root); document.addEventListener('keydown', esc); } else { place.replaceWith(root); document.removeEventListener('keydown', esc); } root.classList.toggle('wide', yes); document.documentElement.classList.toggle('long-open', yes); full.textContent = yes ? 'Close' : 'Full screen'; full.setAttribute('aria-label', yes ? 'Close full screen' : 'Full screen'); full.focus({preventScroll: true}); if (!yes) stage.scrollIntoView({block: 'nearest'}); resize(); }
  const parts = node('div', {class: 'long-parts', role: 'group', 'aria-label': 'Chapters'}, root), picks = names.map((n, i) => { const b = node('button', {type: 'button'}, parts); node('small', {}, b, clock(at[i])); b.append(n); b.onclick = () => { seek(at[i]); run(true); }; return b; });
  const script = node('details', {class: 'film-script'}, root); node('summary', {}, script, 'Read the script');
  const pen = new Long(canvas, layer); let t = 0, live = false, last = 0, frame = 0, fresh = true;
  function draw(v, p = pen) { const i = Math.max(0, starts.filter(a => a <= v).length - 1), sc = f.scenes[i]; p.start(); sc[2](p, Math.min(v - starts[i], sc[0])); p.end(); return i; }
  function show() { const i = draw(fresh ? f.poster ?? total - 1 : t), k = names.indexOf(f.scenes[i][1]); picks.forEach((b, j) => b.setAttribute('aria-pressed', String(!fresh && j === k))); bar.value = t; time.textContent = clock(t) + ' / ' + clock(total); bar.setAttribute('aria-valuetext', clock(t) + ' of ' + clock(total)); }
  function seek(v) { fresh = false; root.classList.remove('fresh'); t = Math.min(total, Math.max(0, v)); show(); }
  function tick(now) { if (!live) return; if (!root.isConnected) return run(false); t += Math.min(.1, Math.max(0, now - last) / 1000) * speed; last = now; if (t >= total) { t = total; show(); run(false); return; } show(); frame = requestAnimationFrame(tick); }
  function run(yes) { cancelAnimationFrame(frame); live = yes; if (yes) { fresh = false; root.classList.remove('fresh'); if (t >= total) t = 0; last = performance.now(); frame = requestAnimationFrame(tick); } play.textContent = yes ? 'Pause' : t >= total ? 'Again' : 'Play'; play.setAttribute('aria-label', play.textContent); }
  const resize = () => { pen.fit(); show(); };
  big.onclick = () => run(true); canvas.onclick = () => run(!live); bar.oninput = () => { run(false); seek(+bar.value); };
  // The script is read off the film itself, so it always says what the picture says.
  script.ontoggle = () => { if (!script.open || script.querySelector('ol')) return; const list = node('ol', {}, script), seen = new Set(), p = new Long(document.createElement('canvas'), node('div')); let v = 0; p.log = w => { if (seen.has(w)) return; seen.add(w); const from = Math.max(0, v - .5), li = node('li', {}, list), b = node('button', {type: 'button', 'aria-label': 'Play from ' + clock(from)}, li, clock(from)); b.onclick = () => { seek(from); run(true); stage.scrollIntoView({block: 'nearest'}); }; const s = node('span', {}, li); s.innerHTML = rich(w).replace(/<br>/g, ' '); }; for (; v < total; v += .5) draw(v, p); };
  root.classList.add('fresh'); run(false); show();
  document.fonts?.ready.then(resize); if ('ResizeObserver' in window) new ResizeObserver(resize).observe(stage);
  return root.film = {seek, run, total, starts, pen, get t() { return t; }};
}
Object.assign(K, {on, years, W, H});
const waiting = {};
window.longFilms = {LONG, add: (id, make) => { LONG[id] = make(K); }, play: longPlayer,
  // Load a film the first time it is wanted.
  open(panel, id, src) { const ready = LONG[id] ? Promise.resolve() : waiting[id] ??= new Promise((ok, no) => { const s = node('script', {src}, document.head); s.onload = ok; s.onerror = () => { delete waiting[id]; no(); }; }); return ready.then(() => longPlayer(panel, LONG[id]), () => { node('p', {}, panel, 'This film did not load. Please reload the page.'); }); }};
})();
