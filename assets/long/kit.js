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
/* ---------- the dark stage: the standard look since 31 December 2026 (night: true). Used by the films as K.night ---------- */
K.night = (() => {
  const {span, dice} = K, pi = Math.PI;
  // Plus is green, minus is amber, zero is blue, in every film. SUN: what matters now. HOT: danger, or a second line. VIO, SKY: more things to tell apart.
  const UP = '#35dcb4', LOW = '#ffb04a', NIL = '#7f9bff', INK = '#eef5f9', SOFT = '#9db3c6', DIM = '#3b556f', DEEP = '#0c1b2c', SUN = '#ffdf94', HOT = '#ff7f9c', VIO = '#c79bff', SKY = '#8cc4e6', RGB = [[53, 220, 180], [44, 66, 118], [255, 176, 74]];
  const kind = v => v > 0 ? 0 : v < 0 ? 2 : 1, col = (c, t) => `\\textcolor{${c}}{${t}}`, up = t => col(UP, t), low = t => col(LOW, t), nil = t => col(NIL, t);
  const lerp = (a, b, k) => a.map((v, i) => mix(v, b[i], k)), wave = (s, d) => .5 - .5 * Math.cos(2 * pi * s / d), num = v => String(v).replace(/\B(?=(\d{3})+$)/g, ' '), rgb = h => [1, 3, 5].map(i => parseInt(h.slice(i, i + 2), 16));
  const tint = (h, k) => `rgb(${rgb(h).map(v => Math.round(k > 0 ? v + (255 - v) * k : v * (1 + k)))})`, blend = (a, b, k) => { const p = rgb(a), q = rgb(b); return '#' + p.map((v, i) => Math.round(mix(v, q[i], k)).toString(16).padStart(2, '0')).join(''); };
  // A note from second a to second b that floats up a little as it comes.
  const T = (g, s, a, b, x, y, w, o = {}) => g.say(on(s, a, b), x, y + 7 * (1 - go(s, a, a + .7)), w, {ink: SUN, ...o});
  // A glowing dot, and a glowing line that is drawn as k goes from 0 to 1.
  const orb = (g, x, y, r, c, k = 1) => { if (k <= 0) return; g.fade(k * .75, () => { const q = g.c.createRadialGradient(x, y, r * .6, x, y, r * 2.9); q.addColorStop(0, c); q.addColorStop(.35, c + '55'); q.addColorStop(1, c + '00'); g.disc(x, y, r * 2.9, q); }); g.fade(k, () => g.disc(x, y, r, c)); };
  const beam = (g, pts, k, c, w = 4) => { g.fade(.14, () => g.grow(pts, k, c, w * 3.4)); g.fade(.3, () => g.grow(pts, k, c, w * 1.9)); g.grow(pts, k, c, w); };
  // Pictures made of single dots, painted once. f gets the bytes: four for every dot.
  const PICS = {}, pic = (name, w, h, f) => { if (!PICS[name]) { const c = document.createElement('canvas'); c.width = w; c.height = h; const x = c.getContext('2d'), d = x.createImageData(w, h); f(d.data); x.putImageData(d, 0, 0); PICS[name] = c; } return PICS[name]; };
  const put = (g, im, x, y, w, h, smooth = false) => { g.c.imageSmoothingEnabled = smooth; g.c.drawImage(im, x, y, w, h); g.c.imageSmoothingEnabled = true; };
  // A coin with a sign: v = 1, −1 or 0. turn: half turns still to go, so 0 lies flat with v on top and 1 shows the other side.
  const coin = (g, x, y, r, v, turn = 0, k = 1) => { const w = Math.max(.06, Math.abs(Math.cos(pi * turn))), f = Math.round(turn) % 2 ? -v : v, c = f > 0 ? UP : f < 0 ? LOW : NIL; g.fade(k, () => { if (r > 9) g.fade(.16, () => g.disc(x, y, r * 1.35, c)); const q = g.c; q.save(); q.translate(x, y); q.scale(1, w); g.disc(0, 0, r, tint(c, -.62), c, Math.max(1.2, r * .13)); if (r > 5) g.text(0, 0, f > 0 ? '+' : f < 0 ? '−' : '0', r * 1.45, c, 'center', 700); q.restore(); }); };
  // Things in space. o: {cx, cy, turn, tilt, U: size of one unit on the ground, V: height of one unit up}. Gives [x, y on the stage, nearness].
  const seen = (x, y, h, o) => { const c = Math.cos(o.turn), s = Math.sin(o.turn), d = x * s - y * c; return [o.cx + o.U * (x * c + y * s), o.cy + o.U * d * Math.sin(o.tilt) - o.V * h * Math.cos(o.tilt), d]; };
  // A block that stands on the ground from (x, y) to (x + w, y + d), from height a to height b.
  const block = (g, o, x, y, w, d, a, b, c, top = tint(c, .12)) => { const P = (u, v, h) => seen(x + u * w, y + v * d, h, o), sn = Math.sin(o.turn), cs = Math.cos(o.turn), side = (n, p, q, l) => { if (n > .001 && b - a > 1e-4) g.area([P(...p, a), P(...q, a), P(...q, b), P(...p, b)], tint(c, l), tint(c, l), .5); }; side(sn, [1, 0], [1, 1], -.3); side(-sn, [0, 0], [0, 1], -.3); side(-cs, [0, 1], [1, 1], -.52); side(cs, [0, 0], [1, 0], -.52); g.area([P(0, 0, b), P(1, 0, b), P(1, 1, b), P(0, 1, b)], top, tint(c, .35), .8); };
  // Many blocks [x, y, w, d, a, b, colour, colour of the top], the far ones first.
  const blocks = (g, o, list) => list.map(b => [seen(b[0] + b[2] / 2, b[1] + b[3] / 2, 0, o)[2], b]).sort((p, q) => p[0] - q[0]).forEach(([, b]) => block(g, o, ...b));
  // A landscape over the unit disc. hgt(x, y): the height; o also has low and cap, the heights of the darkest and the brightest colour.
  const RAMP = [[17, 40, 66], [28, 84, 122], [57, 150, 173], [150, 205, 178], [246, 214, 140], [255, 246, 222]], shade = (t, l = 1) => { const u = Math.min(.9999, Math.max(0, t)) * 5, i = Math.floor(u), c = RAMP[i].map((v, q) => Math.min(255, mix(v, RAMP[i + 1][q], u - i) * l) | 0); return `rgb(${c})`; };
  // A surface over the square from (0, 0) to (1, 1) of n × n plates; z(i, j) for i, j = 0 … n.
  const sheet = (g, o, n, z, k = 1) => { const P = span(n + 1).map(i => span(n + 1).map(j => { const h = z(i, j); return [...seen(i / n - .5, j / n - .5, h, o), h]; })), F = []; for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) { const p = [P[i][j], P[i + 1][j], P[i + 1][j + 1], P[i][j + 1]]; F.push([p[0][2] + p[2][2], p]); } F.sort((a, b) => a[0] - b[0]); g.fade(k, () => { for (const [, p] of F) { const h = (p[0][3] + p[1][3] + p[2][3] + p[3][3]) / 4, c = shade((h - o.low) / (o.cap - o.low), .86 + .3 * Math.max(-1, Math.min(1, (p[1][3] - p[0][3]) * (o.light ?? 2)))); g.area(p, c, c, .7); } }); };
  const curveOf = (f, a, b, X, Y, n = 90) => span(n + 1).map(i => { const v = a + (b - a) * i / n; return [X(v), Y(f(v))]; });
  // Draw on a picture lying in space: f draws in a square of side 1.
  const lying = (g, o, f) => { const c = g.c, [x0, y0] = seen(-.5, -.5, 0, o), [x1, y1] = seen(.5, -.5, 0, o), [x2, y2] = seen(-.5, .5, 0, o); c.save(); c.transform(x1 - x0, y1 - y0, x2 - x0, y2 - y0, x0, y0); f(); c.restore(); };
  // The character table of the symmetric group: every column grows from nothing by adding strips.
  const table = n => { const P = K.partitions(n), at = new Map(P.map((l, i) => [l.join(), i])), T = P.map(() => new Int32Array(P.length)), memo = new Map([['', new Map([['', 1]])]]);
    const vec = mu => { const key = mu.join(); if (memo.has(key)) return memo.get(key); const k = mu[mu.length - 1], next = new Map(); for (const [q, c] of vec(mu.slice(0, -1))) { const l = q ? q.split(',').map(Number) : [], L = l.length + k, b = span(L).map(i => (l[i] || 0) + L - 1 - i); for (let i = 0; i < L; i++) { const y = b[i] + k; let j = i; while (j > 0 && b[j - 1] < y) j--; if (j > 0 && b[j - 1] === y) continue; const r = b.slice(); r.splice(i, 1); r.splice(j, 0, y); const t = r.map((v, a) => v - (L - 1 - a)).filter(v => v).join(); next.set(t, (next.get(t) || 0) + ((i - j) % 2 ? -c : c)); } } memo.set(key, next); return next; };
    P.forEach((m, j) => { for (const [q, c] of vec(m)) T[at.get(q)][j] = c; }); return {n, P, T, N: P.length}; };
  const signPic = t => pic('signs' + t.n, t.N, t.N, d => t.T.forEach((r, i) => r.forEach((v, j) => { const q = (i * t.N + j) * 4; [d[q], d[q + 1], d[q + 2]] = RGB[kind(v)]; d[q + 3] = 255; })));
  // Every scene but the last fades out at its end.
  const film = scenes => scenes.map(([d, n, f], i, all) => [d, n, i < all.length - 1 ? (g, s) => g.fade(Math.min(1, (d - s) / .4), () => f(g, s)) : f]);
  return {UP, LOW, NIL, INK, SOFT, DIM, DEEP, SUN, HOT, VIO, SKY, RGB, kind, col, up, low, nil, lerp, wave, num, tint, blend, T, orb, beam, pic, put, coin, seen, block, blocks, shade, sheet, curveOf, lying, table, signPic, film, dice};
})();
/* ---------- real things in space: the standard since 1 January 2027, for films where a solid thing helps to see the point. Used as K.real.
   Everything stands on a ground seen through a camera o: {cx, cy, turn, tilt, U, V: U, E}. E: how far away the camera is, in units (28 to 40).
   One lamp at the upper left lights it all, so every shadow falls to the right and away from us. ---------- */
K.real = (() => {
  const {span, dice} = K, {seen} = K.night, pi = Math.PI, PICS = {}, smooth = (x, a, b) => { const t = Math.max(0, Math.min(1, (x - a) / (b - a))); return t * t * (3 - 2 * t); }, rgb = c => [1, 3, 5].map(i => parseInt(c.slice(i, i + 2), 16) / 255);
  // Like seen, with perspective: [x, y, nearness, size factor].
  const see = (x, y, h, o) => { const p = seen(x, y, h, o); if (!o.E) return [...p, 1]; const f = o.E / (o.E - p[2] * Math.cos(o.tilt) - h * Math.sin(o.tilt)); return [o.cx + (p[0] - o.cx) * f, o.cy + (p[1] - o.cy) * f, p[2], f]; };
  const path = (g, P) => { g.c.beginPath(); P.forEach((p, i) => i ? g.c.lineTo(p[0], p[1]) : g.c.moveTo(p[0], p[1])); g.c.closePath(); };
  // Lay part of a picture on a four-cornered patch.
  const lay = (g, im, Q, [sx, sy, sw, sh], over = .012) => { const q = g.c, m = [0, 1].map(e => (Q[0][e] + Q[1][e] + Q[2][e] + Q[3][e]) / 4), a = [0, 1].map(e => (Q[1][e] - Q[0][e] + Q[2][e] - Q[3][e]) / 2), b = [0, 1].map(e => (Q[3][e] - Q[0][e] + Q[2][e] - Q[1][e]) / 2); q.save(); q.transform(a[0], a[1], b[0], b[1], m[0], m[1]); q.imageSmoothingEnabled = true; q.drawImage(im, sx, sy, sw, sh, -.5 - over, -.5 - over, 1 + 2 * over, 1 + 2 * over); q.restore(); };

  /* ---- turned pieces: a chess queen, a ball, a counter. outline: [radius, height] from the bottom to the top, in units. The solid is lit once, dot by dot, and then kept as a picture.
     teeth: {n, at, wide, high}: a crown near point number at of the outline. size: makes the whole piece larger. ---- */
  const turned = (name, outline, {teeth = null, size = 1, q = 300} = {}) => {
    const tall = Math.max(...outline.map(p => p[1])), fat = Math.max(...outline.map(p => p[0])), pt = i => outline[Math.max(0, Math.min(outline.length - 1, i))];
    const solid = tilt => PICS[name + tilt] ??= (() => {
      const ct = Math.cos(tilt), st = Math.sin(tilt), W = Math.ceil(q * (2 * fat + .16)), top = Math.max(tall * ct + .16, ...outline.map(([r, h]) => h * ct + r * st + .04)), H = Math.ceil(q * (top + 1.05 * fat * st + .04)), Z = new Float32Array(W * H).fill(-9), D = new Float32Array(W * H * 4), SUB = 5, A = 90, P = [];
      const cr = (a, b, c, d, t) => .5 * (2 * b + (c - a) * t + (2 * a - 5 * b + 4 * c - d) * t * t + (3 * b - a - 3 * c + d) * t * t * t); for (let i = 0; i < outline.length - 1; i++) for (let k = 0; k < SUB; k++) P.push([...[0, 1].map(e => cr(pt(i - 1)[e], pt(i)[e], pt(i + 1)[e], pt(i + 2)[e], k / SUB)), teeth ? Math.max(0, 1 - Math.abs((i + k / SUB - teeth.at) / teeth.wide)) : 0]); P.push([...outline.at(-1), 0]);
      const shut = P.map(([r, h]) => { let m = 0; P.forEach(([a, b]) => { const d = Math.abs(b - h); if (d < .13) m = Math.max(m, (a - r) * (1 - d / .13)); }); return 1 - Math.min(.62, 5 * m) * (teeth ? 1 : .5) - .35 * Math.max(0, 1 - h / .1); });
      const V = P.map(([r, h, w]) => span(A).map(a => { const t = 2 * pi * a / A; return [Math.max(.001, r) * Math.cos(t), h + (teeth ? w * teeth.high * (.5 + .5 * Math.cos(teeth.n * t)) : 0), Math.max(.001, r) * Math.sin(t)]; })), cam = ([x, h, z]) => [x, h * ct - z * st, z * ct + h * st];
      const N = V.map((R, i) => R.map((p, a) => { const u = V[Math.min(P.length - 1, i + 1)][a], d = V[Math.max(0, i - 1)][a], l = R[(a + 1) % A], r = R[(a + A - 1) % A], b = u.map((v, e) => v - d[e]), c = l.map((v, e) => v - r[e]), n = [b[1] * c[2] - b[2] * c[1], b[2] * c[0] - b[0] * c[2], b[0] * c[1] - b[1] * c[0]], s = Math.hypot(...n) || 1; return cam(n.map(v => v / s)); })), C = V.map(R => R.map(p => { const c = cam(p); return [W / 2 + c[0] * q, (top - c[1]) * q, c[2]]; }));
      const tri = (a, b, c, na, nb, nc, s) => { const d = (b[1] - c[1]) * (a[0] - c[0]) + (c[0] - b[0]) * (a[1] - c[1]); if (Math.abs(d) < 1e-6) return; const y1 = Math.min(H - 1, Math.floor(Math.max(a[1], b[1], c[1]))), x1 = Math.min(W - 1, Math.floor(Math.max(a[0], b[0], c[0]))), x0 = Math.max(0, Math.ceil(Math.min(a[0], b[0], c[0]))); for (let y = Math.max(0, Math.ceil(Math.min(a[1], b[1], c[1]))); y <= y1; y++) for (let x = x0; x <= x1; x++) { const u = ((b[1] - c[1]) * (x - c[0]) + (c[0] - b[0]) * (y - c[1])) / d, v = ((c[1] - a[1]) * (x - c[0]) + (a[0] - c[0]) * (y - c[1])) / d, w = 1 - u - v; if (u < -.001 || v < -.001 || w < -.001) continue; const z = u * a[2] + v * b[2] + w * c[2], i = y * W + x; if (z <= Z[i]) continue; Z[i] = z; for (let e = 0; e < 3; e++) D[i * 4 + e] = u * na[e] + v * nb[e] + w * nc[e]; D[i * 4 + 3] = s; } };
      for (let i = 0; i < P.length - 1; i++) for (let a = 0; a < A; a++) { const b = (a + 1) % A; tri(C[i][a], C[i + 1][a], C[i + 1][b], N[i][a], N[i + 1][a], N[i + 1][b], shut[i]); tri(C[i][a], C[i + 1][b], C[i][b], N[i][a], N[i + 1][b], N[i][b], shut[i]); }
      return {W, H, Z, D, top, ct, st}; })();
    const picture = (c, tilt) => PICS[name + c + tilt] ??= (() => { const G = solid(tilt), {W, H, Z, D, ct, st} = G, B = rgb(c), big = document.createElement('canvas'), out = document.createElement('canvas'); big.width = W; big.height = H; const x = big.getContext('2d'), im = x.createImageData(W, H), w = [-.55, 1, .42], l = Math.hypot(...w), lx = w[0] / l, ly = (w[1] * ct - w[2] * st) / l, lz = (w[2] * ct + w[1] * st) / l;
      for (let i = 0; i < W * H; i++) { if (Z[i] < -8) continue; let nx = D[i * 4], ny = D[i * 4 + 1], nz = D[i * 4 + 2]; const m = Math.hypot(nx, ny, nz) || 1; nx /= m; ny /= m; nz /= m; const ao = D[i * 4 + 3], dif = Math.max(0, nx * lx + ny * ly + nz * lz), rx = 2 * nz * nx, ry = 2 * nz * ny, rz = 2 * nz * nz - 1, up = ry * ct + rz * st, hot = Math.max(0, rx * lx + ry * ly + rz * lz) ** 46, pane = smooth(rx, -.93, -.8) * (1 - smooth(rx, -.52, -.38)) * smooth(up, .02, .2) * (1 - smooth(up, .8, .95)), strip = smooth(rx, .72, .8) * (1 - smooth(rx, .9, .97)) * smooth(up, -.1, .2), rim = (1 - Math.max(0, nz)) ** 3, low = Math.max(0, -up);
        const body = (.13 + .8 * dif + .16 * (up * .5 + .5)) * ao, shine = (.95 * hot + .42 * pane + .24 * strip) * (.4 + .6 * ao); [0, 1, 2].forEach(e => { const b = B[e], v = b * b * body * 1.12 + b * .1 * body + shine * (.45 + .55 * b) + rim * [.1, .17, .27][e] * ao + low * [.13, .075, .035][e] * b; im.data[i * 4 + e] = 255 * Math.min(1, Math.max(0, v)) ** .56; }); im.data[i * 4 + 3] = 255; }
      x.putImageData(im, 0, 0); out.width = W / 2; out.height = Math.ceil(H / 2); const y = out.getContext('2d'); y.imageSmoothingQuality = 'high'; y.drawImage(big, 0, 0, out.width, H / 2); return {im: out, w: W / q * size, h: H / q * size, top: G.top * size}; })();
    const wide = h => { let i = 0; while (i < outline.length - 2 && outline[i + 1][1] < h) i++; const [a, b] = [outline[i], outline[i + 1]]; return mix(a[0], b[0], Math.max(0, Math.min(1, (h - a[1]) / ((b[1] - a[1]) || 1)))); };
    // (x, y): the place on the stage where the middle of its foot stands. u: how long one unit is there.
    const shadow = (g, x, y, u, tilt = .66, k = 1) => { const q = g.c, st = Math.sin(tilt), U = u * size; g.fade(k, () => [[.15, 1.22], [.17, 1.08], [.22, .94]].forEach(([a, m]) => { q.fillStyle = `rgba(6, 5, 10, ${a})`; q.beginPath(); for (let i = 0; i <= 26; i++) { const h = tall * i / 26, r = Math.max(.01, U * m * wide(h)), X = x + .52 * h * U, Y = y - .4 * h * U * st; q.moveTo(X + r, Y); q.ellipse(X, Y, r, r * st, 0, 0, 2 * pi); } q.fill(); })); };
    const mirror = (g, x, y, u, c, tilt = .66, k = .16) => { const p = picture(c, tilt), q = g.c; g.fade(k, () => { q.save(); q.translate(x, y); q.scale(1, -1); q.drawImage(p.im, -p.w * u / 2, -p.top * u, p.w * u, p.h * u); q.restore(); }); };
    const draw = (g, x, y, u, c, k = 1, {tilt = .66, shadow: cast = true} = {}) => { if (k <= 0) return; const p = picture(c, tilt), q = g.c; if (cast) shadow(g, x, y, u, tilt, k); g.fade(k, () => { q.imageSmoothingEnabled = true; q.imageSmoothingQuality = 'high'; q.drawImage(p.im, x - p.w * u / 2, y - p.top * u, p.w * u, p.h * u); }); };
    return {name, tall: tall * size, picture, shadow, mirror, draw};
  };
  // A ball of radius .5 and a flat counter with a round edge.
  const ball = turned('ball', span(25).map(i => [Math.max(.002, .5 * Math.sin(pi * i / 24)), .5 - .5 * Math.cos(pi * i / 24)]), {q: 200}), counter = turned('counter', [[.4, 0], [.44, .02], [.45, .06], [.45, .1], [.44, .14], [.41, .16], [.36, .165], [.34, .15], [.31, .145], [.15, .145], [.002, .145]], {q: 200});

  /* ---- wood: 'maple', 'walnut' or 'frame' ---- */
  const wood = name => PICS[name] ??= (() => { const S = 384, [a, b, f, id] = {maple: [[214, 176, 126], [178, 132, 84], 7, 3], walnut: [[104, 66, 43], [58, 34, 24], 9, 5], frame: [[92, 48, 30], [48, 23, 17], 6, 8]}[name], d = dice(id), R = span(4096).map(() => d()), at = (x, y) => R[(((x % 64) + 64) % 64) * 64 + (((y % 64) + 64) % 64)], noise = (x, y) => { const i = Math.floor(x), j = Math.floor(y), u = smooth(x - i, 0, 1), v = smooth(y - j, 0, 1); return mix(mix(at(i, j), at(i + 1, j), u), mix(at(i, j + 1), at(i + 1, j + 1), u), v); }, c = document.createElement('canvas'); c.width = c.height = S; const x = c.getContext('2d'), im = x.createImageData(S, S); for (let r = 0; r < S; r++) for (let q = 0; q < S; q++) { const u = q / S, v = r / S, ringed = (u * f + 1.7 * noise(u * 3, v * 1.3) + .25 * noise(u * 14, v * 4)) % 1, g = .55 * (ringed < .8 ? ringed / .8 : (1 - ringed) / .2) + .3 * noise(u * 120, v * 5) + .15 * noise(u * 60, v * 30), pore = noise(u * 190, v * 11) > .86 ? .86 : 1; [0, 1, 2].forEach(e => { im.data[(r * S + q) * 4 + e] = mix(a[e], b[e], g) * pore; }); im.data[(r * S + q) * 4 + 3] = 255; } x.putImageData(im, 0, 0); return c; })();
  // Piece number i of a wood on a four-cornered patch.
  const plank = (g, name, Q, i, {len = 96, wide = 96, over = .012} = {}) => lay(g, wood(name), Q, [i * 131 % (384 - wide), i * 77 % (385 - len), wide, len], over);
  const square = (g, x, y, z, dim, i) => plank(g, dim ? 'walnut' : 'maple', [[x, y], [x + z, y], [x + z, y + z], [x, y + z]], i);
  // A table top from (−a, −b) to (a, b) with a thick wooden frame. face() draws what lies on it; without face it is one sheet of wood.
  const slab = (g, o, a, b, face = null, {k = 1, w = .62, top = 'walnut'} = {}) => { const q = g.c, R = (m, h) => [[-a - m, -b - m], [a + m, -b - m], [a + m, b + m], [-a - m, b + m]].map(([x, y]) => see(x, y, h, o)), I = R(0, 0), J = R(w, 0), T = R(w + .07, -.09), F = R(w + .07, -.5), cs = Math.cos(o.turn), sn = Math.sin(o.turn); g.fade(k, () => {
    [.1, .18, .26, .34, .42, .5, .58].forEach(e => { q.fillStyle = 'rgba(2, 5, 11, .1)'; path(g, R(w + e, -.55)); q.fill(); });
    span(4).forEach(i => { const j = (i + 1) % 4; if ([cs, sn, -cs, -sn][i] <= 0) return; const l = .3 + .28 * Math.max(0, -[sn, -cs, -sn, cs][i]); [[T, F, l], [J, T, l + .38]].forEach(([A, B, light]) => { const Q = [A[i], A[j], B[j], B[i]]; q.save(); path(g, Q); q.clip(); plank(g, 'frame', [Q[1], Q[2], Q[3], Q[0]], i * 3 + 1, {len: 380, wide: 60, over: .1}); q.restore(); g.fade(1 - light, () => g.area(Q, '#0a0508')); }); g.fade(.5, () => g.line([J[i], J[j]], '#e9b98a', 1.2)); g.fade(.4, () => g.line([T[i], T[j]], '#000000', 1)); });
    span(4).forEach(i => { const j = (i + 1) % 4, Q = [J[i], J[j], I[j], I[i]]; q.save(); path(g, Q); q.clip(); plank(g, 'frame', [Q[1], Q[2], Q[3], Q[0]], i * 5 + 2, {len: 380, wide: 70, over: .25}); q.restore(); g.fade(.45, () => g.line([J[i], I[i]], '#1a0b08', 1.2)); });
    if (face) face(); else span(64).forEach(i => { const c = i % 8, r = i >> 3, P = (u, v) => see(-a + a * u / 4, -b + b * v / 4, 0, o); lay(g, wood(top), [P(c, r), P(c + 1, r), P(c + 1, r + 1), P(c, r + 1)], [c * 48, r * 48, 48, 48], .012); });
    g.fade(.85, () => { const M = R(.055, 0); g.line([...M, M[0]], '#d9a75c', 2); g.line([...I, I[0]], '#2a130c', 1); });
    const [x0, y0, x1, y1] = [Math.min(...J.map(p => p[0])), Math.min(...J.map(p => p[1])), Math.max(...J.map(p => p[0])), Math.max(...J.map(p => p[1]))]; q.save(); path(g, J); q.clip(); const f = q.createLinearGradient(x0, y0, x1, y1); f.addColorStop(0, 'rgba(255, 244, 222, .1)'); f.addColorStop(.45, 'rgba(20, 16, 30, .12)'); f.addColorStop(1, 'rgba(6, 8, 24, .5)'); q.fillStyle = f; q.fillRect(x0, y0, x1 - x0, y1 - y0); q.translate(mix(x0, x1, .36), mix(y0, y1, .3)); q.scale(1, .5); const z = q.createRadialGradient(0, 0, 0, 0, 0, (x1 - x0) * .34); z.addColorStop(0, 'rgba(255, 248, 232, .3)'); z.addColorStop(.5, 'rgba(255, 248, 232, .1)'); z.addColorStop(1, 'rgba(255, 248, 232, 0)'); q.fillStyle = z; q.fillRect(-(x1 - x0), -(y1 - y0) * 2, (x1 - x0) * 2, (y1 - y0) * 4); q.restore(); }); };
  // The square in row r and column c of an n × n board, its middle, and the chessboard itself.
  const cell = (o, n, r, c, h = 0) => [[0, 0], [1, 0], [1, 1], [0, 1]].map(([a, b]) => see(c + a - n / 2, r + b - n / 2, h, o)), mid = (o, n, r, c, h = 0) => see(c + .5 - n / 2, r + .5 - n / 2, h, o);
  const board = (g, o, n, {k = 1} = {}) => slab(g, o, n / 2, n / 2, () => span(n * n).forEach(i => { const r = Math.floor(i / n), c = i % n; plank(g, (r + c) % 2 ? 'walnut' : 'maple', cell(o, n, r, c), i + 3); }), {k});

  /* ---- bricks: glossy cubes with soft edges ---- */
  const face = (c, l) => PICS['face' + c + l] ??= (() => { const S = 96, e = 9, im = document.createElement('canvas'); im.width = im.height = S; const x = im.getContext('2d'), B = rgb(c), of = (k, w = 0) => `rgb(${B.map(v => Math.round(255 * Math.min(1, v * k + w)))})`, tri = (P, f) => { x.fillStyle = f; x.beginPath(); P.forEach((p, i) => i ? x.lineTo(...p) : x.moveTo(...p)); x.fill(); };
    x.fillStyle = of(l); x.fillRect(0, 0, S, S); tri([[0, 0], [S, 0], [S - e, e], [e, e]], of(l * 1.16, .1)); tri([[0, 0], [e, e], [e, S - e], [0, S]], of(l * 1.08, .05)); tri([[S, 0], [S, S], [S - e, S - e], [S - e, e]], of(l * .8)); tri([[0, S], [e, S - e], [S - e, S - e], [S, S]], of(l * .66));
    const f = x.createLinearGradient(0, 0, S, S); f.addColorStop(0, `rgba(255, 255, 255, ${.3 * l})`); f.addColorStop(.42, `rgba(255, 255, 255, ${.07 * l})`); f.addColorStop(.43, 'rgba(255, 255, 255, 0)'); f.addColorStop(1, 'rgba(4, 8, 20, .2)'); x.fillStyle = f; x.fillRect(e, e, S - 2 * e, S - 2 * e); x.strokeStyle = 'rgba(4, 8, 18, .5)'; x.lineWidth = 2; x.strokeRect(1, 1, S - 2, S - 2); return im; })();
  // One brick from (x, y) to (x + w, y + d), from height a to b.
  const turnedTo = Q => (Q[1][0] - Q[0][0]) * (Q[2][1] - Q[0][1]) - (Q[1][1] - Q[0][1]) * (Q[2][0] - Q[0][0]) > 0;
  const brick = (g, o, x, y, w, d, a, b, c, k = 1) => { if (k <= 0) return; const P = (u, v, h) => see(x + u * w, y + v * d, h, o), L = Math.cos(o.turn), M = Math.sin(o.turn), side = (p, q, l) => { const Q = [P(...p, b), P(...q, b), P(...q, a), P(...p, a)]; if (turnedTo(Q)) lay(g, face(c, l), Q, [0, 0, 96, 96], .006); }, lit = (r, t) => Math.round((.58 - .2 * r + .1 * t) * 20) / 20; g.fade(k, () => { side([1, 0], [1, 1], lit(L, M)); side([0, 1], [0, 0], lit(-L, -M)); side([1, 1], [0, 1], lit(M, -L)); side([0, 0], [1, 0], lit(-M, L)); lay(g, face(c, 1), [P(0, 0, b), P(1, 0, b), P(1, 1, b), P(0, 1, b)], [0, 0, 96, 96], .006); }); };
  // Many bricks [x, y, w, d, a, b, colour, strength]: first one shadow on the ground, then the bricks, the far ones first.
  const castBricks = (g, o, list, k = 1) => { const q = g.c, c = Math.cos(o.turn), s = Math.sin(o.turn); g.fade(k, () => [[.13, .1], [.16, .04], [.2, 0]].forEach(([v, e]) => { q.fillStyle = `rgba(4, 6, 12, ${v})`; q.beginPath(); list.forEach(([x, y, w, d, a, b]) => span(11).forEach(i => { const h = mix(a, b, i / 10), X = x + h * (.52 * c - .4 * s), Y = y + h * (.52 * s + .4 * c); [[-e, -e], [w + e, -e], [w + e, d + e], [-e, d + e]].forEach(([u, t], j) => { const p = see(X + u, Y + t, 0, o); j ? q.lineTo(p[0], p[1]) : q.moveTo(p[0], p[1]); }); q.closePath(); })); q.fill(); })); };
  const bricks = (g, o, list, {shadow = 1} = {}) => { if (shadow) castBricks(g, o, list.filter(b => (b[7] ?? 1) > .3), shadow); list.map(b => [seen(b[0] + b[2] / 2, b[1] + b[3] / 2, 0, o)[2], b[4], b]).sort((p, q) => Math.abs(p[0] - q[0]) > 1e-6 ? p[0] - q[0] : p[1] - q[1]).forEach(([, , b]) => brick(g, o, ...b)); };
  // The shape of a partition as bricks: one row of bricks for each number, the first row farthest from us. (x, y): its far left corner. c may be a function (row, place) => colour.
  const rows = (p, x, y, c, k = 1, h = 0) => p.flatMap((v, i) => span(v).map(j => [x + j, y - i - 1, 1, 1, h, h + 1, typeof c === 'function' ? c(i, j) : c, k]));
  // A circle lying at height h, and words lying flat.
  const ring = (o, x, y, r, h = 0, n = 72) => span(n).map(i => see(x + r * Math.sin(2 * pi * i / n), y + r * Math.cos(2 * pi * i / n), h, o));
  const flat = (g, o, x, y, h, words, size, c, w = 700) => { const p = see(x, y, h, o), q = g.c; q.save(); q.translate(p[0], p[1]); q.scale(1, .5 + .5 * Math.sin(o.tilt)); g.text(0, 0, words, size * p[3], c, 'center', w); q.restore(); };
  /* ---- a clock lying on the table, with m hours 0 … m − 1. R: its radius. hand: where the hand points, in hours (null: no hand). lit: the marked hour. clockAt: the place at hour t and distance r from the middle. ---- */
  const clockAt = (x, y, r, t, m) => [x + r * Math.sin(2 * pi * t / m), y + r * Math.cos(2 * pi * t / m)];
  const clock = (g, o, x, y, R, m, hand, {lit = -1, size = 20, k = 1, high = R * .1} = {}) => { const q = g.c, N = 72, A = ring(o, x, y, R), B = ring(o, x, y, R, high), c = Math.cos(o.turn), s = Math.sin(o.turn), z = see(x, y, 0, o), X = B.map(p => p[0]), Y = B.map(p => p[1]), [x0, y0, x1, y1] = [Math.min(...X), Math.min(...Y), Math.max(...X), Math.max(...Y)], sweep = (from, to) => { const f = q.createLinearGradient(x0, y0, x1, y1); f.addColorStop(0, from); f.addColorStop(1, to); return f; }; g.fade(k, () => {
    [[.13, 1.05], [.16, 1.025], [.2, 1]].forEach(([a, e]) => { q.fillStyle = `rgba(4, 6, 12, ${a})`; [0, .5, 1].forEach(f => { const h = high * f; path(g, ring(o, x + h * (.52 * c - .4 * s), y + h * (.52 * s + .4 * c), R * e)); q.fill(); }); });
    span(N).forEach(i => { const j = (i + 1) % N, Q = [B[i], B[j], A[j], A[i]]; if (Q[0][2] + Q[1][2] < 2 * z[2]) return; lay(g, wood('frame'), Q, [i * 5, 20, 5, 60], .03); g.fade(.2 + .4 * Math.max(0, ((Q[0][0] + Q[1][0]) / 2 - z[0]) / (R * o.U)), () => g.area(Q, '#050208', '#050208', .5)); });
    q.save(); path(g, B); q.clip(); q.drawImage(wood('frame'), x0, y0, x1 - x0, y1 - y0); q.fillStyle = sweep('rgba(255, 225, 180, .35)', 'rgba(0, 0, 0, .4)'); q.fillRect(x0, y0, x1 - x0, y1 - y0); q.restore(); const C = ring(o, x, y, R * .9, high); g.line([...C, C[0]], '#d9a75c', 2.2); path(g, ring(o, x, y, R * .88, high)); q.fillStyle = sweep('#fffaf0', '#bda987'); q.fill();
    span(m).forEach(i => { const on = i === lit, P = clockAt(x, y, R * .68, i, m); if (on) { path(g, ring(o, ...P, R * .165, high, 40)); q.fillStyle = '#d9781a'; q.fill(); } flat(g, o, ...P, high, i, size, on ? '#ffffff' : '#3a2517'); });
    if (hand !== null) { const a = 2 * pi * hand / m, P = (r, d, h) => see(x + r * Math.sin(a) + d * Math.cos(a), y + r * Math.cos(a) - d * Math.sin(a), h, o), top = high + R * .04, L = [P(-R * .12, 0, top), P(0, R * .05, top), P(R * .48, 0, top), P(0, -R * .05, top)]; g.fade(.28, () => g.area([P(-R * .12, 0, high), P(0, R * .05, high), P(R * .48, 0, high), P(0, -R * .05, high)].map(p => [p[0] + 2.5, p[1] + 1.5]), '#1a0f08')); g.area([L[0], L[1], L[2]], '#e09a2e'); g.area([L[0], L[3], L[2]], '#8f5210'); const e = see(x, y, top, o); g.disc(e[0], e[1], R * o.U * .05 * e[3], '#ffd689', '#8f5210', 1); } }); };
  return {see, path, lay, turned, ball, counter, wood, plank, square, slab, cell, mid, board, face, brick, castBricks, bricks, rows, ring, flat, clock, clockAt, smooth, GOLD: '#ffc65c', STEEL: '#8fb4d6', IVORY: '#fff3dc'};
})();
const waiting = {};
window.longFilms = {LONG, add: (id, make) => { LONG[id] = make(K); }, play: longPlayer,
  // Load a film the first time it is wanted.
  open(panel, id, src) { const ready = LONG[id] ? Promise.resolve() : waiting[id] ??= new Promise((ok, no) => { const s = node('script', {src}, document.head); s.onload = ok; s.onerror = () => { delete waiting[id]; no(); }; }); return ready.then(() => longPlayer(panel, LONG[id]), () => { node('p', {}, panel, 'This film did not load. Please reload the page.'); }); }};
})();
