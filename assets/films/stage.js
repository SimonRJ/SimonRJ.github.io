// The dark stage for the films of about one minute on the overview page. It needs films/kit.js, katex and long/kit.js.
// A film is films.short(id, K => ({name, facts, scenes: [[seconds, part, [heading, [from, words, tone, until], ...], paint(g, s), look], ...]})).
// The heading stands at the top and the other notes at the bottom, with $mathematics$. The picture is fitted into the room between them:
// its edges are measured once, so paint may use any coordinates it likes. look: {full: true} paints on the whole stage of 640 × 430 units,
// {most: 1.2} limits how much a picture grows, {box: [left, top, right, bottom]} says what to fit.
(() => {
'use strict';
const {K, FILMS, PARTS} = window.films, {Long, play} = window.longFilms, N = K.night, W = 640, H = 430, TOP = 50, ROW = 31;
Object.assign(K.dark, {UP: N.UP, LOW: N.LOW, NIL: N.NIL, SUN: N.SUN, HOT: N.HOT, VIO: N.VIO, SKY: N.SKY, DIM: N.DIM, INK: N.INK, SOFT: N.SOFT, GOLD: '#ffc65c', GREEN: '#35dcb4', AIR: '#6fc3ff', DARK: '#0b1826', T: N.T, beam: N.beam, orb: N.orb, coin: N.coin, blend: N.blend, tint: N.tint, wave: N.wave, num: N.num, cell: K.plane.cell, dia: K.plane.dia, axes: K.plane.axes, bar: K.plane.bar, chain: K.plane.chain, on: K.on, night: N, plane: K.plane, real: K.real});
// A stand-in for a canvas that draws nothing and only remembers how far the picture reaches.
function probe(real) {
  const own = {m: [1, 0, 0, 1, 0, 0], old: [], r: [1e9, 1e9, -1e9, -1e9], lineWidth: 1, globalAlpha: 1, font: '20px Inter', textAlign: 'left'};
  const at = (x, y, e = 0) => { const [a, b, c, d, u, v] = own.m, X = a * x + c * y + u, Y = b * x + d * y + v, k = e * Math.hypot(a, b), r = own.r; if (own.globalAlpha < .05) return; r[0] = Math.min(r[0], X - k); r[1] = Math.min(r[1], Y - k); r[2] = Math.max(r[2], X + k); r[3] = Math.max(r[3], Y + k); };
  const by = ([a, b, c, d, u, v]) => { const m = own.m; own.m = [m[0] * a + m[2] * b, m[1] * a + m[3] * b, m[0] * c + m[2] * d, m[1] * c + m[3] * d, m[0] * u + m[2] * v + m[4], m[1] * u + m[3] * v + m[5]]; };
  const box = (x, y, w, h) => { at(x, y, 1); at(x + w, y, 1); at(x, y + h, 1); at(x + w, y + h, 1); };
  const does = {
    save() { own.old.push([own.m, own.globalAlpha]); }, restore() { if (own.old.length) [own.m, own.globalAlpha] = own.old.pop(); }, setTransform(...m) { own.m = [1, 0, 0, 1, 0, 0]; }, translate(x, y) { by([1, 0, 0, 1, x, y]); }, scale(x, y) { by([x, 0, 0, y, 0, 0]); }, rotate(a) { by([Math.cos(a), Math.sin(a), -Math.sin(a), Math.cos(a), 0, 0]); }, transform(...m) { by(m); },
    moveTo: (x, y) => at(x, y, 1), lineTo: (x, y) => at(x, y, 1), rect: box, roundRect: box, fillRect: box, strokeRect: box, arc: (x, y, r) => { at(x - r, y - r); at(x + r, y + r); }, ellipse: (x, y, r, q) => { const e = Math.max(r, q); at(x - e, y - e); at(x + e, y + e); },
    quadraticCurveTo: (a, b, x, y) => at(x, y, 1), bezierCurveTo: (a, b, c, d, x, y) => at(x, y, 1), drawImage: (i, ...a) => a.length > 7 ? box(...a.slice(4)) : a.length > 3 ? box(...a) : 0,
    fillText: (t, x, y) => { real.font = own.font; const w = real.measureText(t).width, h = (parseFloat(own.font.match(/([\d.]+)px/)?.[1]) || 20) * .42, l = own.textAlign === 'center' ? x - w / 2 : own.textAlign === 'right' ? x - w : x; at(l, y - h); at(l + w, y + h); },
    measureText: t => { real.font = own.font; return real.measureText(t); }, createLinearGradient: () => ({addColorStop() {}}), createRadialGradient: () => ({addColorStop() {}}), getImageData: () => ({data: []})};
  return new Proxy(own, {get: (o, k) => k in o ? o[k] : does[k] || (() => {}), set: (o, k, v) => (o[k] = v, true)});
}
let spare;
function edges(paint, d, colours) {
  const canvas = spare ??= document.createElement('canvas'), pen = new Long(canvas, null), c = probe(pen.c); pen.c = c; pen.C = colours; pen.say = () => {}; for (let i = 0; i <= 28; i++) { c.globalAlpha = 1; c.m = [1, 0, 0, 1, 0, 0]; c.old = []; paint(pen, d * Math.min(i / 28, .999)); } return c.r;
}
function staged(f) {
  const C = K.dark.C, last = f.scenes.length - 1;
  return {...f, night: true, colours: C, poster: f.poster ?? f.scenes[0][0] - .6, scenes: f.scenes.map(([d, part, notes, paint, look = {}], i) => {
    const [head, ...rows] = [].concat(notes), here = (r, q) => r[0] < (q[3] ?? d + 1) && q[0] < (r[3] ?? d + 1), line = []; rows.forEach((r, j) => { let y = 0; while (rows.some((q, a) => a < j && line[a] === y && here(r, q))) y++; line[j] = y; });     // notes that are there at different times may share a line
    const many = rows.length ? Math.max(...line) + 1 : 0, foot = H - 9 - many * ROW; let put = null;
    const fit = () => { let [a, b, c, e] = look.box || edges(paint, d, C); if (!(c > a)) [a, b, c, e] = [0, 0, W, H]; const t = TOP + 2, k = Math.min(look.most ?? 1.35, (W - 28) / (c - a), (foot - 8 - t) / (e - b)); return [k, W / 2 - k * (a + c) / 2, (t + foot - 8) / 2 - k * (b + e) / 2]; };
    return [d, PARTS[part], (g, s) => g.fade(i < last ? Math.min(1, (d - s) / .4) : 1, () => {
      if (look.full) paint(g, s); else { const [k, x, y] = put ??= fit(), c = g.c; c.save(); c.translate(x, y); c.scale(k, k); g.cam = p => [p[0] * k + x, p[1] * k + y]; paint(g, s); g.cam = null; c.restore(); }
      if (head) N.T(g, s, .1, undefined, W / 2, 27, head, {w: 628, size: 22});
      rows.forEach(([from, words, tone = '', until], j) => N.T(g, s, from, until, W / 2, foot + (line[j] + .5) * ROW - 2, words, {w: 632, size: 19.5, tone}));
    })];
  })};
}
window.films.short = (id, make) => { const f = make(K.dark); FILMS[id] = {id, ...f, stage: staged(f)}; };
window.films.onStage = (panel, f, o) => play(panel, f.stage, {...o, short: true});
})();
