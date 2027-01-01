// Shared by all the films: small maths helpers, the drawing kit and the player.
// One file in this folder holds one film, and a problem page loads only this file and its own film.
// Nothing here is a recording. Every picture is worked out and drawn while the film plays.
(() => {
'use strict';
/* ---------- mathematics, without any drawing ---------- */
const mod = (a, p) => (a % p + p) % p;
const minus = v => String(v).replace('-', '−');
const sum = a => a.reduce((x, y) => x + y, 0);
const span = n => Array.from({length: n}, (_, i) => i);
function partitions(n, m = n) {
  if (!n) return [[]];
  const all = [];
  for (let k = Math.min(n, m); k; k--) for (const rest of partitions(n - k, k)) all.push([k, ...rest]);
  return all;
}
// Murnaghan–Nakayama rule: slide one bead k places down and look at how many beads it passes.
function character(shape, mu) {
  if (!mu.length) return 1;
  const [k, ...rest] = mu, L = shape.length, beads = shape.map((v, i) => v + L - 1 - i);
  let total = 0;
  for (const x of beads) {
    if (x < k || beads.includes(x - k)) continue;
    const passed = beads.filter(y => y > x - k && y < x).length;
    const next = beads.map(y => y === x ? x - k : y).sort((a, b) => b - a).map((v, i) => v - (L - 1 - i)).filter(v => v);
    total += (passed % 2 ? -1 : 1) * character(next, rest);
  }
  return total;
}
// Every way to peel strips of the given lengths, one after another, off the edge of a shape. A strip runs along the edge
// from its lowest square to its highest, and each row after its first flips its sign.
function peels(shape, lengths) {
  if (!lengths.length) return [[]];
  const [k, ...rest] = lengths, L = shape.length, beads = shape.map((v, i) => v + L - 1 - i), all = [];
  for (const x of beads) if (x >= k && !beads.includes(x - k)) {
    const next = beads.map(y => y === x ? x - k : y).sort((a, b) => b - a).map((v, i) => v - (L - 1 - i));
    const cells = shape.flatMap((v, i) => span(v - next[i]).map(j => [i, next[i] + j])).sort((a, b) => a[1] - a[0] - b[1] + b[0]);
    const strip = {cells, sign: new Set(cells.map(c => c[0])).size % 2 ? 1 : -1};
    for (const way of peels(next.filter(v => v), rest)) all.push([strip, ...way]);
  }
  return all;
}
const signOf = way => way.reduce((v, s) => v * s.sign, 1);
const permutations = a => a.length < 2 ? [a.slice()] : a.flatMap((x, i) => permutations([...a.slice(0, i), ...a.slice(i + 1)]).map(r => [x, ...r]));
const choose = (a, k) => k ? a.flatMap((x, i) => choose(a.slice(i + 1), k - 1).map(r => [x, ...r])) : [[]];
const times = (p, q) => { const r = Array(p.length + q.length - 1).fill(0); p.forEach((a, i) => q.forEach((b, j) => { r[i + j] += a * b; })); return r; };
// Always the same shuffled numbers from the same seed, so a film looks the same each time.
const dice = seed => () => { seed = seed + 0x6D2B79F5 | 0; let t = Math.imul(seed ^ seed >>> 15, 1 | seed); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; };
const RAISED = '⁰¹²³⁴⁵⁶⁷⁸⁹', LOWERED = '₀₁₂₃₄₅₆₇₈₉';
const up = n => String(n).replace(/\d/g, d => RAISED[d]).replace('-', '⁻'), down = n => String(n).replace(/\d/g, d => LOWERED[d]);
// 1 + 2q + q³ from [1, 2, 0, 1]
function poly(c, x = 'q') {
  const out = [];
  c.forEach((v, i) => { if (!v) return; const a = Math.abs(v), body = i ? (a > 1 ? a : '') + x + (i > 1 ? up(i) : '') : String(a); out.push(out.length ? (v < 0 ? ' − ' : ' + ') + body : (v < 0 ? '−' : '') + body); });
  return out.join('') || '0';
}

// How many partitions of n have each score from −n to n: the crank (kind 1) or the rank (kind 3), from their known formulas.
const partitionCounts = n => { const w = [1, ...Array(n).fill(0)]; for (let k = 1; k <= n; k++) for (let i = k; i <= n; i++) w[i] += w[i - k]; return w; };
function tally(n, kind) {
  const w = partitionCounts(n), P = i => i < 0 ? 0 : w[i], out = {};
  for (let m = -n; m <= n; m++) { let v = 0; for (let k = 1; k <= n; k++) { const e = k * (kind * k - 1) / 2 + Math.abs(m) * k; v += (k % 2 ? 1 : -1) * (P(n - e) - P(n - e - k)); } out[m] = v; }
  return out;
}
// Cut piles of blocks into runs: each run takes one block from len piles, gap apart, starting at the lowest pile left. Null if that fails.
function cutRuns(counts, len, gap = 1) {
  const left = {...counts}, level = {}, runs = [];
  for (;;) { const from = Object.keys(left).map(Number).filter(s => left[s] > 0).sort((a, b) => a - b)[0]; if (from === undefined) return runs; const run = span(len).map(i => from + i * gap); for (const s of run) if (!(left[s]-- > 0)) return null; runs.push(run.map(s => [s, (level[s] = (level[s] ?? -1) + 1)])); }
}

/* ---------- drawing ---------- */
const C = {ink: '#17283c', soft: '#546675', line: '#94b5ae', faint: '#cbdad5', paper: '#fcfcf8', mint: '#dcece6', teal: '#36776e', deep: '#0a645a', gold: '#eab45f', brown: '#89561a', rust: '#c17f25', sand: '#fdf0d6', red: '#c0501f', blush: '#fde8dc', blue: '#3b6fb5', sky: '#dbe7f6', plum: '#7d5a9e', lilac: '#ece2f3'};
const ease = x => { x = Math.min(1, Math.max(0, x)); return x * x * (3 - 2 * x); };
const go = (s, from, to) => ease((s - from) / (to - from));
const mix = (a, b, k) => a + (b - a) * k;
const between = (p, q, k) => [mix(p[0], q[0], k), mix(p[1], q[1], k)];
class Pen {
  constructor(canvas, fine = 2) { this.C = C; this.canvas = canvas; this.fine = fine; this.c = canvas.getContext('2d'); canvas.width = 580 * fine; canvas.height = 400 * fine; }
  start() { const c = this.c; c.setTransform(this.fine, 0, 0, this.fine, 0, 0); c.globalAlpha = 1; c.clearRect(0, 0, 580, 400); }
  fade(a, f) { if (a <= 0) return; const c = this.c, was = c.globalAlpha; c.globalAlpha = was * Math.min(1, a); f(); c.globalAlpha = was; }
  box(x, y, w, h, fill, edge, r = 2, width = 1.4) { const c = this.c; c.beginPath(); if (r && c.roundRect) c.roundRect(x, y, w, h, Math.min(r, w / 2, h / 2)); else c.rect(x, y, w, h); if (fill) { c.fillStyle = fill; c.fill(); } if (edge) { c.strokeStyle = edge; c.lineWidth = width; c.stroke(); } }
  disc(x, y, r, fill, edge, width = 1.6) { const c = this.c; c.beginPath(); c.arc(x, y, Math.max(0, r), 0, 7); if (fill) { c.fillStyle = fill; c.fill(); } if (edge) { c.strokeStyle = edge; c.lineWidth = width; c.stroke(); } }
  arc(x, y, r, from, to, colour, width = 4) { const c = this.c; if (to <= from) return; c.beginPath(); c.arc(x, y, r, from, to); c.strokeStyle = colour; c.lineWidth = width; c.lineCap = 'butt'; c.stroke(); }
  line(points, colour, width = 2, dash) { const c = this.c; c.beginPath(); points.forEach(([x, y], i) => i ? c.lineTo(x, y) : c.moveTo(x, y)); c.strokeStyle = colour; c.lineWidth = width; c.lineCap = c.lineJoin = 'round'; c.setLineDash(dash || []); c.stroke(); c.setLineDash([]); }
  // A line that is drawn as k goes from 0 to 1.
  grow(points, k, colour, width = 2) { if (k <= 0) return; const long = points.slice(1).map((p, i) => Math.hypot(p[0] - points[i][0], p[1] - points[i][1])); let left = sum(long) * Math.min(1, k); const out = [points[0]]; for (let i = 0; i < long.length && left > 0; i++) { out.push(between(points[i], points[i + 1], long[i] ? Math.min(1, left / long[i]) : 1)); left -= long[i]; } this.line(out, colour, width); }
  area(points, fill, edge, width = 2) { const c = this.c; c.beginPath(); points.forEach(([x, y], i) => i ? c.lineTo(x, y) : c.moveTo(x, y)); c.closePath(); if (fill) { c.fillStyle = fill; c.fill(); } if (edge) { c.strokeStyle = edge; c.lineWidth = width; c.lineJoin = 'round'; c.stroke(); } }
  arrow(a, b, colour, w = 4) { const d = Math.hypot(b[0] - a[0], b[1] - a[1]); if (d < 1) return; const x = (b[0] - a[0]) / d, y = (b[1] - a[1]) / d, h = Math.min(w * 3, d), p = [b[0] - x * h, b[1] - y * h]; this.line([a, [b[0] - x * h * .8, b[1] - y * h * .8]], colour, w); this.area([b, [p[0] - y * h * .5, p[1] + x * h * .5], [p[0] + y * h * .5, p[1] - x * h * .5]], colour); }
  // A curved arrow. bend: how far its middle is pushed out, to the left of the way from a to b.
  hop(a, b, bend, k, colour, w = 3) { if (k <= 0) return; const d = Math.hypot(b[0] - a[0], b[1] - a[1]) || 1, m = [(a[0] + b[0]) / 2 + (b[1] - a[1]) / d * bend * 2, (a[1] + b[1]) / 2 - (b[0] - a[0]) / d * bend * 2], at = t => [(1 - t) ** 2 * a[0] + 2 * t * (1 - t) * m[0] + t * t * b[0], (1 - t) ** 2 * a[1] + 2 * t * (1 - t) * m[1] + t * t * b[1]]; const n = 20, pts = span(n + 1).map(i => at(i / n * k * .97)); this.line(pts, colour, w); this.arrow(pts[n - 2], at(k), colour, w); }
  tick(x, y, r = 12, colour = this.C.deep, width = 5) { this.line([[x - r, y], [x - r * .3, y + r * .7], [x + r, y - r * .8]], colour, width); }
  cross(x, y, r = 11, colour = this.C.red, width = 5) { this.line([[x - r, y - r], [x + r, y + r]], colour, width); this.line([[x + r, y - r], [x - r, y + r]], colour, width); }
  text(x, y, words, size = 20, colour = this.C.ink, align = 'center', weight = 600) { const c = this.c; c.font = weight + ' ' + size + 'px Inter, system-ui, sans-serif'; c.fillStyle = colour; c.textAlign = align; c.textBaseline = 'middle'; c.fillText(words, x, y + size * .04); }
  // Words of different colours in one line, centred on x: [[words, colour], ...]
  words(x, y, parts, size = 20, weight = 600, align = 'center') { const c = this.c; c.font = weight + ' ' + size + 'px Inter, system-ui, sans-serif'; const w = parts.map(p => c.measureText ? c.measureText(p[0]).width : 0); let at = align === 'left' ? x : x - sum(w) / 2; parts.forEach(([t, colour], i) => { this.text(at, y, t, size, colour || this.C.ink, 'left', weight); at += w[i]; }); }
}
/* ---------- the dark stage of the films on the overview page: the same names, other colours (see stage.js) ---------- */
const NIGHT = {ink: '#eef5f9', soft: '#9db3c6', line: '#4d6d8a', faint: '#2b435c', paper: '#15293d', mint: '#17705f', teal: '#35dcb4', deep: '#5fe8c6', gold: '#a66d16', brown: '#ffc65c', rust: '#ff9d5c', sand: '#4d3a1c', red: '#ff7f9c', blush: '#7d2f4a', blue: '#6fc3ff', sky: '#245a92', plum: '#c79bff', lilac: '#58408f'};
const bright = h => { const v = [1, 3, 5].map(i => parseInt(h.slice(i, i + 2), 16)); return /^#[0-9a-f]{6}$/i.test(h) && .3 * v[0] + .59 * v[1] + .11 * v[2] > 140; };
const readable = (fill, ink) => fill && ink && bright(fill) && bright(ink) ? '#0b1826' : ink;     // dark words on a bright tile
/* ---------- things that many films draw ---------- */
const things = C => {
// On the dark stage solid things shine in their own colour.
const PAIRS = {[C.mint]: C.teal, [C.gold]: C.brown, [C.sky]: C.blue, [C.lilac]: C.plum, [C.blush]: C.red, [C.sand]: C.rust}, lit = (fill, edge) => C === NIGHT && edge && PAIRS[fill] === edge ? [edge, '#ffffff55'] : [fill, edge];
// Small shapes are drawn as plain tiles in their edge colour, because outlines would blur.
function shape(g, rows, x, y, z, fill = C.mint, edge = C.teal) { const big = z > 9; [fill, edge] = lit(fill, edge); if (!big && C === NIGHT) edge = fill; rows.forEach((v, i) => { for (let j = 0; j < v; j++) g.box(x + j * z + .5, y + i * z + .5, z - 1, z - 1, big ? fill : edge, big ? edge : null, big ? 3 : 0); }); }
const centred = (g, rows, cx, cy, z, fill, edge) => shape(g, rows, cx - (rows[0] || 0) * z / 2, cy - rows.length * z / 2, z, fill, edge);
// A strip that is peeled off a shape, drawn from its first square to its last. Gold counts −1.
function strip(g, {cells, sign}, x, y, z, k, label) {
  const at = ([i, j]) => [x + (j + .5) * z, y + (i + .5) * z], [fill, edge] = sign < 0 ? [C.gold, C.brown] : [C.teal, '#ffffff'], far = (cells.length - 1) * k, whole = Math.floor(far);
  const line = cells.slice(0, whole + 1).map(at); if (whole < cells.length - 1) { const [a, b] = [at(cells[whole]), at(cells[whole + 1])]; line.push([mix(a[0], b[0], far - whole), mix(a[1], b[1], far - whole)]); }
  g.line(line, fill, z * .52); g.disc(...line[0], z * .26, fill); g.text(...line[0], label, z * .42, readable(fill, sign < 0 ? C.ink : '#ffffff'), 'center', 700);
}
const spot = (cx, cy, r, h, p) => [cx + r * Math.sin(2 * Math.PI * h / p), cy - r * Math.cos(2 * Math.PI * h / p)];
const ring = (cx, cy, r, n, turn = 0) => span(n).map(i => spot(cx, cy, r, i + turn, n));
// A round chip with a number or a word on it.
function chip(g, x, y, r, words = '', fill = C.mint, edge = C.teal, ink = C.ink) { g.disc(x, y, r, fill, edge, Math.max(1.6, r / 9)); if (words !== '') g.text(x, y, words, r * (String(words).length > 2 ? .8 : 1.05), readable(fill, ink)); }
// A square card with a number or a word on it.
function card(g, x, y, z, words = '', fill = C.mint, edge = C.teal, ink = C.ink, size = z * .52) { g.box(x - z / 2, y - z / 2, z, z, fill, edge, z / 8, Math.max(1.4, z / 24)); if (words !== '') g.text(x, y, words, size, readable(fill, ink)); }
// Rows of boxes with entries, like a tableau. look(i, j, entry) may give [fill, edge, ink], or null for no box.
function boxes(g, rows, x, y, z, look = () => [], size = z * .5) { rows.forEach((row, i) => row.forEach((v, j) => { const l = look(i, j, v); if (l) card(g, x + (j + .5) * z, y + (i + .5) * z, z - 2, v ?? '', l[0] || C.mint, l[1] || C.teal, l[2] || C.ink, size); })); }
// Dots joined by lines. look: {r, name(i), dot(i): [fill, edge, ink], edge([a, b]): [colour, width, how much is drawn] or null}
function graph(g, at, edges, look = {}) {
  for (const e of edges) { const l = look.edge ? look.edge(e) : [C.line, 3, 1]; if (l) g.grow([at[e[0]], at[e[1]]], l[2] ?? 1, l[0], l[1] ?? 3); }
  at.forEach((p, i) => { const l = look.dot ? look.dot(i) : [C.mint, C.teal]; if (l) chip(g, ...p, look.r ?? 14, look.name ? look.name(i) : '', l[0], l[1], l[2]); });
}
// Upright bars for a list of numbers. Negative numbers hang below the line. o: {x, y, w, h, top, k(i), look(i, v), name(i), values}
function bars(g, list, o) {
  const {x, y, w, h, k = () => 1, look = (i, v) => v < 0 ? [C.gold, C.brown] : [C.mint, C.teal], name, values = true} = o, top = o.top ?? Math.max(...list.map(Math.abs), 1), step = w / list.length, size = o.size ?? Math.min(20, Math.max(17, step * .5));
  list.forEach((v, i) => { const a = k(i), tall = h * Math.abs(v) / top * a, [fill, edge] = look(i, v), wide = Math.min(step * .78, 64), [solid, rim] = lit(fill, edge), left = x + (i + .5) * step - wide / 2;
    if (tall > .3) g.box(left, v < 0 ? y : y - tall, wide, tall, solid, rim, 3); if (values) g.fade(a, () => g.text(x + (i + .5) * step, v < 0 ? y + tall + size * .8 : y - tall - size * .8, minus(v), size)); if (name) g.text(x + (i + .5) * step, v < 0 ? y - size * .8 : y + size, name(i), size, C.soft, 'center', 500); });
  g.line([[x, y], [x + w, y]], C.line, 2.5);
}
const HUES = [[C.mint, C.teal], [C.gold, C.brown], [C.sky, C.blue], [C.lilac, C.plum], [C.blush, C.red], [C.sand, C.rust]];
// Blocks piled up by their score. With runs, each run gets its own colour, and split (0 to 1) pulls the runs apart into rows.
function piles(g, counts, {cx = 290, y = 330, dx = 26, h = 22, k = () => 1, look, runs, split = 0, top = 40, rowGap = 40, axis = 1, every = 1, size = 17} = {}) {
  const scores = Object.keys(counts).map(Number).filter(s => counts[s]).sort((a, b) => a - b), X = s => cx + s * dx, draw = (s, l, yy, pair) => g.box(X(s) - dx / 2 + 1, yy - h + 1, dx - 2, h - 2, ...lit(...pair), Math.min(4, h / 4), h > 9 ? 1.6 : .8);
  if (runs) runs.forEach((run, r) => run.forEach(([s, l]) => g.fade(k(s, l), () => draw(s, l, mix(y - l * h, top + r * rowGap + h, split), HUES[r % 6]))));
  else for (const s of scores) span(counts[s]).forEach(l => g.fade(k(s, l), () => draw(s, l, y - l * h, look ? look(s, l) : HUES[0])));
  if (axis) { const lo = scores[0], hi = scores.at(-1); g.line([[X(lo) - dx * .6, y + 1], [X(hi) + dx * .6, y + 1]], C.line, 2.5); for (let s = lo; s <= hi; s++) if (s % every === 0) g.text(X(s), y + 17, minus(s), size, C.soft, 'center', 500); }
}
// Places on a circle with words in them, joined clockwise. Joins listed in marks (1 for the first place) are red, up to the join number shown.
function wheel(g, cx, cy, r, words, marks = [], {size = 24, z = 21, shown = 99, names = false} = {}) {
  const n = words.length, gap = (z + 5) / r;
  span(n).forEach(i => { const a = 2 * Math.PI * i / n - Math.PI / 2, b = a + 2 * Math.PI / n, on = marks.includes(i + 1) && i < shown; g.arc(cx, cy, r, a + gap, b - gap, on ? C.red : C.line, on ? 6 : 3); const e = b - gap, tip = [cx + r * Math.cos(e), cy + r * Math.sin(e)], d = on ? 9 : 6, u = [-Math.sin(e), Math.cos(e)], v = [Math.cos(e), Math.sin(e)]; g.area([[tip[0] + u[0] * d, tip[1] + u[1] * d], [tip[0] + v[0] * d * .7, tip[1] + v[1] * d * .7], [tip[0] - v[0] * d * .7, tip[1] - v[1] * d * .7]], on ? C.red : C.line); });
  words.forEach((w, i) => { const [x, y] = spot(cx, cy, r, i, n); chip(g, x, y, z, w); if (names) { const q = spot(cx, cy, r + z + 15, i, n); g.text(...q, i + 1, 17, C.soft, 'center', 500); } });
}
// Ticks for what is done and empty rings for what is left. items: [[words, done], ...]
function list(g, s, items, {x = 60, y = 90, gap = 62, from = .3, each = .9, size = 21} = {}) {
  items.forEach(([words, done], i) => g.fade(go(s, from + i * each, from + .5 + i * each), () => {
    const at = y + i * gap, lines = [].concat(words);
    g.disc(x, at, 17, done ? C.mint : C.sand, done ? C.teal : C.rust, 2.5); if (done) g.tick(x, at, 8, C.deep, 4); else g.text(x, at, '?', 22, C.brown, 'center', 700);
    lines.forEach((t, q) => g.text(x + 34, at + (q - (lines.length - 1) / 2) * size * 1.25, t, size, C.ink, 'left', 600));
  }));
}
// The last picture of a film about an open question: the question mark, the question, and that nobody knows yet.
function unsolved(g, s, lines, foot = 'No solution yet') {
  const beat = 1 + .03 * Math.sin(s * 2.4);
  g.fade(go(s, 0, .5), () => { g.disc(290, 96, 62 * beat, C.sand, C.rust, 4); g.text(290, 98, '?', 78, C.brown, 'center', 700); });
  lines.forEach((t, i) => g.fade(go(s, .6 + i * .5, 1.1 + i * .5), () => g.text(290, 206 + i * 36, t, 25)));
  g.fade(go(s, 1.4 + lines.length * .5, 2 + lines.length * .5), () => { g.box(170, 330, 240, 48, C.sand, C.rust, 24, 2.5); g.text(290, 354, foot, 23, C.brown, 'center', 700); });
}
// One-way arrows between dots. 'AB' is an arrow from A to B. Rewiring at a dot: add a shortcut for each trip through it, turn its arrows round, let opposite arrows cancel.
const shortcuts = (arrows, d) => arrows.filter(e => e[1] === d).flatMap(e => arrows.filter(f => f[0] === d).map(f => e[0] + f[1]));
function rewire(arrows, d) {
  const all = [...arrows.map(e => e.includes(d) ? e[1] + e[0] : e), ...shortcuts(arrows, d)], out = [];
  for (const e of all) { const i = out.indexOf(e[1] + e[0]); if (i < 0) out.push(e); else out.splice(i, 1); }
  return out;
}
// at: {A: [x, y], …}. o: {r, dot(name): [fill, edge], arrow(e): [colour, width, how strong, how far turned round (0 to 1)] or null}
function quiver(g, at, arrows, o = {}) {
  const r = o.r ?? 26;
  for (const e of arrows) { const l = o.arrow ? o.arrow(e) : [C.teal, 6, 1]; if (!l) continue; const p = at[e[0]], q = at[e[1]], m = between(p, q, .5), d = Math.hypot(q[0] - p[0], q[1] - p[1]), h = d / 2 - r - 7, twin = arrows.includes(e[1] + e[0]) ? 11 : 0, a = Math.atan2(q[1] - p[1], q[0] - p[0]) + Math.PI * (l[3] ?? 0), v = [h * Math.cos(a), h * Math.sin(a)]; m[0] -= (q[1] - p[1]) / d * twin; m[1] += (q[0] - p[0]) / d * twin; g.fade(l[2] ?? 1, () => g.arrow([m[0] - v[0], m[1] - v[1]], [m[0] + v[0], m[1] + v[1]], l[0], l[1] ?? 6)); }
  for (const d in at) { const l = o.dot ? o.dot(d) : [C.mint, C.teal]; if (l) chip(g, ...at[d], r, d, l[0], l[1]); }
}
// A point in space, turned around the upright axis and seen from a little above: [x, y, nearness].
function project([x, y, z], turn, tilt = .42) { const a = x * Math.cos(turn) + z * Math.sin(turn), b = z * Math.cos(turn) - x * Math.sin(turn); return [a, -y * Math.cos(tilt) + b * Math.sin(tilt), b * Math.cos(tilt) + y * Math.sin(tilt)]; }
const CUBE = {points: [-1, 1].flatMap(x => [-1, 1].flatMap(y => [-1, 1].map(z => [x, y, z]))), faces: [[0, 1, 3, 2], [4, 5, 7, 6], [0, 1, 5, 4], [2, 3, 7, 6], [0, 2, 6, 4], [1, 3, 7, 5]]};
const OCTAHEDRON = {points: [[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1]], faces: [0, 1].flatMap(a => [2, 3].flatMap(b => [4, 5].map(c => [a, b, c])))};
// A solid that bulges out everywhere, with the middle of space inside it. look: {fill, edge, dots, tilt}
function solid(g, {points, faces}, cx, cy, u, turn, {fill = C.mint, edge = C.teal, dots = 6, tilt} = {}) {
  const P = points.map(p => project(p, turn, tilt)), at = i => [cx + P[i][0] * u, cy + P[i][1] * u], near = f => { const [a, b, c] = [f[0], f[1], f[2]].map(i => P[i]), u = b.map((v, i) => v - a[i]), v = c.map((w, i) => w - a[i]), n = [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]]; return n[2] * Math.sign(n[0] * a[0] + n[1] * a[1] + n[2] * a[2]); };
  faces.filter(f => near(f) <= 0).forEach(f => g.area(f.map(at), null, C.line, 3)); faces.filter(f => near(f) > 0).sort((a, b) => near(a) - near(b)).forEach(f => g.fade(.86, () => g.area(f.map(at), fill, edge, 3.5)));
  if (dots) points.forEach((_, i) => { if (faces.some(f => f.includes(i) && near(f) > 0)) g.disc(...at(i), dots, edge); });
}
// The subtraction trick: 1s down the left side, the counts down the right side, and each number inside is the one up right minus the one up left.
function tower(counts) { const T = [[1]]; for (let i = 1; i <= counts.length + 1; i++) { const a = T[i - 1], r = [1]; for (let j = 1; j < a.length; j++) r.push(a[j] - a[j - 1]); if (i <= counts.length) r.push(counts[i - 1]); T.push(r); } return T; }
function drawTower(g, counts, cx, y, {dx = 76, dy = 56, size = 27, k = () => 1, look = () => null} = {}) {
  const T = tower(counts), last = T.length - 1;
  T.forEach((r, i) => r.forEach((v, j) => g.fade(k(i, j), () => { const l = look(i, j) || (i === last ? [C.gold, C.brown] : j === 0 || j === i ? [C.sky, C.blue] : [C.paper, C.line]); g.disc(cx + (j - i / 2) * dx, y + i * dy, size * .95, v < 0 ? C.blush : l[0], v < 0 ? C.red : l[1], 2); g.text(cx + (j - i / 2) * dx, y + i * dy, minus(v), size, v < 0 ? C.red : C.ink); })));
}
// Columns of pieces, each piece sent to its own piece in the next column, up to the middle.
function layers(g, counts, {x = 70, w = 440, y = 180, z = 42, k = () => 1, link = 0} = {}) {
  const X = i => x + i * w / (counts.length - 1), Y = (i, a) => y + (a - (counts[i] - 1) / 2) * z;
  for (let i = 0; i < (counts.length - 1) / 2; i++) span(counts[i]).forEach(a => g.grow([[X(i), Y(i, a)], [X(i + 1), Y(i + 1, a)]], link * 2 - i, C.rust, 4));
  counts.forEach((v, i) => span(v).forEach(a => g.fade(k(i), () => g.box(X(i) - z * .37, Y(i, a) - z * .37, z * .74, z * .74, C.mint, C.teal, 5, 2.5)))); return X;
}
// A shuffle: coloured dots on top, each one sent to its place below. w[i] is the place of dot i, counted from 0.
function shuffle(g, w, x, y, {dx = 44, dy = 70, r = 13, k = 1, names = 0} = {}) { const X = i => x + (i - (w.length - 1) / 2) * dx; w.forEach((v, i) => g.grow([[X(i), y], [X(v), y + dy]], k, HUES[i % 6][1], r / 3.2)); w.forEach((v, i) => { chip(g, X(i), y, r, names ? i + 1 : '', ...HUES[i % 6]); if (k >= 1) chip(g, X(v), y + dy, r, names ? i + 1 : '', ...HUES[i % 6]); }); }
// All orders of 1 … n in layers, by the number of neighbour swaps from 12…n. Lines join orders one layer apart that differ by swapping two numbers.
function orders(n) {
  const all = permutations(span(n).map(i => i + 1)).map(w => ({w: w.join(''), h: w.flatMap((a, i) => w.slice(i + 1).filter(b => b < a)).length})), LINKS = [];
  all.forEach(a => all.forEach(b => { if (b.h === a.h + 1 && [...a.w].filter((c, i) => c !== b.w[i]).length === 2) LINKS.push([a.w, b.w]); }));
  const above = {}, reach = w => above[w] ??= new Set([w, ...LINKS.filter(l => l[0] === w).flatMap(l => [...reach(l[1])])]);
  const place = (x, y, w, h) => { const top = Math.max(...all.map(a => a.h)), at = {}; for (let r = 0; r <= top; r++) { const row = all.filter(a => a.h === r).sort((a, b) => a.w < b.w ? -1 : 1); row.forEach((a, i) => { at[a.w] = [x + w * (i + .5) / row.length, y - h * r / top]; }); } return at; };
  return {all, links: LINKS, place, between: (a, b) => all.map(v => v.w).filter(v => reach(a).has(v) && reach(v).has(b))};
}
// The curve of f from x = a to x = b in a frame, drawn as k goes from 0 to 1, with its zero line. low and high: what the top and bottom of the frame stand for.
function curve(g, f, {a, b, low, high, x = 60, y = 40, w = 460, h = 280, k = 1, colour = C.blue, width = 5, zero = 1, marks = [], roots = []}) {
  const X = v => x + (v - a) / (b - a) * w, Y = v => y + h - (Math.min(high, Math.max(low, v)) - low) / (high - low) * h, pts = [];
  if (zero) { g.line([[x, Y(0)], [x + w, Y(0)]], C.soft, 2.5); marks.forEach(m => { g.line([[X(m), Y(0) - 5], [X(m), Y(0) + 5]], C.soft, 2.5); g.text(X(m), Y(0) + 20, minus(m), 18, C.soft); }); }
  for (let i = 0; i <= 160; i++) { const v = a + (b - a) * i / 160, u = f(v); if (u >= low && u <= high) pts.push([X(v), Y(u)]); } g.grow(pts, k, colour, width);
  roots.forEach(r => g.disc(X(r), Y(0), 9, C.gold, C.brown, 3)); return {X, Y};
}
return {C, curve, orders, shuffle, project, CUBE, OCTAHEDRON, solid, tower, drawTower, layers, shortcuts, rewire, quiver, strip, shape, centred, spot, ring, chip, card, boxes, graph, bars, list, unsolved, piles, HUES, wheel};
};
const K = {character, peels, signOf, mod, minus, sum, span, partitions, permutations, choose, times, dice, up, down, poly, ease, go, mix, between, Pen, tally, partitionCounts, cutRuns, ...things(C)};
K.dark = {...K, ...things(NIGHT)};

/* ---------- the player ---------- */
const PARTS = {p: 'Problem', s: 'Solution', k: 'What’s known', o: 'Still open', l: 'Left to do', d: 'Proposed proof', a: 'Announced'};
function node(tag, attrs = {}, parent, text) { const el = document.createElement(tag); for (const k in attrs) el.setAttribute(k, attrs[k]); if (text !== undefined) el.textContent = text; parent?.append(el); return el; }
// f: {name, scenes: [[seconds, part, caption, paint], ...]}. o: {href, source, fine, still, ended}
function player(panel, f, o = {}) {
  const long = sum(f.scenes.map(x => x[0])), starts = f.scenes.map((_, i) => sum(f.scenes.slice(0, i).map(x => x[0]))), used = [...new Set(f.scenes.map(x => x[1]))];
  const holder = node('div', {class: 'graph'}, panel), canvas = node('canvas', {role: 'img', 'aria-label': used.map(p => PARTS[p] + ': ' + f.scenes.filter(x => x[1] === p).map(x => x[2]).join(' ')).join(' ')}, holder), pen = new Pen(canvas, o.fine);
  const words = node('p', {class: 'play-words', 'aria-hidden': 'true'}, panel), row = node('div', {class: 'play-row'}, panel);
  const play = node('button', {type: 'button', class: 'play-go'}, row);
  const parts = node('div', {class: 'play-pick', role: 'group', 'aria-label': 'Part of the film'}, row), picks = used.map(p => { const b = node('button', {type: 'button'}, parts, PARTS[p]); b.onclick = () => { touch(); seek(starts[f.scenes.findIndex(x => x[1] === p)]); run(true); }; return b; });
  const bar = node('input', {type: 'range', min: 0, max: long, step: .1, value: 0, 'aria-label': 'Place in the film'}, row);
  if (o.href) node('a', {href: o.href}, row, o.source + ' →');
  let t = 0, on = false, last = 0, frame = 0, scene = -1, touched = false;
  const touch = () => { touched = true; panel.dispatchEvent(new Event('touched', {bubbles: true})); };
  function show(at = t) {
    const i = Math.max(0, starts.filter(a => a <= at).length - 1), [, part, say, paint] = f.scenes[i];
    pen.start(); paint(pen, Math.min(at - starts[i], f.scenes[i][0]));
    if (i !== scene) { scene = i; words.replaceChildren(); node('b', {}, words, PARTS[part] + ' '); words.append(say); picks.forEach((b, k) => b.setAttribute('aria-pressed', String(used[k] === part))); }
    bar.value = t; bar.setAttribute('aria-valuetext', PARTS[part] + ', ' + Math.round(t) + ' of ' + Math.round(long) + ' seconds');
  }
  function seek(v) { t = Math.min(long, Math.max(0, v)); show(); }
  function tick(now) { if (!on) return; t += Math.min(.1, Math.max(0, now - last) / 1000); last = now; if (t >= long) { t = long; show(); run(false); o.ended?.(); return; } show(); frame = requestAnimationFrame(tick); }
  function run(yes) { cancelAnimationFrame(frame); on = yes; if (yes) { if (t >= long) t = 0; last = performance.now(); frame = requestAnimationFrame(tick); } play.textContent = yes ? 'Pause' : t >= long ? 'Again' : 'Play'; }
  play.onclick = () => { touch(); run(!on); };
  bar.oninput = () => { touch(); run(false); seek(+bar.value); };
  const rest = () => show(!touched && !t && o.still ? f.scenes[0][0] - .001 : t);     // before the first press: a finished picture, not an empty one
  document.fonts?.ready.then(() => { if (!on) rest(); });
  run(false); rest();
  return {seek, run, long, get on() { return on; }, get touched() { return touched; }};
}

/* ---------- one film per file ---------- */
const FILMS = {};
window.films = {
  K, PARTS, FILMS, player, node,
  // A film of one minute on the dark stage. films/stage.js replaces this; without it only the facts of the film can be read.
  short(id, make) { FILMS[id] = {id, ...make(K.dark)}; },
  add(id, make) { FILMS[id] = {id, ...make(K)}; },
  // The section on a problem's own page. It stays still until it is played.
  section(id) {
    const f = FILMS[id]; if (!f) return null;
    const root = node('section', {class: 'problem-box film-box', id: 'film', 'aria-label': 'Animation'}), head = node('div', {class: 'pb-head'}, root);
    node('h2', {}, head, f.name);
    const panel = node('div', {class: 'play'}, node('div', {class: 'pb-body'}, root)), p = player(panel, f, {fine: 3, still: true}), t = new URLSearchParams(location.search).get('t');
    if (t) p.seek(+t);
    if ('IntersectionObserver' in window) new IntersectionObserver(es => { if (!es[es.length - 1].isIntersecting) p.run(false); }).observe(root);
    return root;
  }
};
})();
