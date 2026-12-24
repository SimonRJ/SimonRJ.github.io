// The moving pictures on the overview page: five short films, each showing a problem and then its solution.
// The films play in turn until the visitor uses a control. They are drawn live, so every picture is
// calculated here. research/tools/check_play.py, check_films.js and check_folds.js check them.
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
const hour = (shape, p = 5) => mod(shape[0] - shape.length, p);
// The rule of the OPAC-001 paper for the 30 partitions of 9, as its Lean function turn5 gives it. Six circles of five.
const CIRCLES = ['72 81 6111 32211 42111', '63 51111 222111 22221 54', '333 441 321111 621 3222', '4221 3111111 111111111 33111 3321', '4311 432 522 9 711', '2211111 5211 531 411111 21111111']
  .map(c => c.split(' ').map(s => [...s].map(Number)));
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
// Share of the partitions of n with exactly j ones, for j = 0, 1, ..., top.
function onesShare(n, top) {
  const p = [1, ...Array(n).fill(0)];
  for (let k = 1; k <= n; k++) for (let i = k; i <= n; i++) p[i] += p[i - k];
  return span(top + 1).map(j => (p[n - j] - p[n - j - 1]) / p[n]);
}
const LIMIT = n => Math.round(16 / 25 * Math.sqrt(n)), THETA = 1 - Math.exp(-16 * Math.PI / (25 * Math.sqrt(6)));
const around = (h, i, j) => [[i - 1, j], [i + 1, j], [i, j - 1], [i, j + 1]].filter(([a, b]) => h[a]?.[b] !== undefined);
// A tile can flip when its number is above all its neighbours (−2) or below them all (+2).
function flipStep(h, i, j) {
  const d = new Set(around(h, i, j).map(([a, b]) => h[a][b] - h[i][j]));
  return d.size === 1 ? 2 * [...d][0] : 0;
}
// Gupta's distance formula: half the differences to the goal, measured from the best single number.
function flipsLeft(h, goal = (i, j) => i + j) {
  const gap = h.flatMap((row, i) => row.map((v, j) => (goal(i, j) - v) / 2));
  const q = gap.map(v => v - gap[0]).sort((a, b) => a - b), mid = q[q.length >> 1];
  return sum(q.map(v => Math.abs(v - mid)));
}
const slope = (m, n) => span(m).map(i => span(n).map(j => 4 - i - j));
// The shortest way from the slope to its opposite, one flip at a time: [[row, column], ...]
function insideOut(m, n) {
  const h = slope(m, n), plan = [];
  while (flipsLeft(h)) {
    const now = flipsLeft(h);
    const next = span(m * n).map(k => [Math.floor(k / n), k % n]).find(([i, j]) => { const d = flipStep(h, i, j); if (!d) return false; h[i][j] += d; if (flipsLeft(h) < now) return true; h[i][j] -= d; return false; });
    plan.push(next);
  }
  return plan;
}
const farthest = (m, n) => { const r = Math.min(m, n), s = Math.max(m, n); return r * (3 * s * s + r * r - 4 + 3 * ((r + s) % 2)) / 12; };
// Mountain (+1) and valley (−1) creases. In the first, third, ... row the side creases read the other way round.
const sideFold = (h, i, j) => (i % 2 ? 1 : -1) * Math.sign(h[i][j + 1] - h[i][j]);
const rowFold = (h, i, j) => Math.sign(h[i + 1][j] - h[i][j]);
const STAIRS = [[0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [2, 0]], BLOCK = [[0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2]];
const reached = (cells, n = 5) => { const has = new Set(cells.map(String)), out = new Map(); for (const [i, j] of cells) for (const c of [[i - 1, j], [i + 1, j], [i, j - 1], [i, j + 1]]) if (c.every(v => v >= 0 && v < n) && !has.has(String(c))) out.set(String(c), c); return [...out.values()]; };
const oldLimit = k => { let v = 1; for (let i = 1; i <= k; i++) v *= 2 * i; return v; }; // k! times 2 to the power k
const COLOURING = ['012', '110', '020', '221', '102', '001', '211', '202', '121'].map(s => [...s].map(Number));

/* ---------- drawing ---------- */
const C = {ink: '#17283c', soft: '#546675', line: '#94b5ae', faint: '#cbdad5', paper: '#fcfcf8', mint: '#dcece6', teal: '#36776e', deep: '#0a645a', gold: '#eab45f', brown: '#89561a', rust: '#c17f25', sand: '#fdf0d6', red: '#c0501f', blue: '#3b6fb5', plum: '#7d5a9e'};
const ease = x => { x = Math.min(1, Math.max(0, x)); return x * x * (3 - 2 * x); };
const go = (s, from, to) => ease((s - from) / (to - from));
const mix = (a, b, k) => a + (b - a) * k;
class Pen {
  constructor(canvas) { this.canvas = canvas; this.c = canvas.getContext('2d'); canvas.width = 1160; canvas.height = 800; }
  start() { const c = this.c; c.setTransform(2, 0, 0, 2, 0, 0); c.globalAlpha = 1; c.clearRect(0, 0, 580, 400); }
  fade(a, f) { if (a <= 0) return; const c = this.c, was = c.globalAlpha; c.globalAlpha = was * Math.min(1, a); f(); c.globalAlpha = was; }
  box(x, y, w, h, fill, edge, r = 2, width = 1.4) { const c = this.c; c.beginPath(); if (r && c.roundRect) c.roundRect(x, y, w, h, Math.min(r, w / 2, h / 2)); else c.rect(x, y, w, h); if (fill) { c.fillStyle = fill; c.fill(); } if (edge) { c.strokeStyle = edge; c.lineWidth = width; c.stroke(); } }
  disc(x, y, r, fill, edge, width = 1.6) { const c = this.c; c.beginPath(); c.arc(x, y, Math.max(0, r), 0, 7); if (fill) { c.fillStyle = fill; c.fill(); } if (edge) { c.strokeStyle = edge; c.lineWidth = width; c.stroke(); } }
  line(points, colour, width = 2, dash) { const c = this.c; c.beginPath(); points.forEach(([x, y], i) => i ? c.lineTo(x, y) : c.moveTo(x, y)); c.strokeStyle = colour; c.lineWidth = width; c.lineCap = c.lineJoin = 'round'; c.setLineDash(dash || []); c.stroke(); c.setLineDash([]); }
  area(points, fill, edge, width = 2) { const c = this.c; c.beginPath(); points.forEach(([x, y], i) => i ? c.lineTo(x, y) : c.moveTo(x, y)); c.closePath(); if (fill) { c.fillStyle = fill; c.fill(); } if (edge) { c.strokeStyle = edge; c.lineWidth = width; c.lineJoin = 'round'; c.stroke(); } }
  text(x, y, words, size = 20, colour = C.ink, align = 'center', weight = 600) { const c = this.c; c.font = weight + ' ' + size + 'px Inter, system-ui, sans-serif'; c.fillStyle = colour; c.textAlign = align; c.textBaseline = 'middle'; c.fillText(words, x, y + size * .04); }
}
const width = (shape, z) => shape[0] * z, height = (shape, z) => shape.length * z;
// Small shapes are drawn as plain tiles in their edge colour, because outlines would blur.
function shapeAt(g, shape, x, y, z, fill = C.mint, edge = C.teal) { const big = z > 9; shape.forEach((v, i) => { for (let j = 0; j < v; j++) g.box(x + j * z + .5, y + i * z + .5, z - 1, z - 1, big ? fill : edge, big ? edge : null, big ? 3 : 0); }); }
const centred = (g, shape, cx, cy, z, fill, edge) => shapeAt(g, shape, cx - width(shape, z) / 2, cy - height(shape, z) / 2, z, fill, edge);
const spot = (cx, cy, r, h, p) => [cx + r * Math.sin(2 * Math.PI * h / p), cy - r * Math.cos(2 * Math.PI * h / p)];
function dial(g, cx, cy, r, p, hand, lit = () => 0, size = 18) {
  g.disc(cx, cy, r, C.paper, C.line, 2);
  if (hand !== null) { g.line([[cx, cy], spot(cx, cy, r - size * 1.6, hand, p)], C.rust, size / 4); g.disc(cx, cy, size / 4, C.deep); }
  for (let h = 0; h < p; h++) { const [x, y] = spot(cx, cy, r, h, p), on = lit(h); g.disc(x, y, size, on ? C.deep : C.paper, on ? C.deep : C.line); g.text(x, y, h, size * 1.05, on ? '#fff' : C.ink); }
}

/* ---------- film 1: OPAC-001 ---------- */
const NINE = partitions(9), HOME = CIRCLES[0];
const CORNER = [[290, 48], [488, 150], [434, 336], [146, 336], [92, 150]];
const gridSpot = k => [50 + k % 8 * 69, 52 + Math.floor(k / 8) * 98];
const hourSpot = (() => { const seen = [0, 0, 0, 0, 0]; return NINE.map(s => { const h = hour(s), n = seen[h]++; return [CORNER[h][0] + (n % 3 - 1) * 49, CORNER[h][1] + (Math.floor(n / 3) - .5) * 45]; }); })();
// Squares that both shapes have stay where they are. The others move across.
function morph(g, from, to, k, x, y, z) {
  const cells = s => s.flatMap((v, i) => span(v).map(j => [i, j])), has = (s, [i, j]) => (s[i] || 0) > j;
  for (const [i, j] of cells(from)) if (has(to, [i, j])) g.box(x + j * z + 1, y + i * z + 1, z - 2, z - 2, C.mint, C.teal, 3);
  const out = cells(from).filter(c => !has(to, c)), into = cells(to).filter(c => !has(from, c));
  out.forEach(([i, j], q) => { const [a, b] = into[q]; g.box(x + mix(j, b, k) * z + 1, y + mix(i, a, k) * z + 1 - Math.sin(Math.PI * k) * 8, z - 2, z - 2, C.gold, C.brown, 3); });
}
const clockFilm = {id: 'clock', name: 'Ranks on a clock', href: '/problems/opac-001.html', source: 'OPAC-001', scenes: [
  [4.5, 0, 'There are 30 ways to set out 9 squares in rows, with no row longer than the one above.', (g, s) => {
    NINE.forEach((shape, k) => g.fade(go(s, .06 * k, .06 * k + .4), () => centred(g, shape, ...gridSpot(k), 6)));
  }],
  [8, 0, 'Give each shape a score: its longest row minus its number of rows. Put the score on a clock with five hours.', (g, s) => {
    const show = go(s, 0, .5) * (1 - go(s, 4.2, 4.8)), fly = go(s, 4.6, 6.6);
    g.fade(go(s, 4.4, 5.4), () => dial(g, 290, 206, 62, 5, null, undefined, 15));
    NINE.forEach((shape, k) => { const a = gridSpot(k), b = hourSpot[k]; g.fade(1 - show * .88, () => centred(g, shape, mix(a[0], b[0], fly), mix(a[1], b[1], fly), mix(6, 4.8, fly))); });
    g.fade(show, () => {
      shapeAt(g, HOME[0], 60, 120, 30);
      g.fade(go(s, .7, 1.1), () => { g.line([[60, 104], [268, 104]], C.rust, 3); g.text(164, 86, 'longest row 7'); });
      g.fade(go(s, 1.4, 1.8), () => { g.line([[44, 121], [44, 179]], C.rust, 3); g.text(50, 204, '2 rows', 20, C.ink, 'left'); });
      g.fade(go(s, 2, 2.4), () => g.text(164, 270, '7 − 2 = 5', 30));
      const turn = 5 * go(s, 2.3, 3.6); dial(g, 420, 200, 100, 5, turn, h => turn > 4.95 && h === 0, 21);
    });
  }],
  [5.5, 0, 'Every hour gets exactly six shapes. Can one rule move every shape on by one hour?', (g, s) => {
    NINE.forEach((shape, k) => centred(g, shape, ...hourSpot[k], 4.8, hour(shape) === Math.floor(s / .45) && s < 2.25 ? C.gold : C.mint, hour(shape) === Math.floor(s / .45) && s < 2.25 ? C.rust : C.teal));
    dial(g, 290, 206, 62, 5, null, undefined, 15);
    for (let h = 0; h < 5; h++) g.fade(go(s, 2.6 + .25 * h, 3 + .25 * h), () => { const [x, y] = spot(290, 206, 97, h + .5, 5), [u, v] = spot(290, 206, 97, h + .62, 5), a = Math.atan2(v - y, u - x); g.line([spot(290, 206, 97, h + .34, 5), spot(290, 206, 98, h + .42, 5), [x, y], spot(290, 206, 98, h + .58, 5), [u, v]], C.rust, 3); for (const b of [a + .5, a - .5]) g.line([[u, v], [u - 10 * Math.cos(b), v - 10 * Math.sin(b)]], C.rust, 3); });
    g.fade(go(s, 3.9, 4.4), () => g.text(290, 206, '?', 44, C.rust));
  }],
  [11.5, 1, 'Simon Watts found one. Each time some squares move, and the shape goes on by exactly one hour. After five moves it is home.', (g, s) => {
    const step = Math.min(5, Math.floor(s / 1.9)), k = step < 5 ? go(s - step * 1.9, .7, 1.7) : 0, now = HOME[step % 5], next = HOME[(step + 1) % 5];
    if (step < 5) morph(g, now, next, k, 26, 60, 28); else shapeAt(g, HOME[0], 26, 60, 28, C.gold, C.brown);
    dial(g, 440, 190, 100, 5, mod(step + k, 5), h => step >= 5 || h <= step, 21);
    g.text(26, 262, step < 5 && k > .02 && k < .98 ? '' : now[0] + ' − ' + now.length + ' = ' + minus(now[0] - now.length) + ', hour ' + hour(now), 22, C.ink, 'left');
    g.text(26, 330, now.join(' + '), 20, C.soft, 'left', 500);
  }],
  [6.5, 1, 'His rule sorts all 30 shapes into six circles like this one, with nothing left over.', (g, s) => {
    CIRCLES.forEach((ring, c) => { const cx = 98 + c % 3 * 192, cy = 102 + Math.floor(c / 3) * 198; g.fade(go(s, .22 * c, .22 * c + .5), () => {
      g.disc(cx, cy, 44, null, C.line, 2);
      ring.forEach(shape => { const [x, y] = spot(cx, cy, 70, hour(shape), 5), at = mod(s * .9, 5), near = Math.min(mod(at - hour(shape), 5), mod(hour(shape) - at, 5)); centred(g, shape, x, y, 4.6, near < .3 ? C.gold : C.mint, near < .3 ? C.rust : C.teal); });
      g.disc(...spot(cx, cy, 44, s * .9, 5), 5, C.rust);
    }); });
  }],
  [7, 1, 'It works for 4, 9, 14, 19 and so on, and with seven hours for 5, 12, 19 and so on. A computer has checked the proof in Lean 4.', (g, s) => {
    for (const [cx, p, words] of [[155, 5, '4, 9, 14, 19, …'], [425, 7, '5, 12, 19, 26, …']]) g.fade(go(s, p === 5 ? 0 : .8, p === 5 ? .6 : 1.4), () => { dial(g, cx, 160, 100, p, mod(Math.floor(s) + go(s % 1, .4, .9), p), () => 0, 19); g.text(cx, 312, words, 24); g.text(cx, 344, 'squares', 20, C.soft, 'center', 500); });
  }]
]};

/* ---------- film 2: OPAC-038 ---------- */
const SEVEN = partitions(7), LISTS = [...SEVEN].reverse(), TABLE = SEVEN.map(s => LISTS.map(m => character(s, m))), MINUS = TABLE.map(r => r.filter(v => v < 0).length);
const ONES = onesShare(1000, 90), STOP = LIMIT(1000);
// The small example: the shape 2 + 1, and the three numbers in its row.
const SMALL = [2, 1], COLUMNS = [[1, 1, 1], [2, 1], [3]], ENTRY = COLUMNS.map(m => sum(peels(SMALL, m).map(signOf)));
const EXAMPLE = {shape: [4, 3], list: [3, 2, 2]}; EXAMPLE.ways = peels(EXAMPLE.shape, EXAMPLE.list).reverse();
const signed = v => (v < 0 ? '−' : '+') + Math.abs(v), tint = v => v < 0 ? [C.gold, C.brown] : v ? [C.mint, C.teal] : [C.paper, C.line];
// The row at the bottom. done: how many numbers are filled in. now: the column at work, from its progress k.
function smallRow(g, done, now = -1, k = 0) {
  g.line([[20, 268], [560, 268]], C.faint, 1.5); shapeAt(g, SMALL, 58, 304, 30);
  COLUMNS.forEach((m, i) => { const x = 215 + i * 122, known = i < done ? 1 : i === now ? k : 0, [fill, edge] = tint(ENTRY[i]);
    g.text(x + 45, 290, m.join(' + '), 19, i === now ? C.red : C.soft, 'center', i === now ? 700 : 500);
    g.box(x, 306, 90, 62, C.paper, i === now ? C.red : C.line, 7, i === now ? 2.5 : 1.4);
    if (known) g.fade(known, () => { g.box(x, 306, 90, 62, fill, edge, 7, 2); g.text(x + 45, 337, minus(ENTRY[i]), 32); }); else g.text(x + 45, 337, '?', 28, C.line);
  });
}
function strip(g, {cells, sign}, x, y, z, k, label) {
  const at = ([i, j]) => [x + (j + .5) * z, y + (i + .5) * z], [fill, edge] = sign < 0 ? [C.gold, C.brown] : [C.teal, '#fff'], far = (cells.length - 1) * k, whole = Math.floor(far);
  const line = cells.slice(0, whole + 1).map(at); if (whole < cells.length - 1) { const [a, b] = [at(cells[whole]), at(cells[whole + 1])]; line.push([mix(a[0], b[0], far - whole), mix(a[1], b[1], far - whole)]); }
  g.line(line, fill, z * .52); g.disc(...line[0], z * .26, fill); g.text(...line[0], label, z * .42, sign < 0 ? C.ink : '#fff', 'center', 700);
}
// A shape with its strips coming off in turn. k counts the strips taken so far.
function peeling(g, shape, way, x, y, z, k, label) {
  const gone = new Map(way.flatMap((s, q) => s.cells.map(c => [String(c), q])));
  shape.forEach((v, i) => { for (let j = 0; j < v; j++) { const off = go(k, gone.get(i + ',' + j) + .35, gone.get(i + ',' + j) + .8); g.box(x + j * z + .5, y + i * z + .5, z - 1, z - 1, C.paper, C.faint, 3); g.fade(1 - off, () => g.box(x + j * z + .5, y + i * z + .5, z - 1, z - 1, C.mint, C.teal, 3)); } });
  way.forEach((s, q) => { const on = go(k, q, q + .7); if (on > 0) strip(g, s, x, y, z, on, label(s, q)); });
}
// All 15 rows for 7 squares. rows: how many are shown. narrow: 0 with numbers, 1 as small squares that leave room for the bars.
function bigTable(g, rows, narrow, ring) {
  const w = mix(34, 20, narrow), left = mix(62, 84, narrow);
  TABLE.forEach((row, i) => g.fade(rows - i, () => { const y = 14 + i * 25, last = i === 14 && narrow > .5;
    centred(g, SEVEN[i], mix(30, 40, narrow), y + 10, 3.2, last ? C.gold : C.mint, last ? C.brown : C.teal);
    row.forEach((v, j) => { const [fill, edge] = tint(v); g.box(left + j * w, y, w - 2, 20, fill, v < 0 ? edge : C.line, 2, .8); g.fade(1 - 2 * narrow, () => g.text(left + j * w + w / 2 - 1, y + 10, minus(v), 16)); }); }));
  const i = SEVEN.findIndex(s => String(s) === String(EXAMPLE.shape)), j = LISTS.findIndex(s => String(s) === String(EXAMPLE.list));
  g.fade(ring, () => g.box(left + j * w - 3, 14 + i * 25 - 3, w + 4, 26, null, C.red, 4, 3));
}
function meter(g, y, share, marks) { g.box(20, y, 540, 22, C.paper, C.line, 4); if (share > 0) g.box(20, y, 540 * share, 22, C.gold, C.brown, 4); for (const [f, words, side] of marks) { g.line([[20 + 540 * f, y - 7], [20 + 540 * f, y + 32]], C.ink, 2.5); g.text(20 + 540 * f + (side === 'right' ? 4 : -4), y + 46, words, 19, C.soft, side, 500); } }
const TOWER = [[4, 250], [3, 200], [3, 155], [2, 112]];
const signFilm = {id: 'signs', name: 'The most minus signs', href: '/problems/opac-038.html', source: 'OPAC-038', scenes: [
  [7.5, 0, 'In the mathematics of shuffling, every shape made of squares has its own row of numbers. Here is how to work them out.', (g, s) => {
    g.fade(go(s, .1, .6), () => shapeAt(g, SMALL, 225, 60, 64)); g.fade(go(s, 1.2, 1.7), () => smallRow(g, 0));
  }],
  [10.5, 0, 'Column 1 + 1 + 1: peel off one square at a time, so that a proper shape is always left. There are 2 ways, so the number is 2.', (g, s) => {
    const ways = peels(SMALL, COLUMNS[0]);
    ways.forEach((way, i) => g.fade(go(s, .3 + i * 3.4, .8 + i * 3.4), () => { const x = 96 + i * 254; g.text(x + 67, 36, i ? 'second way' : 'first way', 20, C.soft); peeling(g, SMALL, way, x, 60, 67, (s - 1 - i * 3.4) / .9, (_, q) => q + 1); g.fade(go(s, 3.8 + i * 3.4, 4.2 + i * 3.4), () => g.text(x + 67, 226, '+1', 30, C.deep, 'center', 700)); }));
    smallRow(g, 0, 0, go(s, 8, 8.5));
  }],
  [9.5, 0, 'Column 2 + 1: first peel a strip of 2. Both tries leave a square out of place. There are no ways, so the number is 0.', (g, s) => {
    [[[0, 0], [0, 1]], [[0, 0], [1, 0]]].forEach((off, i) => g.fade(go(s, .3 + i * 3, .8 + i * 3), () => {
      const x = 96 + i * 254, k = go(s, 1.4 + i * 3, 2.4 + i * 3), dx = i ? -38 * k : 0, dy = i ? 0 : -38 * k, z = 67;
      for (const [a, b] of [[0, 0], [0, 1], [1, 0]]) { const out = off.some(c => c[0] === a && c[1] === b); g.fade(out ? 1 - .4 * k : 1, () => g.box(x + b * z + 1 + (out ? dx : 0), 60 + a * z + 1 + (out ? dy : 0), z - 2, z - 2, out ? C.sand : C.mint, out ? C.rust : C.teal, 4)); }
      g.fade(go(s, 2.5 + i * 3, 2.9 + i * 3), () => { const [a, b] = i ? [0, 1] : [1, 0], u = x + (b + .5) * z, v = 60 + (a + .5) * z; g.line([[u - 15, v - 15], [u + 15, v + 15]], C.red, 6); g.line([[u + 15, v - 15], [u - 15, v + 15]], C.red, 6); g.text(x + 67, 226, i ? 'gap on its left' : 'gap above it', 20, C.red); });
    }));
    smallRow(g, 1, 1, go(s, 7, 7.5));
  }],
  [9, 0, 'Column 3: one strip of 3 takes the whole shape. It covers 2 rows, and that flips its sign. The number is −1.', (g, s) => {
    const [way] = peels(SMALL, COLUMNS[2]); peeling(g, SMALL, way, 150, 60, 67, (s - .8) / 2, () => '');
    [0, 1].forEach(i => g.fade(go(s, 2.9 + i * .8, 3.2 + i * .8), () => { g.line([[306, 93 + i * 67], [336, 93 + i * 67]], C.brown, 2.5); g.text(346, 93 + i * 67, i ? 'row 2 flips it: −1' : 'row 1 starts at +1', 21, i ? C.brown : C.deep, 'left'); }));
    smallRow(g, 2, 2, go(s, 6, 6.5));
  }],
  [8, 0, 'Each extra row flips the sign again. In a longer way, multiply the signs of its strips. Then add up all the ways.', (g, s) => {
    [[[0, 0], [0, 1], [0, 2]], [[1, 0], [0, 0], [0, 1]], [[2, 0], [1, 0], [0, 0]]].forEach((cells, i) => { const one = {cells, sign: i % 2 ? -1 : 1}, z = 48, x = [40, 262, 462][i], w = [144, 96, 48][i];
      g.fade(go(s, .3 + i * 1.3, .7 + i * 1.3), () => { cells.forEach(([a, b]) => g.box(x + b * z + .5, 80 + a * z + .5, z - 1, z - 1, C.paper, C.line, 3)); strip(g, one, x, 80, z, go(s, .5 + i * 1.3, 1.4 + i * 1.3), ''); g.text(x + w / 2, 262, i ? i + 1 + ' rows' : '1 row', 21, C.soft); g.text(x + w / 2, 306, signed(one.sign), 40, i % 2 ? C.brown : C.deep, 'center', 700); }); });
  }],
  [11.5, 0, 'Try 7 squares in rows of 4 and 3, with column 3 + 2 + 2. There are 3 ways, and they add up to −1.', (g, s) => {
    const {shape, list, ways} = EXAMPLE, z = 42; g.text(290, 30, 'strips of ' + list[0] + ', then ' + list[1] + ', then ' + list[2], 21, C.soft);
    ways.forEach((way, i) => { const x = 8 + i * 198, from = .4 + i * 2.7, total = signOf(way); g.fade(go(s, from, from + .4), () => { peeling(g, shape, way, x, 60, z, (s - from - .4) / .65, v => v.sign < 0 ? '−' : '+'); g.fade(go(s, from + 2.3, from + 2.6), () => { g.text(x + 84, 178, way.map(v => v.sign < 0 ? '(−1)' : '(+1)').join(' × '), 18, C.soft, 'center', 500); g.text(x + 84, 218, signed(total), 34, total < 0 ? C.brown : C.deep, 'center', 700); }); }); });
    const total = sum(ways.map(signOf)); g.fade(go(s, 8.7, 9.2), () => { g.text(268, 318, ways.map((v, i) => { const n = signOf(v); return i ? (n < 0 ? '− ' : '+ ') + 1 : minus(n); }).join(' ') + '  =', 34, C.ink, 'right'); g.box(290, 286, 90, 62, ...tint(total), 7, 2); g.text(335, 317, minus(total), 34); });
  }],
  [8, 0, 'The same rule fills the whole table for 7 squares: 15 shapes, each with 15 numbers. The outlined −1 is the one you just saw.', (g, s) => bigTable(g, go(s, 0, 2.6) * 15, 0, go(s, 4, 4.6))],
  [8, 0, 'Gold marks the minus signs. No row has more of them than the single column.', (g, s) => {
    bigTable(g, 15, go(s, .3, 1.5), 1 - go(s, 0, .3));
    TABLE.forEach((row, i) => { const y = 14 + i * 25, best = MINUS[i] === 7, w = go(s, 2.6 + i * .08, 3.2 + i * .08);
      g.fade(w, () => { g.box(400, y + 2, MINUS[i] * 17 * w, 16, best ? C.gold : C.faint, best ? C.brown : C.line, 2, 1); g.text(400 + MINUS[i] * 17 * w + 14, y + 10, MINUS[i], 17, best ? C.ink : C.soft, 'center', best ? 700 : 500); });
      if (i === 14) g.fade(go(s, 4.6, 5), () => g.box(80, y - 3, 308, 26, null, C.red, 4, 3)); });
  }],
  [7.5, 0, 'Peeling the single column gives only +1 and −1, and never more than half are −1. With a huge number of squares, can any row beat it?', (g, s) => {
    span(9).forEach(i => g.box(268, 20 + i * 24, 23, 23, C.gold, C.brown, 3)); g.text(279, 250, '⋮', 30, C.brown);
    meter(g, 300, .5 * go(s, .3, 1.8), [[.5, 'half', 'center']]);
    g.fade(go(s, 3.4, 3.9), () => g.text(425, 150, '?', 90, C.rust));
  }],
  [7, 1, 'Simon Watts chose long, low shapes: blocks of equal rows, with one extra square underneath.', (g, s) => {
    let y = 40, r = 0;
    TOWER.forEach(([rows, w], b) => { for (let i = 0; i < rows; i++, r++) { const k = go(s, .3 + r * .22, .8 + r * .22), z = 12; g.fade(k, () => { for (let x = 0; x < w * 1.9 * k; x += z) g.box(40 + x, y, z - 1, 17, b % 2 ? C.mint : C.gold, b % 2 ? C.teal : C.brown, 2, .9); }); y += 19; } y += 9; });
    g.fade(go(s, 3.4, 3.8), () => g.box(40, y, 11, 17, C.deep, C.deep, 2));
    g.fade(go(s, 4.2, 4.7), () => g.text(290, 372, 'block after block, for ever larger shapes', 20, C.soft, 'center', 500));
  }],
  [9.5, 1, 'Each column is one list of strips. If the list has only a few 1s, the number is almost always negative.', (g, s) => {
    const X = j => 34 + j * 5.8, grow = go(s, .2, 1.8), line = STOP * go(s, 3.2, 6.6), top = Math.max(...ONES);
    ONES.forEach((v, j) => { const h = 210 * v / top * grow, on = j && s > 3.2 && j <= line; g.box(X(j), 250 - h, 4.8, h, j ? on ? C.gold : C.mint : C.faint, j ? on ? C.brown : C.teal : C.line, 0, .8); });
    g.line([[30, 251], [562, 251]], C.line, 2);
    for (const j of [0, 20, 40, 60, 80]) g.text(X(j) + 3, 268, j, 17, C.soft, 'center', 500);
    g.text(562, 292, 'how many 1s in the list, for 1,000 squares', 18, C.soft, 'right', 500);
    if (s > 3.2) { const x = X(Math.floor(line) + 1); g.line([[x, 30], [x, 250]], C.red, 3); g.fade(go(s, 6.6, 7), () => g.text(x + 10, 44, 'the limit', 20, C.red, 'left')); }
    const share = s > 3.2 ? sum(ONES.slice(1, Math.floor(line) + 1)) : 0; meter(g, 326, share, [[.5, 'half', 'center']]);
    if (s > 6.8) g.text(32 + 540 * share, 337, (100 * share).toFixed(1) + '%', 18, C.ink, 'left');
  }],
  [6.5, 1, 'As the shapes grow, the share of minus signs climbs towards 55.99%. So yes, the single column is beaten.', (g, s) => {
    const v = THETA * go(s, .3, 3);
    g.text(290, 130, (Math.floor(v * 1e4) / 100).toFixed(2) + '%', 84, v > .5 ? C.brown : C.ink, 'center', 700);
    g.text(290, 200, 'of the numbers in the row are negative', 21, C.soft, 'center', 500);
    meter(g, 280, v, [[.5, 'single column', 'right'], [THETA, 'Watts’s rows', 'left']]);
  }]
]};

/* ---------- film 3: Other-01 ---------- */
const PLAN = insideOut(3, 3), TRY = [[0, 0], [0, 1], [2, 2]];
const after = (m, n, moves) => { const h = slope(m, n); for (const [i, j] of moves) h[i][j] += flipStep(h, i, j); return h; };
const SHEET = {x: 48, y: 22, w: 150, h: 118, slant: 34};
const NEXT_TO = [[0, 0], [0, 1], [1, 0], [1, 1]];
// tile: the flip under way, as [row, column, progress]. hue: how a finished crease is coloured.
function sheet(g, h, o = {}) {
  const {x, y, w, h: t, slant, m = h.length, n = h[0].length} = {...SHEET, ...o.at}, P = (i, j) => [x + j * w + i % 2 * slant, y + i * t], [a, b, k] = o.tile || [-1, -1, 0];
  const shown = o.tile && k > .5 ? h.map((r, i) => r.map((v, j) => i === a && j === b ? v + flipStep(h, i, j) : v)) : h, first = slope(m, n);
  for (let i = 0; i < m; i++) for (let j = 0; j < n; j++) g.area([P(i, j), P(i, j + 1), P(i + 1, j + 1), P(i + 1, j)], i === a && j === b ? C.gold : o.can && flipStep(shown, i, j) ? C.sand : (i + j) % 2 ? '#e9f1ed' : '#f4f8f5');
  const thick = (o.thick || 6), crease = (p, q, v, was, moving) => { const wide = moving ? thick * Math.abs(1 - 2 * k) : thick; if (wide > .4) g.line([p, q], o.goal && v !== was ? C.deep : '#a9691a', wide, v > 0 ? null : [thick / 2, thick * 2.1]); };
  g.fade(o.creases ?? 1, () => {
    for (let i = 0; i < m; i++) for (let j = 0; j < n - 1; j++) crease(P(i, j + 1), P(i + 1, j + 1), sideFold(shown, i, j), sideFold(first, i, j), i === a && (j === b || j + 1 === b));
    for (let i = 0; i < m - 1; i++) for (let j = 0; j < n; j++) crease(P(i + 1, j), P(i + 1, j + 1), rowFold(shown, i, j), rowFold(first, i, j), j === b && (i === a || i + 1 === a));
  });
  g.area([...span(m + 1).map(i => P(i, 0)), ...span(m + 1).reverse().map(i => P(i, n))], null, C.teal, 2);
  if (o.numbers) g.fade(o.numbers, () => shown.forEach((r, i) => r.forEach((v, j) => { const p = P(i, j), q = P(i + 1, j + 1); g.text((p[0] + q[0]) / 2, (p[1] + q[1]) / 2, minus(v), 34, C.ink, 'center', 700); })));
}
function flips(g, s, moves, each, o) { const k = Math.min(moves.length, Math.max(0, Math.floor(s / each))), on = k < moves.length && s >= 0; sheet(g, after(3, 3, moves.slice(0, k)), {...o, tile: on ? [...moves[k], go(s - k * each, .1 * each, .85 * each)] : null}); return k; }
const foldFilm = {id: 'folds', name: 'Turning a fold inside out', href: '/problems/other-01.html', source: 'Other-01', scenes: [
  [5.5, 0, 'A Miura fold packs a sheet flat, like a map. Solid creases are mountain folds and dashed creases are valley folds.', (g, s) => sheet(g, slope(3, 3), {creases: go(s, .5, 2)})],
  [7.5, 0, 'Flipping a tile swaps the folds around it, from mountain to valley and back. Only the shaded tiles can flip.', (g, s) => flips(g, s - 1.2, TRY, 1.8, {can: true})],
  [5.5, 0, 'What is the most flips you could ever need to get from one fold to another?', (g, s) => {
    const at = {y: 110, w: 62, h: 58, slant: 16}; sheet(g, slope(3, 3), {at: {...at, x: 14}, thick: 4});
    g.fade(go(s, .8, 1.4), () => sheet(g, after(3, 3, PLAN), {at: {...at, x: 364}, thick: 4}));
    g.fade(go(s, 1.6, 2.2), () => { g.line([[232, 200], [346, 200]], C.rust, 4); g.line([[334, 190], [346, 200], [334, 210]], C.rust, 4); g.text(289, 160, '? flips', 26, C.rust); });
  }],
  [7, 1, 'First, a trick by Chakshu Gupta: write numbers on the tiles so that neighbours differ by 1. A flip changes one number by 2.', (g, s) => flips(g, s - 3.4, [[0, 0]], 2, {can: true, numbers: go(s, .4, 1.4)})],
  [10, 1, 'The longest journey turns the whole sheet inside out. On a 3 × 3 sheet that takes 8 flips.', (g, s) => { const k = flips(g, s - .6, PLAN, 1, {goal: true}); g.disc(536, 48, 34, C.paper, C.rust, 3); g.text(536, 48, k, 34); }],
  [8.5, 1, 'Why is nothing longer? Simon Watts treated the numbers as a rising flood. From 6 wet tiles, the staircase spreads the slowest.', (g, s) => {
    [[STAIRS, 40, 'staircase'], [BLOCK, 320, 'block']].forEach(([cells, x, name], q) => { const z = 42, next = reached(cells);
      for (let i = 0; i < 5; i++) for (let j = 0; j < 5; j++) g.box(x + j * z + 1, 50 + i * z + 1, z - 2, z - 2, C.paper, C.line, 3);
      cells.forEach(([i, j], k) => g.fade(go(s, .3 + .25 * k, .7 + .25 * k), () => g.box(x + j * z + 1, 50 + i * z + 1, z - 2, z - 2, C.blue, '#254a7d', 3)));
      const start = q ? 4.6 : 2.6; next.forEach(([i, j], k) => g.fade(go(s, start + .25 * k, start + .4 + .25 * k), () => g.box(x + j * z + 1, 50 + i * z + 1, z - 2, z - 2, '#a9c6ea', C.blue, 3)));
      g.text(x + 105, 24, name, 22); g.fade(go(s, start + 1, start + 1.5), () => g.text(x + 105, 292, next.length + ' new tiles', 24, C.blue)); });
    g.fade(go(s, 6.4, 6.9), () => g.text(290, 350, 'A slow flood means a long journey.', 21, C.soft, 'center', 500));
  }],
  [7.5, 1, 'His proof gives the exact answer for every sheet, from the short side r and the long side s.', (g, s) => {
    g.fade(go(s, 0, .6), () => { g.text(82, 60, 'r', 32); g.line([[62, 80], [102, 80]], C.ink, 2.5); g.text(82, 102, '12', 28); g.text(116, 80, '( 3 s² + r² − 4 + 3 e )', 34, C.ink, 'left'); g.text(290, 150, 'e is 1 when r + s is odd, and 0 when it is even', 19, C.soft, 'center', 500); });
    [[3, 3], [3, 4], [10, 10]].forEach(([m, n], k) => g.fade(go(s, 1.6 + k, 2.1 + k), () => { const x = 105 + k * 185; g.box(x - 78, 196, 156, 150, C.paper, C.line, 10); g.text(x, 230, m + ' × ' + n, 24); g.text(x, 283, farthest(m, n), 48, C.deep, 'center', 700); g.text(x, 324, 'flips', 19, C.soft, 'center', 500); }));
  }]
]};

/* ---------- film 4: Other-13 ---------- */
const PETALS = [['2', '3'], ['4', '5'], ['6', '7']], HUES = [C.rust, C.blue, C.plum];
function mark(g, x, y, r, c) { if (c === 0) g.disc(x, y, r, HUES[0]); else if (c === 1) g.box(x - r * .88, y - r * .88, r * 1.76, r * 1.76, HUES[1], null, 1); else g.area([[x, y - r * 1.15], [x + r * 1.1, y + r * .8], [x - r * 1.1, y + r * .8]], HUES[2]); }
const curve = (g, k, wide = 4) => { const n = 9, pts = []; for (let i = 0; i <= n * k + 1e-9; i += .25) { const a = Math.floor(i), f = i - a, L = q => Math.log2(oldLimit(q)); pts.push([60 + i * 52, 350 - 9.5 * mix(L(a), L(Math.min(n, a + 1)), f)]); } if (pts.length > 1) g.line(pts, C.red, wide); };
const steady = (g, k, dash) => g.line([[60, 350], [60 + 468 * k, 350 - 9.5 * 14.4 * k]], C.deep, 5, dash);
const axes = g => { g.line([[60, 20], [60, 350], [548, 350]], C.line, 2.5); g.text(548, 374, 'size of each set', 19, C.soft, 'right', 500); g.text(70, 28, 'how many sets (each step up doubles)', 19, C.soft, 'left', 500); };
const flowerFilm = {id: 'sunflowers', name: 'Sets without a sunflower', href: '/problems/other-13.html', source: 'Other-13', scenes: [
  [7, 0, 'Three sets make a sunflower when every pair shares exactly the same things. Here each pair shares only the 1.', (g, s) => {
    const cx = 190, cy = 205; PETALS.forEach((q, k) => { const a = -Math.PI / 2 + k * 2 * Math.PI / 3, b = go(s, .8 + k * .7, 1.6 + k * .7), c = g.c;
      if (b > 0) { c.save(); c.translate(cx, cy); c.rotate(a); c.beginPath(); c.ellipse(82 * b, 0, 92 * b, 56 * b, 0, 0, 7); c.fillStyle = 'rgba(234,180,95,.42)'; c.fill(); c.strokeStyle = C.brown; c.lineWidth = 2.5; c.stroke(); c.restore(); }
      g.fade(go(s, 1.3 + k * .7, 1.7 + k * .7), () => { q.forEach((v, i) => { const d = a + (i ? .24 : -.24); g.text(cx + 122 * Math.cos(d), cy + 122 * Math.sin(d), v, 28); }); g.text(480, 120 + k * 60, '{ 1, ' + q.join(', ') + ' }', 28, C.ink); }); });
    g.disc(cx, cy, 30, C.brown); g.text(cx, cy, '1', 30, '#fff');
  }],
  [7.5, 0, 'How many sets can avoid one? In 1960 Paul Erdős and Richard Rado found a limit, but it grows faster and faster as the sets get bigger.', (g, s) => {
    span(5).forEach(i => { const k = i + 1, on = go(s, .4 + i * .8, 1.1 + i * .8), full = oldLimit(k), h = Math.min(310, full * .36) * on, x = 48 + i * 102; g.box(x, 350 - h, 74, h, full * .36 > 310 ? C.red : C.gold, full * .36 > 310 ? C.red : C.brown, 3);
      g.fade(on, () => { g.text(x + 37, full * .36 > 310 ? 62 : 350 - h - 18, oldLimit(k).toLocaleString('en-AU'), 23, full * .36 > 310 ? '#fff' : C.ink); if (full * .36 > 310) g.area([[x + 37, 12], [x + 54, 34], [x + 20, 34]], C.red); }); g.text(x + 37, 372, k, 21, C.soft); });
    g.line([[40, 351], [545, 351]], C.line, 2.5); g.text(40, 26, 'limit for sets of 1, 2, 3, 4 and 5 things', 20, C.soft, 'left', 500);
  }],
  [5.5, 0, 'They asked if a steady limit is enough: multiply by the same number each time the sets get one bigger.', (g, s) => {
    axes(g); curve(g, go(s, .2, 1.8)); g.fade(go(s, 1.6, 2), () => g.text(420, 105, '1960 limit', 21, C.red, 'right'));
    const k = go(s, 2.2, 3.4); if (k > 0) steady(g, k, [10, 12]); g.fade(go(s, 3.4, 3.9), () => g.text(470, 278, 'steady limit?', 21, C.deep));
  }],
  [8.5, 1, 'OpenAI’s 2026 proof says yes. Colour things at random and keep the sets with one of each colour. For sets of 3, some colouring keeps at least 2 in 9.', (g, s) => {
    const done = s > 2.6; COLOURING.forEach((c, k) => { const x = 106 + k % 3 * 184, y = 74 + Math.floor(k / 3) * 126, keep = new Set(c).size === 3, k2 = go(s, 3.2, 4);
      g.fade(keep ? 1 : 1 - .78 * k2, () => { g.box(x - 78, y - 46, 156, 92, keep && k2 > 0 ? C.sand : C.paper, keep && k2 > 0 ? C.brown : C.line, 12, keep ? 1.6 + 2 * k2 : 1.6);
        c.forEach((v, i) => { const X = x + (i - 1) * 48; if (s < .7) g.disc(X, y, 14, C.faint); else mark(g, X, y, 15, done ? v : mod(v + i + k + Math.floor(s * 6), 3)); }); }); });
  }],
  [9, 1, 'Next, line up each set by colour, like a word. In a sunflower, every column is all the same or all different. Two the same spoils it.', (g, s) => {
    const second = s > 5, rows = second ? ['ADG', 'AEH', 'AEI'] : ['ADG', 'AEH', 'AFI'], tell = second ? go(s, 6, 6.5) : go(s, 1.8, 2.3) * (1 - go(s, 4.6, 5));
    for (let j = 0; j < 3; j++) { const x = 170 + j * 120, kinds = new Set(rows.map(r => r[j])).size, bad = kinds === 2; mark(g, x, 34, 14, j);
      g.fade(tell, () => g.box(x - 46, 62, 92, 246, bad ? '#fde8dc' : C.mint, bad ? C.red : C.teal, 12, 3));
      rows.forEach((r, i) => g.fade(go(s, .3 + .3 * i, .7 + .3 * i), () => g.text(x, 105 + i * 80, r[j], 48, second && i === 2 && j === 1 ? C.red : C.ink, 'center', 700)));
      g.fade(tell, () => g.text(x, 330, bad ? 'two the same' : kinds === 1 ? 'all the same' : 'all different', 17, bad ? C.red : C.teal)); }
    g.fade(tell, () => g.text(290, 372, second ? 'No sunflower' : 'A sunflower', 26, second ? C.red : C.deep));
  }],
  [8, 1, 'Then new algebra limits the words with no sunflower, however long the alphabet is. So a steady limit works, for every size of set.', (g, s) => {
    axes(g); curve(g, 1); g.text(420, 105, '1960 limit', 21, C.red, 'right');
    const k = go(s, .8, 3.2); if (k > 0) steady(g, k); g.fade(go(s, 3.2, 3.7), () => g.text(470, 278, 'steady limit ✓', 21, C.deep));
    g.fade(go(s, 4.4, 5), () => g.text(330, 330, 'the steady line is not to scale', 17, C.soft, 'center', 500));
  }]
]};

/* ---------- film 5: OPAC-018 ---------- */
// Arrows from the middle, with y up. SMALL_SET and BIG_SET list the arrows in the order in which the mirrors make them.
const H3 = Math.sqrt(3) / 2, dot = (a, b) => a[0] * b[0] + a[1] * b[1], size = v => Math.hypot(...v);
const flip = (v, m, k = 1) => { const c = 2 * k * dot(v, m) / dot(m, m); return [v[0] - c * m[0], v[1] - c * m[1]]; };
function mirrored(start) {
  const all = start.map(v => ({v}));
  for (let i = 0; i < all.length; i++) for (let j = 0; j <= i; j++) for (const [a, b] of [[i, j], [j, i]]) {
    const v = flip(all[a].v, all[b].v);
    if (!all.some(x => size([x.v[0] - v[0], x.v[1] - v[1]]) < 1e-9)) all.push({v, from: all[a].v, mirror: all[b].v});
  }
  return all;
}
const SMALL_SET = mirrored([[1, 0], [-.5, H3]]), BIG_SET = mirrored([[1, 0], [-1.5, H3]]);
const stretchOf = (a, b) => Math.abs(dot(a, b)) / dot(a, a);                 // the shadow of b on the line of a, in lengths of a
const stepsOf = (a, b) => Math.abs(2 * dot(a, b) / dot(b, b));               // flipping a across the mirror of b moves it by this many b
const doubled = (a, b) => 2 * dot(a, b) ** 2 / dot(a, a) / dot(b, b);        // twice the square of shadow over length
const BETA = [1.5, H3], CASES = [[[1, 0], BETA], [[1, 1], [1, 0]], [[2 * H3, 0], [H3, .5]]];
const E8 = 59 / 30;
const ALPHA = C.blue, tidy = v => String(Math.round(v * 100) / 100);
const place = (o, u, v) => [o[0] + v[0] * u, o[1] - v[1] * u];
function arrow(g, a, b, colour, w = 5) {
  const d = Math.hypot(b[0] - a[0], b[1] - a[1]); if (d < 1) return;
  const x = (b[0] - a[0]) / d, y = (b[1] - a[1]) / d, h = Math.min(w * 3, d), c = [b[0] - x * h, b[1] - y * h];
  g.line([a, [b[0] - x * h * .8, b[1] - y * h * .8]], colour, w); g.area([b, [c[0] - y * h * .45, c[1] + x * h * .45], [c[0] + y * h * .45, c[1] - x * h * .45]], colour);
}
const hue = v => size(v) > 1.2 ? C.rust : C.teal;
function mirrorLine(g, o, u, m, reach) { const n = size(m), d = [-m[1] / n * reach, m[0] / n * reach]; g.line([place(o, u, d), place(o, u, [-d[0], -d[1]])], C.plum, 3, [3, 10]); }
// The arrows of a set, made one at a time: s seconds after the start, each flip taking the given time.
function grow(g, set, o, u, s, each, w) {
  set.forEach(({v, from, mirror}, i) => { if (!from) { const k = go(s, i * .5, i * .5 + .5); arrow(g, o, place(o, u, [v[0] * k, v[1] * k]), hue(v), w); return; }
    const k = go(s, 1.4 + (i - 2) * each, 1.4 + (i - 1.25) * each); if (s < 1.4 + (i - 2) * each) return;
    if (k < 1) mirrorLine(g, o, u, mirror, 1.9); arrow(g, o, place(o, u, flip(from, mirror, k)), hue(v), w); });
}
const tips = set => { const far = Math.max(...set.map(x => size(x.v))); return set.map(x => x.v).filter(v => size(v) > far - 1e-9).sort((a, b) => Math.atan2(a[1], a[0]) - Math.atan2(b[1], b[0])); };
const bar = (g, x, y, w, h, fill, edge) => g.box(x, y, w, h, fill, edge, 3, 1.6);
// The line of stretches from 1 to 2, with a wall at 2.
const along = v => 60 + 440 * (v - 1);
function stretches(g, y, marks) {
  g.line([[along(1), y], [along(2), y]], C.line, 3); g.line([[along(2), y - 48], [along(2), y + 20]], C.red, 6); g.text(along(2), y + 42, '2', 24, C.red); g.text(along(1), y + 42, '1', 24, C.soft); g.text(along(1.5), y + 42, '1.5', 24, C.soft);
  for (const [v, words, k] of marks) g.fade(k, () => { g.disc(along(v), y, 10, C.gold, C.brown); g.text(along(v) - (v > 1.9 ? 10 : 0), y - 28, words, 20, C.ink, v > 1.9 ? 'right' : 'center'); });
}
// α, its mirror flip across β, and the whole steps of β between the two.
function steps(g, [a, b], x, y, u, s) {
  const f = flip(a, b), n = Math.round(stepsOf(a, b)), xs = [0, a[0], b[0], f[0]], ys = [0, a[1], b[1], f[1]];
  const o = [x - u * (Math.min(...xs) + Math.max(...xs)) / 2, y + u * (Math.min(...ys) + Math.max(...ys)) / 2];
  mirrorLine(g, o, u, b, 1.25); arrow(g, o, place(o, u, b), C.rust, 5); arrow(g, o, place(o, u, a), ALPHA, 5);
  const k = go(s, .8, 1.8); if (k > 0) g.fade(.55, () => arrow(g, o, place(o, u, flip(a, b, k)), ALPHA, 5));
  for (let i = 0; i < n; i++) { const p = [f[0] + i * b[0], f[1] + i * b[1]], q = go(s, 2.1 + i * .4, 2.5 + i * .4); if (q > 0) arrow(g, place(o, u, p), place(o, u, [p[0] + b[0] * q, p[1] + b[1] * q]), C.gold, 4); }
}
const TYPES = ['A', 'B', 'C', 'D', 'E6', 'E7', 'E8', 'F4', 'G2'];
const shadowFilm = {id: 'shadows', name: 'Shadows that never double', href: '/problems/opac-018.html', source: 'OPAC-018', scenes: [
  [9, 0, 'Start with two arrows. Flip each one in the mirror that stands across the other. Keep going until nothing new appears.', (g, s) => {
    const o = [290, 200], u = 160; g.fade(go(s, 6.4, 7.2), () => g.area(tips(SMALL_SET).map(v => place(o, u, v)), C.mint, C.teal, 2)); grow(g, SMALL_SET, o, u, s - .3, 1.15, 7);
    g.fade(go(s, 1.6, 2) * (1 - go(s, 6, 6.3)), () => g.text(18, 24, 'mirror', 20, C.plum, 'left')); g.fade(go(s, 7.2, 7.7), () => g.text(18, 24, '6 arrows', 22, C.ink, 'left'));
  }],
  [9.5, 0, 'A short and a long arrow make a bigger set of 12 arrows, called G₂. Sets like these are called root systems.', (g, s) => {
    const o = [290, 200], u = 104; g.fade(go(s, 7, 7.7), () => g.area(tips(BIG_SET).map(v => place(o, u, v)), C.mint, C.teal, 2)); grow(g, BIG_SET, o, u, s - .3, .5, 6);
    g.fade(go(s, 7.6, 8.1), () => g.text(18, 24, '12 arrows', 22, C.ink, 'left'));
  }],
  [9, 0, 'Pick one short arrow, in blue. Shine a light straight down onto its line. The shadow of the shape sticks out past the blue arrow.', (g, s) => {
    const o = [290, 160], u = 84, y = 340, far = go(s, 2.6, 4.2); g.area(tips(BIG_SET).map(v => place(o, u, v)), C.mint, C.teal, 2);
    BIG_SET.forEach(({v}) => arrow(g, o, place(o, u, v), v[1] ** 2 < 1e-9 && size(v) < 1.2 ? ALPHA : hue(v), 5));
    for (const x of [-1.5, 0, 1.5]) if (x) g.line([place(o, u, [x, 0]), [o[0] + x * u, mix(160, y, far)]], C.rust, 2.5, [3, 9]);
    g.line([[140, y + 7], [424, y + 7]], C.line, 2);
    const k = go(s, 4, 5.2); if (k > 0) bar(g, 290 - 1.5 * u * k, y, 3 * u * k, 15, C.gold, C.brown); g.fade(go(s, 5, 5.5), () => g.text(290 + 1.5 * u + 12, y + 8, 'shadow', 20, C.brown, 'left'));
    const b = go(s, 5.8, 6.8); if (b > 0) { bar(g, 290 - u * b, y - 24, 2 * u * b, 15, ALPHA, ALPHA); g.fade(go(s, 6.7, 7.1), () => g.text(290 + 1.5 * u + 12, y - 16, 'blue arrows', 20, ALPHA, 'left')); }
  }],
  [9.5, 0, 'How far? The long arrow is two short arrows, one after the other. One has shadow 1. The other is a side of an equal triangle, so its shadow is ½.', (g, s) => {
    const o = [70, 250], u = 215, P = v => place(o, u, v), one = go(s, .4, 1.2), two = go(s, 1.6, 2.4);
    g.fade(go(s, 2.8, 3.4), () => { g.area([P([1, 0]), P([2, 0]), P(BETA)], C.sand); g.line([P([1, 0]), P([2, 0]), P(BETA)], C.line, 2.5, [3, 9]); });
    g.line([[50, 250], [530, 250]], C.line, 2); g.fade(go(s, 3.4, 3.9), () => g.line([P(BETA), P([1.5, 0])], C.rust, 2.5, [3, 9]));
    arrow(g, P([0, 0]), P([one, 0]), ALPHA, 7); if (two > 0) arrow(g, P([1, 0]), P([1 + .5 * two, H3 * two]), C.teal, 7); arrow(g, P([0, 0]), P(BETA), C.rust, 7);
    const a = go(s, 4.2, 4.9), b = go(s, 5.2, 5.9); if (a > 0) bar(g, 70, 275, u * a, 18, C.gold, C.brown); if (b > 0) bar(g, 70 + u, 275, u / 2 * b, 18, C.gold, C.brown);
    g.fade(go(s, 4.8, 5.2), () => g.text(70 + u / 2, 318, '1', 28)); g.fade(go(s, 5.8, 6.2), () => g.text(70 + u * 1.25, 318, '½', 28)); g.fade(go(s, 6.8, 7.3), () => g.text(290, 366, '1 + ½ = 1.5', 32, C.brown));
  }],
  [10, 0, 'So the blue arrow must stretch 1.5 times to cover the shadow. A set of 240 arrows in 8 dimensions, called E₈, needs about 1.97.', (g, s) => {
    const u = 130, k = 1 + .5 * go(s, .8, 2.6); g.text(290, 34, 'stretch ' + k.toFixed(2), 26, ALPHA); bar(g, 290 - 1.5 * u, 104, 3 * u, 18, C.gold, C.brown); bar(g, 290 - u * k, 70, 2 * u * k, 18, ALPHA, ALPHA);
    g.fade(go(s, 3, 3.4), () => stretches(g, 270, [[1, '6 arrows', go(s, 3.4, 3.8)], [stretchOf([1, 0], BETA), 'G₂', go(s, 4.2, 4.6)], [E8, 'E₈', go(s, 5.8, 6.2)]]));
    g.fade(go(s, 6.8, 7.3), () => g.text(290, 366, 'E₈’s shadow falls on a bigger slice, not only a line', 18, C.soft, 'center', 500));
  }],
  [9, 0, 'Does it ever reach 2? In 2018 Sam Hopkins and Alexander Postnikov proved it never does, by checking type after type. Is there one reason for all?', (g, s) => {
    TYPES.forEach((n, i) => g.fade(go(s, .3 + i * .1, .7 + i * .1), () => { const x = 18 + i * 61, on = s > 1.8 + i * .4; g.box(x, 60, 54, 54, on ? C.mint : C.paper, on ? C.teal : C.line, 8, 2); g.text(x + 27, 88, n, 23); if (on) g.text(x + 27, 138, '✓', 24, C.deep); }));
    g.fade(go(s, 6, 6.5), () => { g.text(290, 235, 'stretch < 2', 50, C.brown, 'center', 700); g.text(290, 315, 'why?', 44, C.red, 'center', 700); });
  }],
  [9.5, 1, 'In 2026 Alex Chengyu Li found one. Compare an arrow’s shadow with its length. An arrow that leaves the line always has a shorter shadow.', (g, s) => {
    const o = [50, 250], u = 190, P = v => place(o, u, v), a = go(s, .3, 1.1), y = 275;
    g.line([[30, 250], [380, 250]], C.line, 2); arrow(g, P([0, 0]), P([BETA[0] * a, BETA[1] * a]), C.rust, 7); g.fade(go(s, 1.2, 1.7), () => g.line([P(BETA), P([1.5, 0])], C.rust, 2.5, [3, 9]));
    const b = go(s, 1.8, 2.6); if (b > 0) bar(g, 50, y, 1.5 * u * b, 18, C.gold, C.brown); g.fade(go(s, 2.5, 2.9), () => g.text(50 + .75 * u, y + 44, 'shadow 1.5', 22, C.brown)); g.fade(go(s, 1.2, 1.7), () => g.text(120, 130, 'length √3 ≈ 1.73', 22, C.rust));
    g.fade(go(s, 4, 4.5), () => { g.text(465, 130, 'shadow ÷ length', 20, C.soft, 'center', 500); g.text(465, 172, '1.5 ÷ 1.73', 27); }); g.fade(go(s, 5.2, 5.7), () => { g.text(465, 222, '= ' + (1.5 / size(BETA)).toFixed(2), 34, C.deep, 'center', 700); g.text(465, 264, 'less than 1', 20, C.soft, 'center', 500); });
  }],
  [10.5, 1, 'Square that fraction and double it. A fraction below 1 has a square below 1, so the doubled square is always below 2.', (g, s) => {
    const turn = s < 2 ? 75 : s < 6 ? 75 - 67 * go(s, 2, 5.4) : 8 + 22 * go(s, 6, 7.6), t = turn * Math.PI / 180, r = Math.cos(t), v = 2 * r * r, o = [40, 225], u = 210, tip = place(o, u, [r, Math.sin(t)]);
    g.line([[20, 225], [265, 225]], C.line, 2); g.line([tip, [tip[0], 225]], C.rust, 2.5, [3, 9]); arrow(g, o, tip, C.rust, 7); bar(g, 40, 244, u * r, 18, C.gold, C.brown);
    g.text(425, 80, 'shadow ÷ length', 20, C.soft, 'center', 500); g.text(425, 115, r.toFixed(2), 32); g.text(425, 165, 'squared, then doubled', 20, C.soft, 'center', 500); g.text(425, 202, v.toFixed(2), 40, C.brown, 'center', 700);
    bar(g, 40, 312, 480, 24, C.paper, C.line); bar(g, 40, 312, 240 * v, 24, C.gold, C.brown); g.line([[520, 298], [520, 350]], C.red, 6); g.text(520, 374, '2', 24, C.red); g.text(280, 374, '1', 22, C.soft); g.text(40, 374, '0', 22, C.soft);
  }],
  [9.5, 1, 'Why does that cover the stretch? Flip blue in another arrow’s mirror. In a root system, it always moves by whole copies of that arrow, such as 1, 2 or 3.', (g, s) => {
    CASES.forEach((c, i) => g.fade(go(s, .3 + i * 2, .7 + i * 2), () => { const x = [92, 290, 484][i], n = Math.round(stepsOf(...c)); steps(g, c, x, 150, 70, s - .3 - i * 2); g.fade(go(s, 3.4 + i * 2, 3.8 + i * 2), () => g.text(x, 300, n + (n > 1 ? ' steps' : ' step'), 24, C.brown)); }));
  }],
  [10.5, 1, 'The stretch times those steps is exactly the doubled square. So the stretch can’t be bigger, and it stays below 2.', (g, s) => {
    CASES.forEach((c, i) => { const [a, b] = c, x = [92, 290, 484][i], n = Math.round(stepsOf(a, b)), t = stretchOf(a, b), f = i * 1.6;
      const u = 74, o = [x - u * Math.max(a[0], b[0]) / 2, 116 + (i === 1 ? 15 : 0)], foot = [a[0] * t, a[1] * t];
      arrow(g, o, place(o, u, a), ALPHA, 5); arrow(g, o, place(o, u, b), C.rust, 5); g.fade(go(s, .4 + f, .8 + f), () => { g.line([place(o, u, b), place(o, u, foot)], C.rust, 2, [3, 7]); g.line([o, place(o, u, foot)], C.gold, 9); arrow(g, o, place(o, u, a), ALPHA, 3); });
      g.fade(go(s, .8 + f, 1.2 + f), () => { g.text(x, 172, 'stretch ' + tidy(t), 22, C.brown); }); g.fade(go(s, 1.2 + f, 1.6 + f), () => g.text(x, 206, '× ' + n + (n > 1 ? ' steps' : ' step'), 22, C.soft)); g.fade(go(s, 1.7 + f, 2.1 + f), () => { g.box(x - 62, 230, 124, 50, C.sand, C.brown, 8, 2); g.text(x, 256, '= ' + tidy(doubled(a, b)), 28); }); });
    g.fade(go(s, 6.2, 6.7), () => g.text(290, 318, 'doubled square', 20, C.soft, 'center', 500)); g.fade(go(s, 7, 7.5), () => g.text(290, 360, 'stretch ≤ doubled square < 2', 28, C.deep, 'center', 700));
  }],
  [9.5, 1, 'For bigger slices, Li uses whole numbers in a similar way, for every root system at once. Lean has checked the proof, and it awaits peer review.', (g, s) => {
    TYPES.forEach((n, i) => { const k = go(s, .8, 2.4), x = mix(18 + i * 61, 263, k), y = mix(60, 120, k); g.fade(1 - go(s, 2, 2.6), () => { g.box(x, y, 54, 54, C.mint, C.teal, 8, 2); g.text(x + 27, y + 28, n, 23); }); });
    g.fade(go(s, 2.3, 3), () => { g.text(290, 150, 'stretch < 2', 66, C.brown, 'center', 700); g.text(290, 220, 'for every root system, by one argument', 23, C.soft, 'center', 500); }); g.fade(go(s, 3.6, 4.1), () => stretches(g, 320, [[E8, '', 1]]));
  }]
]};

/* ---------- the player ---------- */
function node(tag, attrs = {}, parent, text) { const el = document.createElement(tag); for (const k in attrs) el.setAttribute(k, attrs[k]); if (text !== undefined) el.textContent = text; parent?.append(el); return el; }
const PART = ['Problem', 'Solution'];
function film(panel, f, ended) {
  const long = sum(f.scenes.map(x => x[0])), starts = f.scenes.map((_, i) => sum(f.scenes.slice(0, i).map(x => x[0]))), solution = starts[f.scenes.findIndex(x => x[1])];
  const canvas = node('canvas', {role: 'img', 'aria-label': PART.map((p, k) => p + ': ' + f.scenes.filter(x => x[1] === k).map(x => x[2]).join(' ')).join(' ')}, node('div', {class: 'graph'}, panel)), pen = new Pen(canvas);
  const words = node('p', {class: 'play-words', 'aria-hidden': 'true'}, panel), row = node('div', {class: 'play-row'}, panel);
  const play = node('button', {type: 'button', class: 'play-go'}, row);
  const parts = node('div', {class: 'play-pick', role: 'group', 'aria-label': 'Part of the film'}, row), picks = PART.map((p, k) => { const b = node('button', {type: 'button'}, parts, p); b.onclick = () => { touch(); seek(k ? solution : 0); run(true); }; return b; });
  const bar = node('input', {type: 'range', min: 0, max: long, step: .1, value: 0, 'aria-label': 'Place in the film'}, row);
  node('a', {href: f.href}, row, f.source + ' →');
  let t = 0, on = false, last = 0, frame = 0, scene = -1, touched = false;
  const touch = () => { touched = true; panel.dispatchEvent(new Event('touched', {bubbles: true})); };
  function show() {
    const i = Math.max(0, starts.findLastIndex ? starts.findLastIndex(a => a <= t) : starts.filter(a => a <= t).length - 1), [, part, say, paint] = f.scenes[i];
    pen.start(); paint(pen, Math.min(t - starts[i], f.scenes[i][0]));
    if (i !== scene) { scene = i; words.replaceChildren(); node('b', {}, words, PART[part] + ' '); words.append(say); picks.forEach((b, k) => b.setAttribute('aria-pressed', String(k === part))); }
    bar.value = t; bar.setAttribute('aria-valuetext', PART[part] + ', ' + Math.round(t) + ' of ' + Math.round(long) + ' seconds');
  }
  function seek(v) { t = Math.min(long, Math.max(0, v)); show(); }
  function tick(now) { if (!on) return; t += Math.min(.1, Math.max(0, now - last) / 1000); last = now; if (t >= long) { t = long; show(); run(false); ended(); return; } show(); frame = requestAnimationFrame(tick); }
  function run(yes) { cancelAnimationFrame(frame); on = yes; if (yes) { if (t >= long) t = 0; last = performance.now(); frame = requestAnimationFrame(tick); } play.textContent = yes ? 'Pause' : 'Play'; }
  play.onclick = () => { touch(); run(!on); };
  bar.oninput = () => { touch(); run(false); seek(+bar.value); };
  document.fonts?.ready.then(() => { if (!on) show(); });
  run(false); show();
  return {seek, run, solution, long, get on() { return on; }, get touched() { return touched; }};
}
const FILMS = [clockFilm, signFilm, foldFilm, flowerFilm, shadowFilm], NAMES = FILMS.map(f => [f.id, f.name]);
window.playground = function () {
  const root = node('section', {class: 'play', 'aria-label': 'Problems and solutions in motion'});
  const head = node('div', {class: 'play-head'}, root);
  const back = node('button', {type: 'button', class: 'play-turn', 'aria-label': 'Previous animation'}, head, '←');
  const middle = node('div', {}, head), title = node('h2', {}, middle), marks = node('div', {class: 'play-dots'}, middle);
  const next = node('button', {type: 'button', class: 'play-turn', 'aria-label': 'Next animation'}, head, '→');
  const deck = node('div', {class: 'play-deck'}, root), still = window.matchMedia?.('(prefers-reduced-motion: reduce)').matches;
  const ask = new URLSearchParams(location.search), wanted = NAMES.findIndex(([id]) => id === ask.get('play')), now = new Date();
  // Films play in turn by themselves only until a visitor uses any control, and never with reduced motion.
  let index = wanted >= 0 ? wanted : Math.floor(Date.UTC(now.getFullYear(), now.getMonth(), now.getDate()) / 864e5) % FILMS.length, free = !still && !ask.get('t'), seen = false, wait = 0;
  const players = [], panels = NAMES.map(([, name], i) => {
    const panel = node('div', {class: 'play-panel', role: 'group', 'aria-label': name}, deck);
    players[i] = film(panel, FILMS[i], () => { if (free) wait = setTimeout(() => { if (free && seen) turn((index + 1) % FILMS.length, true); }, 2500); });
    node('button', {type: 'button', 'aria-label': name + ', ' + (i + 1) + ' of ' + NAMES.length, title: name}, marks).onclick = () => pick(i);
    return panel;
  });
  root.addEventListener('touched', () => { free = false; clearTimeout(wait); });
  function turn(i, start) {
    players[index]?.run(false); clearTimeout(wait); index = mod(i, NAMES.length); title.textContent = NAMES[index][1];
    panels.forEach((panel, k) => panel.classList.toggle('on', k === index));
    [...marks.children].forEach((b, k) => k === index ? b.setAttribute('aria-current', 'true') : b.removeAttribute('aria-current'));
    if (players[index]) { players[index].seek(0); if (start) players[index].run(true); }
  }
  function pick(i) { free = false; turn(i, !still); }
  back.onclick = () => pick(index - 1); next.onclick = () => pick(index + 1);
  turn(index, false); if (ask.get('t')) players[index]?.seek(+ask.get('t'));
  // Play only while the section is on the screen.
  if (free && 'IntersectionObserver' in window) new IntersectionObserver(es => { seen = es[es.length - 1].isIntersecting; if (free) players[index]?.run(seen); else if (!seen) players[index]?.run(false); }, {threshold: .35}).observe(deck);
  return root;
};
window.playground.logic = {partitions, character, peels, signOf, SMALL, COLUMNS, ENTRY, EXAMPLE, TABLE, hour, CIRCLES, onesShare, LIMIT, THETA, flipsLeft, flipStep, insideOut, farthest, reached, STAIRS, BLOCK, oldLimit, COLOURING, FILMS, Pen, slope, after, PLAN, TRY, SMALL_SET, BIG_SET, BETA, CASES, E8, flip, stretchOf, stepsOf, doubled, size};
})();
