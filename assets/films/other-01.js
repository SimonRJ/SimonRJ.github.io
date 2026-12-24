films.add('other-01', ({minus, sum, span, C, go}) => {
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
return {name: 'Turning a fold inside out', logic: {flipsLeft, flipStep, insideOut, farthest, reached, STAIRS, BLOCK, slope, after, PLAN, TRY}, scenes: [
  [5.5, 'p', 'A Miura fold packs a sheet flat, like a map. Solid creases are mountain folds and dashed creases are valley folds.', (g, s) => sheet(g, slope(3, 3), {creases: go(s, .5, 2)})],
  [7.5, 'p', 'Flipping a tile swaps the folds around it, from mountain to valley and back. Only the shaded tiles can flip.', (g, s) => flips(g, s - 1.2, TRY, 1.8, {can: true})],
  [5.5, 'p', 'What is the most flips you could ever need to get from one fold to another?', (g, s) => {
    const at = {y: 110, w: 62, h: 58, slant: 16}; sheet(g, slope(3, 3), {at: {...at, x: 14}, thick: 4});
    g.fade(go(s, .8, 1.4), () => sheet(g, after(3, 3, PLAN), {at: {...at, x: 364}, thick: 4}));
    g.fade(go(s, 1.6, 2.2), () => { g.line([[232, 200], [346, 200]], C.rust, 4); g.line([[334, 190], [346, 200], [334, 210]], C.rust, 4); g.text(289, 160, '? flips', 26, C.rust); });
  }],
  [7, 's', 'First, a trick by Chakshu Gupta: write numbers on the tiles so that neighbours differ by 1. A flip changes one number by 2.', (g, s) => flips(g, s - 3.4, [[0, 0]], 2, {can: true, numbers: go(s, .4, 1.4)})],
  [10, 's', 'The longest journey turns the whole sheet inside out. On a 3 × 3 sheet that takes 8 flips.', (g, s) => { const k = flips(g, s - .6, PLAN, 1, {goal: true}); g.disc(536, 48, 34, C.paper, C.rust, 3); g.text(536, 48, k, 34); }],
  [8.5, 's', 'Why is nothing longer? Simon Watts treated the numbers as a rising flood. From 6 wet tiles, the staircase spreads the slowest.', (g, s) => {
    [[STAIRS, 40, 'staircase'], [BLOCK, 320, 'block']].forEach(([cells, x, name], q) => { const z = 42, next = reached(cells);
      for (let i = 0; i < 5; i++) for (let j = 0; j < 5; j++) g.box(x + j * z + 1, 50 + i * z + 1, z - 2, z - 2, C.paper, C.line, 3);
      cells.forEach(([i, j], k) => g.fade(go(s, .3 + .25 * k, .7 + .25 * k), () => g.box(x + j * z + 1, 50 + i * z + 1, z - 2, z - 2, C.blue, '#254a7d', 3)));
      const start = q ? 4.6 : 2.6; next.forEach(([i, j], k) => g.fade(go(s, start + .25 * k, start + .4 + .25 * k), () => g.box(x + j * z + 1, 50 + i * z + 1, z - 2, z - 2, '#a9c6ea', C.blue, 3)));
      g.text(x + 105, 24, name, 22); g.fade(go(s, start + 1, start + 1.5), () => g.text(x + 105, 292, next.length + ' new tiles', 24, C.blue)); });
    g.fade(go(s, 6.4, 6.9), () => g.text(290, 350, 'A slow flood means a long journey.', 21, C.soft, 'center', 500));
  }],
  [7.5, 's', 'His proof gives the exact answer for every sheet, from the short side r and the long side s.', (g, s) => {
    g.fade(go(s, 0, .6), () => { g.text(82, 60, 'r', 32); g.line([[62, 80], [102, 80]], C.ink, 2.5); g.text(82, 102, '12', 28); g.text(116, 80, '( 3 s² + r² − 4 + 3 e )', 34, C.ink, 'left'); g.text(290, 150, 'e is 1 when r + s is odd, and 0 when it is even', 19, C.soft, 'center', 500); });
    [[3, 3], [3, 4], [10, 10]].forEach(([m, n], k) => g.fade(go(s, 1.6 + k, 2.1 + k), () => { const x = 105 + k * 185; g.box(x - 78, 196, 156, 150, C.paper, C.line, 10); g.text(x, 230, m + ' × ' + n, 24); g.text(x, 283, farthest(m, n), 48, C.deep, 'center', 700); g.text(x, 324, 'flips', 19, C.soft, 'center', 500); }));
  }]
]};
});
