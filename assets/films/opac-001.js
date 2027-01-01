films.short('opac-001', ({mod, minus, span, partitions, C, go, mix, spot, centred, HUES, shape: shapeAt}) => {
const hour = (shape, p = 5) => mod(shape[0] - shape.length, p);
// The rule of the OPAC-001 paper for the 30 partitions of 9, as its Lean function turn5 gives it. Six circles of five.
const CIRCLES = ['72 81 6111 32211 42111', '63 51111 222111 22221 54', '333 441 321111 621 3222', '4221 3111111 111111111 33111 3321', '4311 432 522 9 711', '2211111 5211 531 411111 21111111']
  .map(c => c.split(' ').map(s => [...s].map(Number)));
function dial(g, cx, cy, r, p, hand, lit = () => 0, size = 18) {
  g.disc(cx, cy, r, C.paper, C.line, 2);
  if (hand !== null) { g.line([[cx, cy], spot(cx, cy, r - size * 1.6, hand, p)], C.rust, size / 4); g.disc(cx, cy, size / 4, C.deep); }
  for (let h = 0; h < p; h++) { const [x, y] = spot(cx, cy, r, h, p), on = lit(h); g.disc(x, y, size, on ? C.deep : C.paper, on ? C.deep : C.line); g.text(x, y, h, size * 1.05, on ? '#fff' : C.ink); }
}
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
return {name: 'Ranks in circles of five', logic: {partitions, hour, CIRCLES}, scenes: [
    [8, 'p', ['The number $9$ has $30$ partitions.', [2, 'Each is a shape: $9$ squares in rows, longest row on top.', '']], (g, s) => {
    NINE.forEach((shape, k) => g.fade(go(s, .06 * k, .06 * k + .4), () => centred(g, shape, ...gridSpot(k), 6)));
  }],
    [11, 'p', ['The rank $R(\\lambda)$: longest row minus number of rows', [5, 'Sort the shapes by the rank modulo $5$: classes $A_0,\\dots,A_4$.', '']], (g, s) => {
    const show = go(s, 0, .5) * (1 - go(s, 4.2, 4.8)), fly = go(s, 4.6, 6.6);
    g.fade(go(s, 4.4, 5.4), () => dial(g, 290, 206, 62, 5, null, undefined, 15));
    NINE.forEach((shape, k) => { const a = gridSpot(k), b = hourSpot[k]; g.fade(1 - show * .88, () => centred(g, shape, mix(a[0], b[0], fly), mix(a[1], b[1], fly), mix(6, 4.8, fly), ...HUES[hour(shape)])); });
    g.fade(show, () => {
      shapeAt(g, HOME[0], 60, 120, 30);
      g.fade(go(s, .7, 1.1), () => { g.line([[60, 104], [268, 104]], C.rust, 3); g.text(164, 86, 'longest row 7'); });
      g.fade(go(s, 1.4, 1.8), () => { g.line([[44, 121], [44, 179]], C.rust, 3); g.text(50, 204, '2 rows', 20, C.ink, 'left'); });
      g.fade(go(s, 2, 2.4), () => g.text(164, 270, '7 − 2 = 5', 30));
      const turn = 5 * go(s, 2.3, 3.6); dial(g, 420, 200, 100, 5, turn, h => turn > 4.95 && h === 0, 21);
    });
  }],
    [10, 'p', ['Each of the five classes has exactly six shapes.', [2.6, 'The problem: find an explicit rule $f\\colon A_r\\to A_{r+1}$', 'gold'], [5, 'that comes home after five steps: $f^5=\\mathrm{id}$.', '']], (g, s) => {
    NINE.forEach((shape, k) => centred(g, shape, ...hourSpot[k], 4.8, ...HUES[hour(shape)]));
    dial(g, 290, 206, 62, 5, null, undefined, 15);
    for (let h = 0; h < 5; h++) g.fade(go(s, 2.6 + .25 * h, 3 + .25 * h), () => { const [x, y] = spot(290, 206, 97, h + .5, 5), [u, v] = spot(290, 206, 97, h + .62, 5), a = Math.atan2(v - y, u - x); g.line([spot(290, 206, 97, h + .34, 5), spot(290, 206, 98, h + .42, 5), [x, y], spot(290, 206, 98, h + .58, 5), [u, v]], C.rust, 3); for (const b of [a + .5, a - .5]) g.line([[u, v], [u - 10 * Math.cos(b), v - 10 * Math.sin(b)]], C.rust, 3); });
    g.fade(go(s, 3.9, 4.4), () => g.text(290, 206, '?', 44, C.rust));
  }],
    [12, 's', ['Yes: squares move, and the rank grows by $1$ modulo $5$.', [1, '$R(f(\\lambda))\\equiv R(\\lambda)+1\\pmod 5$', 'green']], (g, s) => {
    const step = Math.min(5, Math.floor(s / 1.9)), k = step < 5 ? go(s - step * 1.9, .7, 1.7) : 0, now = HOME[step % 5], next = HOME[(step + 1) % 5];
    if (step < 5) morph(g, now, next, k, 26, 60, 28); else shapeAt(g, HOME[0], 26, 60, 28, C.gold, C.brown);
    dial(g, 440, 190, 100, 5, mod(step + k, 5), h => step >= 5 || h <= step, 21);
    g.text(26, 262, step < 5 && k > .02 && k < .98 ? '' : now[0] + ' − ' + now.length + ' = ' + minus(now[0] - now.length) + ', hour ' + hour(now), 22, C.ink, 'left');
    g.text(26, 330, now.join(' + '), 20, C.soft, 'left', 500);
  }],
    [9, 's', ['The rule puts all $30$ shapes into six circles of five.', [4, 'Two solutions, found independently in December 2026:', ''], [5.6, 'by Watts, and by Li, Lin and Zang', 'gold']], (g, s) => {
    CIRCLES.forEach((ring, c) => { const cx = 98 + c % 3 * 192, cy = 102 + Math.floor(c / 3) * 198; g.fade(go(s, .22 * c, .22 * c + .5), () => {
      g.disc(cx, cy, 44, null, C.line, 2);
      ring.forEach(shape => { const [x, y] = spot(cx, cy, 70, hour(shape), 5); centred(g, shape, x, y, 4.6, ...HUES[hour(shape)]); });
      span(5).forEach(h => { const k = go(s, 2 + h * .5, 2.5 + h * .5), a = 2 * Math.PI * (h + .18) / 5, e = a + 2 * Math.PI * .64 / 5 * k, at = b => [cx + 44 * Math.sin(b), cy - 44 * Math.cos(b)]; if (k > .1) { g.line(span(9).map(i => at(mix(a, e, i / 8))), C.brown, 3); g.arrow(at(e - .12), at(e), C.brown, 3); } });
    }); });
  }],
    [9, 's', ['It works for every $n=5k+4$, and modulo $7$ for $n=7k+5$.', [3, 'Watts’s rule is checked in Lean 4 for every size.', 'green'], [5.2, 'Both papers are preprints, not yet peer reviewed.', '']], (g, s) => {
    for (const [cx, p, words] of [[155, 5, '4, 9, 14, 19, …'], [425, 7, '5, 12, 19, 26, …']]) g.fade(go(s, p === 5 ? 0 : .8, p === 5 ? .6 : 1.4), () => { dial(g, cx, 160, 100, p, null, () => 0, 19); g.text(cx, 312, words, 24); g.text(cx, 344, 'squares', 20, C.soft, 'center', 500); });
  }]
  ]};
});
