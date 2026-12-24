longFilms.add('other-06-solution', K => {
const {span, sum, permutations, C, go, mix, on, card, HUES} = K;
/* ---- score, slopes and the seven-number grid ---- */
const prod = a => a.reduce((x, y) => x * y, 1), rows = A => A.map(sum), cols = A => A[0].map((_, j) => sum(A.map(r => r[j]))), per = A => A.length ? sum(permutations(span(A.length)).map(p => prod(p.map((j, i) => A[i][j])))) : 1, phi = A => prod(rows(A)) + prod(cols(A)) - per(A), fact = n => n ? n * fact(n - 1) : 1, even = n => span(n).map(() => Array(n).fill(1 / n));
const slope = (A, i, j) => prod(rows(A).filter((_, a) => a !== i)) + prod(cols(A).filter((_, b) => b !== j)) - per(A.filter((_, a) => a !== i).map(r => r.filter((_, b) => b !== j)));
const START = [[.8, .4], [.2, .6]], LOOSE = [[0, .4, .1, .2, .3], [.3, 0, .1, .1, .1], [.3, .1, .2, .1, .3], [.1, .2, .3, .3, .1], [.4, .3, .1, .3, .3]];
const block = (m, a, b, c, d, e, f, h) => [[0, a, ...Array(m).fill(b)], [c, 0, ...Array(m).fill(d)], ...span(m).map(() => [e, f, ...Array(m).fill(h)])], avg = A => { const q = (I, J) => sum(I.flatMap(i => J.map(j => A[i][j]))) / I.length / J.length, o = span(A.length).slice(2); return block(o.length, A[0][1], q([0], o), A[1][0], q([1], o), q(o, [0]), q(o, [1]), q(o, o)); }, MEAN = avg(LOOSE);
const POUR = t => { const A = block(3, .4 - t, .2, .4 - t, .2, .2, .2, .2); A[0][0] = A[1][1] = t; return A; };
// The numbers of the proof for middles x, y, w, last block h and m ordinary rows.
const proof = (m, x, y, w, h) => { const u = (2 * w + m * h) ** m, v = (2 * y + m * h) ** m, F = fact(m), D = u + v - F * h ** m, Kw = m * (u - F * h ** (m - 1) * w), Ky = m * (v - F * h ** (m - 1) * y), N = m * (m - 1) * F * h ** (m - 2), al = m * m * u - N * w * w - Kw * Kw / D, de = m * m * v - N * y * y - Ky * Ky / D, be = m * F * h ** (m - 1) * x - Kw * Ky / D, T = Kw * Ky / D + Math.sqrt(al * de); return {D, N, al, de, be, T, best: h * x / (m - 1) - T / N, need: T / (m * (m + 1) * F * h ** (m - 2)), room: Math.min(y * y * Math.sqrt(al / de), w * w * Math.sqrt(de / al))}; };
const HEAVY = [3, 2.11, .035, .035, .04], Q = proof(...HEAVY), gain = (e, z) => -Q.al * e * e + 2 * Q.be * e * z - Q.de * z * z - Q.N * e * e * z * z;
// The second comparison for m = 3: every coefficient of v^k t^j.
const mul = (p, q) => { const r = {}; for (const a in p) for (const b in q) { const [i, j] = a.split(',').map(Number), [k, l] = b.split(',').map(Number), n = (i + k) + ',' + (j + l); r[n] = (r[n] || 0) + p[a] * q[b]; } return r; }, add = (...ps) => { const r = {}; ps.forEach(p => { for (const a in p) r[a] = (r[a] || 0) + p[a]; }); return r; }, power = (p, n) => span(n).reduce(a => mul(a, p), {'0,0': 1});
const compare = m => { const U = power({'0,0': 2, '1,0': 2, '0,1': m}, m), V = power({'0,0': 2, '0,1': m}, m), q2 = {'0,0': 1, '1,0': 2, '2,0': 1}; return add(mul(mul(U, V), {'1,0': 2, '2,0': 1}), mul({['0,' + (m - 1)]: fact(m)}, add(mul(U, {'0,1': 1, '0,0': -2, '1,0': -2}), mul(mul(q2, V), {'0,0': 2, '0,1': -1})))); };
const TABLE = compare(3), KINDS = [18, 19, 22, 292, 53, 60, 278, 293, 300, 4680, 310, 316, 362, 4396, 4681, 854, 858, 4458, 4698, 4700, 4972, 5804, 13740];
/* ---- drawing ---- */
const G = [C.gold, C.brown], B = [C.sky, C.blue], E = [C.paper, C.red], DRY = [C.mint, C.teal], HUE = [[C.lilac, C.plum], [C.sky, C.blue], [C.mint, C.teal], [C.sand, C.rust]];
const square = (g, A, x, y, z, o = {}) => A.forEach((r, i) => r.forEach((v, j) => g.fade(o.k ? o.k(i, j) : 1, () => card(g, x + (j + .5) * z, y + (i + .5) * z, z - 4, o.name ? o.name(v, i, j) : v.toFixed(1), ...[...(o.look?.(i, j) || DRY), C.ink].slice(0, 3), o.size ?? z * .28))));
const group = (i, j) => i < 2 && j < 2 ? 0 : i < 2 ? 1 : j < 2 ? 3 : 2, letter = (i, j) => i < 2 && j < 2 ? i === j ? '0' : i ? 'c' : 'a' : i < 2 ? i ? 'd' : 'b' : j < 2 ? j ? 'f' : 'e' : 'g';
const tint = (a, b, k) => 'rgb(' + [1, 3, 5].map(i => Math.round(mix(parseInt(a.slice(i, i + 2), 16), parseInt(b.slice(i, i + 2), 16), Math.min(1, Math.max(0, k))))).join(',') + ')';
// The room for the two imbalances: a square, with the curve “product = need” far outside.
const ROOM = (g, s, x, y, u, k1, k2) => { const [, , yy, ww] = HEAVY; g.arrow([x - 14, y], [x + 5.7 * u, y], C.line, 3); g.arrow([x, y + 14], [x, y - 5.7 * u], C.line, 3); g.text(x + 5.7 * u - 6, y + 20, 'η', 20, C.ink); g.text(x - 20, y - 5.7 * u + 8, 'ζ', 20, C.ink); g.fade(k1, () => g.box(x, y - u, u, u, C.mint, C.teal, 2, 3)); g.grow(span(41).map(i => { const e = Math.exp(mix(Math.log(Q.need / yy / ww / 5.4), Math.log(5.4), i / 40)); return [x + e * u, y - Q.need / yy / ww / e * u]; }), k2, C.red, 5); };
return {name: 'The Dittert conjecture: the solution', poster: 246, logic: {phi, per, slope, START, LOOSE, MEAN, POUR, proof, HEAVY, Q, gain, compare, TABLE, KINDS}, scenes: [
  /* 1 */ [17, 'The answer', (g, s) => {
    g.say(on(s, .2), 320, 36, 'The even grid always wins', {tone: 'big', size: 24, w: 560});
    [2, 3, 4].forEach((n, q) => g.fade(go(s, .5 + q * .6, 1 + q * .6), () => { const x = 60 + q * 186, z = 132 / n; square(g, even(n), x, 74, z, {name: () => ['½', '⅓', '¼'][q], look: () => G, size: Math.min(30, z * .5)}); g.text(x + 66, 224, 'score ' + phi(even(n)).toFixed(3), 20, C.deep); })); g.fade(go(s, 2.4, 2.8), () => g.text(608, 140, '…', 34, C.soft));
    g.say(on(s, 3), 320, 290, 'For every $n\\ge2$: $\\ \\Phi(A)\\le2-\\dfrac{n!}{n^n}$, and only the even grid reaches it.', {w: 560, size: 20, tone: 'green'});
    g.say(on(s, 7.6), 320, 376, 'The proof is by **Xinan Dai, Wenhao Deng, Yingdong Shi, Tailin Wu and Yuchen Yang**. It is a preprint from 2026.', {w: 580, size: 19});
  }],
  /* 2 */ [22, 'Move a little weight', (g, s) => {
    const t = .2 * go(s, 14, 17), A = [[.8 - t, .4], [.2 + t, .6]]; square(g, A, 40, 92, 108, {name: v => v.toFixed(2), size: 26, look: (i, j) => s > 9.5 && !j && (i ? G : B)}); g.fade(go(s, 3, 3.6), () => span(2).forEach(i => span(2).forEach(j => g.text(40 + (j + .5) * 108, 92 + i * 108 + 90, 'slope ' + slope(START, i, j).toFixed(1), 16.5, C.brown))));
    g.hop([54, 150], [54, 246], 8, go(s, 10, 11), C.rust, 5); g.fade(on(s, .6), () => g.text(148, 344, 'score ' + phi(A).toFixed(3), 26, C.deep, 'center', 700));
    g.say(on(s, .3), 320, 38, 'First tool: move a tiny bit of weight between two cells.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[1.6, 'The total stays the same. Does the score go up?'], [4, 'The **slope** $\\dfrac{\\partial\\Phi}{\\partial a_{ij}}$ says how fast the score grows when this cell grows.', {tone: 'blue'}], [9.5, 'So take from the cell with slope $1.2$ and give to the cell with slope $1.8$.', {tone: 'gold'}], [14, 'The score rises.', {tone: 'green'}], [17, 'A **winner** has no such move left.']], {x: 474, top: 68, w: 302, gap: 11});
  }],
  /* 3 */ [21, 'Move a little weight', (g, s) => {
    const u = go(s, 2, 5), A = START.map(r => r.map(v => mix(v, .5, u))), Y = 304, H = v => (v - .9) * 190; [[0, 0], [0, 1], [1, 0], [1, 1]].forEach(([i, j], q) => { const v = slope(A, i, j), x = 36 + q * 58; g.box(x, Y - H(v), 44, H(v), ...DRY, 4, 2); g.text(x + 22, Y - H(v) - 15, v.toFixed(2), 17.5, C.ink); }); g.line([[24, Y], [330, Y]], C.line, 3); g.text(142, Y + 22, 'slopes of the cells with weight', 16.5, C.soft, 'center', 500);
    g.fade(on(s, 9), () => { const v = 1.18 + .1 * Math.sin(s * 1.6); g.box(280, Y - H(v), 44, H(v), C.blush, C.red, 4, 2.4); g.text(302, Y + 22, 'empty', 17, C.red); g.line([[28, Y - H(1.5)], [336, Y - H(1.5)]], C.rust, 3, [8, 7]); g.arrow([302, Y - H(1.33)], [302, Y - H(1.485)], C.rust, 3); });
    g.say(on(s, .3), 320, 38, 'What must the slopes of a winner look like?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'All cells with weight have the **same** slope. Otherwise we could move weight.'], [8.6, 'An **empty cell** can only receive. Its slope may be lower, but never higher.', {tone: 'red'}], [14.5, 'Call the difference $Z$: slope of the empty cell minus the common slope. A winner needs $Z\\le0$.', {tone: 'gold'}]], {x: 492, top: 72, w: 270, gap: 14});
  }],
  /* 4 */ [18, 'Move a little weight', (g, s) => {
    [[0, 73], [1, 383]].forEach(([q, x]) => g.fade(go(s, .8 + q * 5, 1.4 + q * 5), () => square(g, even(3), x, 74, 60, {name: (_, i, j) => q ? [1, 5].includes(i * 3 + j) ? '0' : '?' : s > 3.4 ? '⅓' : '?', look: (i, j) => q ? ([1, 5].includes(i * 3 + j) ? E : DRY) : s > 3.4 ? G : DRY, size: 25})));
    g.say(on(s, .3), 320, 38, 'Two kinds of grids could win.', {w: 600, size: 20.5, tone: 'bare'});
    g.say(on(s, 2), 163, 326, '**No empty cell.** Hwang proved long ago: then it is the even grid.', {w: 280, tone: 'green'}); g.say(on(s, 6), 473, 326, '**Some empty cells.** Nobody could rule this out for all sizes.', {w: 280, tone: 'red'});
    g.say(on(s, 11), 320, 402, 'Plan: suppose one exists, and find a move that beats it.', {w: 610, size: 19, tone: 'gold'});
  }],
  /* 5 */ [22, 'Two empty cells', (g, s) => {
    const PAT = [[[0, 0], [0, 1], [0, 2]], [[0, 1], [0, 2], [1, 1], [1, 2]], [[0, 2], [2, 1], [3, 3]]]; PAT.forEach((Z, q) => g.fade(go(s, 1.4 + q * 2.6, 1.9 + q * 2.6), () => { const x = 46 + q * 198, z = 38; span(4).forEach(i => span(4).forEach(j => { const e = Z.some(([a, b]) => a === i && b === j); card(g, x + (j + .5) * z, 84 + (i + .5) * z, z - 3, e ? '0' : '', ...(e ? E : DRY), C.ink, 20); })); g.fade(go(s, 2.2 + q * 2.6, 2.6 + q * 2.6), () => q < 2 ? g.cross(x + 76, 262, 11) : g.tick(x + 76, 262, 12)); if (q === 2) g.fade(go(s, 9, 9.6), () => [[0, 2], [2, 1]].forEach(([i, j]) => g.halo(1, x + (j + .5) * z, 84 + (i + .5) * z, 15, s))); }));
    g.say(on(s, .3), 320, 38, 'Where can the empty cells of a winner be?', {w: 600, size: 20.5, tone: 'bare'});
    g.say(on(s, 2), 222, 324, 'Gi-Sang Cheon and Ian Wanless: they never form **one rectangle**.', {w: 330, tone: 'blue'}); g.say(on(s, 9), 510, 330, 'So two of them lie in different rows **and** different columns.', {w: 230, tone: 'gold'});
    g.say(on(s, 14.6), 320, 402, 'Swapping rows or columns doesn’t change the score. Put these two in the top left corner.', {w: 620, size: 18, tone: 'bare'});
  }],
  /* 6 */ [21, 'Two empty cells', (g, s) => {
    const u = go(s, 7.5, 11), A = LOOSE.map((r, i) => r.map((v, j) => mix(v, MEAN[i][j], u))); square(g, A, 36, 80, 58, {name: (v, i, j) => i === j && i < 2 ? '0' : u > .99 ? letter(i, j) : v.toFixed(2), look: (i, j) => i === j && i < 2 ? E : HUE[group(i, j)], size: u > .99 ? 24 : 18}); if (s > 3.4 && s < 7) g.glow(on(s, 3.4, 6.6), 36, 80 + 116, 290, 174, s);
    g.say(on(s, .3), 320, 38, 'Next tool: averages. Here is a grid with $n=5$.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Two rows hold the special empty cells. The other $m=n-2$ rows are **ordinary**.'], [7, 'Replace the ordinary rows by their average. Do the same with the columns.', {tone: 'blue'}], [11.5, 'A lemma of Hwang: a winner stays a winner.', {tone: 'green'}], [15.5, 'Now only **7 numbers** are left: $a,b,c,d,e,f,g$', {tone: 'gold'}]], {x: 490, top: 72, w: 272, gap: 13});
  }],
  /* 7 */ [21, 'Two empty cells', (g, s) => {
    const SM = [['0', 'a', 'b'], ['c', '0', 'd'], ['e', 'f', 'g']], q = s < 3 ? -1 : s < 8 ? 0 : s < 10.5 ? 1 : s < 13 ? 2 : -1, set = [['a', 'c'], ['b', 'd'], ['e', 'f']]; SM.forEach((r, i) => r.forEach((v, j) => { const hot = q >= 0 && set[q].includes(v); card(g, 34 + (j + .5) * 76, 84 + (i + .5) * 76, 71, v, ...(v === '0' ? E : hot ? G : DRY), C.ink, 30); })); g.text(262 - 114, 334, 'g stands for a whole m × m block', 17, C.soft, 'center', 500);
    [['a', 'c', 'x', '\\xi'], ['b', 'd', 'y', '\\eta'], ['e', 'f', 'w', '\\zeta']].forEach(([p, r, m, z], i) => { const t0 = [3.4, 8, 10.5][i], y = 104 + i * 74, d = 34 * Math.sin(s * .9 + i) * go(s, t0 + 1.4, t0 + 2.4) + 36 * go(s, t0 + .6, t0 + 1.4); g.fade(go(s, t0, t0 + .5), () => { g.line([[290, y], [440, y]], C.line, 4); g.line([[365, y - 11], [365, y + 11]], C.teal, 4); g.disc(365 + d, y, 12, ...G, 2.4); g.disc(365 - d, y, 12, ...B, 2.4); g.text(365 + d, y - 1, p, 16); g.text(365 - d, y - 1, r, 16); }); g.say(on(s, t0), 540, y, '$' + p + '=' + m + '+' + z + '$\n$' + r + '=' + m + '-' + z + '$', {w: 150, size: 18.5}); });
    g.say(on(s, .3), 320, 38, 'Pair them up. Each pair has a **middle** and an **imbalance**.', {w: 620, size: 20, tone: 'bare'});
    g.say(on(s, 13), 455, 356, '$x,y,w$: middles\nImbalances: $\\xi$ (xi), $\\eta$ (eta), $\\zeta$ (zeta)\nThey never change the total.', {w: 340, tone: 'gold', size: 18});
  }],
  /* 8 */ [23, 'The empty cells want weight', (g, s) => {
    const t = .2 * go(s, 9, 14), A = POUR(t); square(g, A, 36, 78, 54, {name: v => v.toFixed(2), look: (i, j) => i < 2 && j < 2 ? (i === j ? t > 0 ? G : E : B) : DRY, size: 17.5}); g.hop([118, 76], [64, 76], -6, go(s, 8, 8.8) * (1 - go(s, 14, 14.5)), C.rust, 4); g.hop([64, 184], [118, 184], -3, go(s, 8, 8.8) * (1 - go(s, 14, 14.5)), C.rust, 4);
    g.fade(on(s, 3), () => g.text(171, 378, 'score ' + phi(A).toFixed(4), 27, C.deep, 'center', 700));
    g.say(on(s, .3), 320, 38, 'Try it with no imbalance at all. This grid has $n=5$.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'Every row and column makes 1. Two corner cells are empty.'], [7, 'Pour weight along the rows into the empty cells.', {tone: 'gold'}], [10.6, 'The totals stay 1. Only the permanent changes. It drops, so the score **rises**.', {tone: 'blue'}], [16, 'This grid was no winner. Here the pouring even ends at the even grid.', {tone: 'green'}]], {x: 490, top: 72, w: 272, gap: 13});
  }],
  /* 9 */ [22, 'The empty cells want weight', (g, s) => {
    g.say(on(s, .3), 320, 38, 'The same works for every size. Add the two values of $Z$.', {w: 610, size: 20, tone: 'bare'});
    g.say(on(s, 1.8), 320, 104, '$Z_{11}+Z_{22}=2\\,m!\\,g^{m-1}\\,(\\,g\\,x-2m\\,\\eta\\,\\zeta\\,)$', {w: 540, size: 24, tone: 'green'});
    g.say(on(s, 5), 120, 196, 'positive', {w: 160, to: [330, 128], bend: -10, tone: 'blue'}); g.say(on(s, 7), 330, 196, 'positive too', {w: 160, to: [410, 128], bend: 8, tone: 'blue'}); g.say(on(s, 9), 530, 196, 'the product of two imbalances', {w: 180, to: [508, 128], bend: 8, tone: 'gold'});
    g.say(on(s, 12.4), 168, 306, 'If $\\eta\\zeta\\le0$, the sum is **positive**. Then an empty cell has the higher slope. No winner!', {w: 280, tone: 'green'}); g.say(on(s, 17), 476, 306, 'A winner needs $\\eta\\zeta\\ge\\dfrac{g\\,x}{2m}$. The imbalance must be **strong**.', {w: 280, tone: 'red'});
  }],
  /* 10 */ [24, 'How strong can it be?', (g, s) => {
    const [, , yy, ww] = HEAVY, N = 25, z = 10.4, x = 44, y = 80, top = gain(Math.sqrt(Q.best), Math.sqrt(Q.best)); span(N).forEach(i => span(N).forEach(j => { const e = ((j + .5) / N * 2 - 1) * yy, q = (1 - (i + .5) / N * 2) * ww, v = gain(e, q) / top; g.fade(go(s, 2 + (i + j) * .03, 2.4 + (i + j) * .03), () => g.box(x + j * z, y + i * z, z + .5, z + .5, v > 0 ? tint('#fdf0d6', '#eab45f', v ** 2) : tint('#dcece6', '#36776e', Math.sqrt(-v / 60)), null, 0)); }));
    g.box(x, y, N * z, N * z, null, C.teal, 2, 2.4); const m = x + N * z / 2, c = y + N * z / 2, d = Math.sqrt(Q.best) / yy * N * z / 2; g.line([[m, y], [m, y + N * z]], C.soft, 1.4, [4, 5]); g.line([[x, c], [x + N * z, c]], C.soft, 1.4, [4, 5]); g.text(x + N * z + 14, c, 'η', 20); g.text(m, y - 13, 'ζ', 20); if (s > 7) { g.halo(on(s, 7), m + d, c - d, 9, s); g.halo(on(s, 7), m - d, c + d, 9, s); }
    g.text(m, y + N * z + 24, 'gold: better than no imbalance', 17, C.brown);
    g.say(on(s, .3), 320, 38, 'What does the score want? Try all values of $\\eta$ and $\\zeta$.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[2.4, 'Here nearly all weight sits in $a$ and $c$: $x=2.11$, $y=w=0.035$, $g=0.04$, $m=3$.', {size: 18}], [7, 'Now two **lopsided** spots are the best.', {tone: 'gold'}], [11, 'At such a top $\\displaystyle\\ \\eta\\zeta=\\frac{g\\,x}{m-1}-\\frac{T}{N}$', {tone: 'green', size: 19.5}], [15.6, '$T$ and $N$ are positive numbers that come from $y$, $w$, $g$ and $m$.', {tone: 'blue'}]], {x: 490, top: 72, w: 272, gap: 12});
    g.say(on(s, 20), 320, 396, 'So the score itself decides how strong the imbalance gets.', {w: 580, size: 19, tone: 'bare'});
  }],
  /* 11 */ [21, 'How strong can it be?', (g, s) => {
    g.say(on(s, .3), 320, 38, 'Put the two facts about $\\eta\\zeta$ together.', {w: 610, size: 20.5, tone: 'bare'});
    g.say(on(s, 1.4), 164, 106, 'No move into the empty cells: $\\ g\\,x\\le2m\\,\\eta\\zeta$', {w: 276, tone: 'blue'}); g.say(on(s, 4.6), 476, 106, 'Best place for the imbalance: $\\ \\eta\\zeta=\\frac{gx}{m-1}-\\frac TN$', {w: 276, tone: 'gold'});
    g.arrow([164, 148], [250, 196], C.line, 5 * go(s, 7.6, 8)); g.arrow([476, 148], [390, 196], C.line, 5 * go(s, 7.6, 8));
    g.say(on(s, 8), 320, 236, '$\\eta\\,\\zeta\\ \\ge\\ \\dfrac{T}{m\\,(m+1)\\,m!\\,g^{\\,m-2}}$', {w: 420, size: 25, tone: 'green'}); g.say(on(s, 10.6), 320, 312, 'The unknown $x$ has gone. This is a **lower limit** for the imbalance of a winner.', {w: 560});
    g.say(on(s, 15), 320, 384, 'For the numbers of our last picture: $\\ \\eta\\zeta\\ge' + Q.need.toFixed(4) + '$', {w: 520, size: 19.5, tone: 'gold'});
  }],
  /* 12 */ [23, 'How strong can it be?', (g, s) => {
    const x = 70, y = 366, u = 47; ROOM(g, s, x, y, u, go(s, 3, 3.6), go(s, 11, 13)); g.say(on(s, .3), 320, 36, 'But no cell can go below zero. That gives an **upper limit**.', {w: 620, size: 20, tone: 'bare'});
    g.stack(s, [[2, '$b=y+\\eta$ and $d=y-\\eta$ are positive, so $|\\eta|\\lt y$.'], [5, 'In the same way $|\\zeta|\\lt w$. The imbalances must stay in the green square.', {tone: 'green'}], [11, 'On the red curve $\\eta\\zeta$ is exactly the lower limit. A winner must be on it or beyond.', {tone: 'red'}], [17, 'In the square, $\\eta\\zeta$ stays below $' + Q.room.toFixed(4) + '$. We need $' + Q.need.toFixed(4) + '$.', {tone: 'gold'}]], {x: 490, top: 66, w: 272, gap: 12});
    g.fade(go(s, 3.2, 3.8), () => { g.text(x + u, y + 18, 'y', 18, C.deep); g.text(x - 16, y - u, 'w', 18, C.deep); }); const far = Math.sqrt(Q.need / HEAVY[2] / HEAVY[3]); g.fade(go(s, 17.5, 18.2), () => { g.line([[x + 1.12 * u, y - 1.12 * u], [x + (far - .12) * u, y - (far - .12) * u]], C.rust, 3, [9, 8]); g.text(x + 2.9 * u + 22, y - 2.3 * u, 'the gap', 19, C.brown); });
  }],
  /* 13 */ [22, 'Why it never fits', (g, s) => {
    const X = t => 50 + t * 74, Y = v => 352 - v * 8.6, F = [t => (2 + 3 * t) ** 3 / (6 * t), t => t * t + 6, t => (t - 1) ** 2 + 3], S = [C.deep, C.rust, C.plum]; g.arrow([44, 352], [336, 352], C.line, 3); g.arrow([50, 358], [50, 74], C.line, 3); g.text(330, 370, 't', 19);
    F.forEach((f, q) => { const pts = span(61).map(i => .04 + i * .06).filter(t => f(t) < 31.5).map(t => [X(t), Y(f(t))]); g.grow(pts, go(s, [5, 9, 11][q], [6.6, 10.4, 12.4][q]), S[q], 5); }); g.fade(go(s, 6.4, 7), () => g.text(X(.98), Y(27), 'z', 24, C.deep)); g.fade(go(s, 10.2, 10.8), () => g.text(X(2.75), Y(16.4), 't² + 6', 18, C.brown)); g.fade(go(s, 12.2, 12.8), () => g.text(X(2.9), Y(3.4), '(t − 1)² + 3', 18, C.plum));
    g.say(on(s, .3), 320, 36, 'One picture isn’t a proof. It must fail for **every** size.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[1.8, 'Take $w\\ge y$ and write $t=\\dfrac gy$. The first claim turns into one line:'], [5, '$z^2-\\big[(t-1)^2+3\\big]z+t^2\\gt0$ with $z=\\dfrac{(2+mt)^m}{m!\\,t^{m-2}}$', {tone: 'green', size: 18}], [9, 'For $m\\ge3$: $z\\gt t^2+6$. And this is more than $(t-1)^2+3$.', {tone: 'gold'}], [15.5, 'So $z$ beats the bracket, and the line is **true** for every $t\\gt0$.', {tone: 'blue'}]], {x: 492, top: 66, w: 276, gap: 12});
    g.text(176, 392, 'the curves for m = 3', 16.5, C.soft, 'center', 500);
  }],
  /* 14 */ [21, 'Why it never fits', (g, s) => {
    const KS = span(5).map(i => i + 1), JS = span(7); KS.forEach((k, r) => JS.forEach(j => { const v = TABLE[k + ',' + j]; if (!v) return; g.fade(go(s, 3 + (r + j) * .25, 3.4 + (r + j) * .25), () => { g.box(54 + j * 49, 84 + r * 42, 46, 38, ...DRY, 5, 1.6); g.text(77 + j * 49, 103 + r * 42, v, v > 9999 ? 14.5 : 16); }); })); KS.forEach((k, r) => g.text(32, 103 + r * 42, 'v' + '¹²³⁴⁵'[r], 18, C.blue)); JS.forEach(j => g.text(77 + j * 49, 308, 't' + '⁰¹²³⁴⁵⁶⁷'[j], 17, C.brown));
    g.say(on(s, .3), 320, 38, 'The second claim compares the two directions, $y$ and $w$.', {w: 620, size: 20, tone: 'bare'});
    g.say(on(s, 1.4), 534, 116, 'Write $\\dfrac wy=1+v$ with $v\\ge0$.', {w: 196, size: 18, tone: 'blue'}); g.say(on(s, 6), 534, 232, 'The table is the whole polynomial for $m=3$. **No minus sign!**', {w: 196, size: 18, tone: 'green'});
    g.say(on(s, 11), 320, 350, 'A sum of positive terms can’t be negative. The authors show the same for **every** $m\\ge3$.', {w: 580}); g.say(on(s, 16.2), 320, 408, 'No grid fits both limits. **No winner has an empty cell.**', {w: 600, size: 19, tone: 'gold'});
  }],
  /* 15 */ [20, 'What is certain', (g, s) => {
    KINDS.forEach((mask, q) => g.fade(go(s, 1.4 + q * .16, 1.8 + q * .16), () => { const r = q < 12 ? 0 : 1, x = 30 + (r ? q - 12 : q) * 49 + r * 24, y = 82 + r * 58; span(16).forEach(k => g.box(x + (k & 3) * 10.4, y + (k >> 2) * 10.4, 9.4, 9.4, mask >> k & 1 ? C.red : C.mint, mask >> k & 1 ? null : C.teal, 1.5, .8)); }));
    g.say(on(s, .3), 320, 38, 'That was $n\\ge5$. The small sizes need their own care.', {w: 610, size: 20.5, tone: 'bare'});
    g.say(on(s, 2.4), 320, 232, 'For $n=4$ there are 23 possible patterns of empty cells (red). The same plan works, with one extra inequality.', {w: 580, tone: 'gold'});
    g.say(on(s, 8.6), 320, 312, 'It is written as a sum with 77 weights. One weight is zero, and all others are positive.', {w: 580, tone: 'blue'}); g.say(on(s, 13.6), 320, 386, '$n=2$ was done by Sinkhorn and $n=3$ by Hwang. **All sizes are covered.**', {w: 580, tone: 'green'});
  }],
  /* 16 */ [22, 'What is certain', (g, s) => {
    g.say(on(s, .2), 320, 34, 'What is certain, and what isn’t', {tone: 'big', size: 23, w: 560});
    [[1.2, 'There is a proof for every size. Only the even grid wins.', 'green', ''], [4.6, 'It is a preprint, not refereed yet. The authors explored with an AI system and say that they checked the proof by hand.', '', '!'], [10, 'Tom Adamczewski’s project has a separate proof for all sizes, written by AI and checked in Lean 4.', 'green', ''], [15.6, 'This site has not run that Lean check again.', 'gold', '!']].forEach(([a, t, tone, m], i) => { const y = 94 + i * 78; g.fade(on(s, a), () => { g.disc(48, y, 21, m ? C.sand : C.mint, m ? C.rust : C.teal, 3); if (m) g.text(48, y, m, 25, C.brown, 'center', 700); else g.tick(48, y, 10); }); g.say(on(s, a), 352, y, t, {w: 540, size: 18, tone}); });
    g.say(on(s, 19), 320, 400, 'Sharing out evenly wins, in every size.', {w: 520, size: 20, tone: 'green'});
  }]
]};
});
