longFilms.add('opac-026-partial', K => {
const {span, sum, go, mix, between, HUES, C, on, choose, shape} = K;
const title = (g, s, w) => g.say(on(s, .2), 320, 28, w, {tone: 'big', size: 21, w: 610}), lap = (s, a, d) => s < a ? 0 : (s - a) / d % 1, ball = (g, p, r = 9, h = HUES[1]) => g.disc(p[0], p[1], r, ...h, 2.6), run = (g, a, b, k, r, h) => ball(g, [mix(a[0], b[0], k), mix(a[1], b[1], k)], r, h), bob = (s, d = 3) => .5 - .5 * Math.cos(s * 2 * Math.PI / d);
const pi = Math.PI, LOW = HUES[2], UPP = HUES[1], cells = l => l.flatMap((v, i) => span(v).map(j => [i, j])), arm = (l, i, j) => l[i] - j - 1, leg = (l, i, j) => l.filter(v => v > j).length - i - 1;
// The two numbers of a box as [plain part, number of α]: pick 0 is α·arm + leg + 1, pick 1 is α·(arm + 1) + leg. A list holds the numbers in front of 1, α, α², …
const two = (l, [i, j], u) => u ? [leg(l, i, j), arm(l, i, j) + 1] : [leg(l, i, j) + 1, arm(l, i, j)], word = ([b, a]) => (a ? (a > 1 ? a : '') + 'α' : '') + (a && b ? ' + ' : '') + (b || !a ? b : ''), grow1 = (q, [b, a]) => span(q.length + 1).map(k => (q[k] || 0) * b + (q[k - 1] || 0) * a);
const product = T => { let q = [1]; T.forEach(([l, u]) => cells(l).forEach((c, i) => { q = grow1(q, two(l, c, u[i])); })); while (!q[q.length - 1]) q.pop(); return q; };
// Rule 1: add the row of r tiles, at most one new tile in each column. Rule 2: μ, a rectangle w wide and h high over it, and the missing corner.
const strip1 = (mu, la) => { const col = j => la.some((v, i) => v > j && (mu[i] || 0) <= j); return [[mu, cells(mu).map(c => col(c[1]) ? 1 : 0)], [[sum(la) - sum(mu)], span(sum(la) - sum(mu)).map(() => 1)], [la, cells(la).map(c => col(c[1]) ? 0 : 1)]]; };
const laid = (mu, w, h) => { const s = span(h).map(i => Math.min(mu[i] || 0, w)), bar = s.map(v => w - v).reverse().filter(v => v), la = span(Math.max(h, mu.length)).map(i => Math.max(mu[i] || 0, i < h ? w : 0)), t = s.findIndex(v => v < w), x = s[h - 1]; return [[mu, cells(mu).map(([i]) => i < t ? 1 : 0)], [bar, cells(bar).map(() => 1)], [la, cells(la).map(([i, j]) => i < t ? 0 : j < x ? 1 : j >= w ? 0 : s[h - 1 - (i - t)] > j ? 1 : 0)]]; };
const ROW = strip1([3, 1], [4, 2, 1]), RECT = laid([4, 2, 1], 5, 3), UNI = laid([4, 2, 2, 1, 1], 3, 4), SMALL = laid([3, 1], 2, 2), PSMALL = product(SMALL), STEPS = SMALL.flatMap(([l, u]) => cells(l).map((c, i) => two(l, c, u[i]))), PRE = span(STEPS.length + 1).map(n => STEPS.slice(0, n).reduce(grow1, [1])), SHAPE = [5, 3, 3, 1];
const COUNT = [404, 212, 13], SEVEN = [[4, 2, 1], [4, 1, 1, 1], [3, 2, 2], [3, 2, 1, 1], [3, 1, 1, 1, 1]], TWICE = {6: [77, 1], 7: [152, 2], 8: [336, 10], 9: [639, 26], 10: [1292, 82], 11: [2385, 196], 12: [4541, 506], 13: [8144, 1132]}, HARD = [0, 0, 0, 0, 24, 192, 378, 192, 24];
const diag = (g, l, x, y, z, u, k = 1) => cells(l).forEach(([i, j], n) => { const f = Math.min(1, Math.max(0, k * sum(l) - n)), h = u ? (u[n] ? UPP : LOW) : HUES[0]; g.box(x + j * z, y + i * z, z - 3, z - 3, ...(u && f <= 0 ? [C.paper, C.line] : h), 4, 2.4); if (u && f > .5 && z > 21) g.text(x + j * z + z / 2 - 1.5, y + i * z + z / 2, u[n] ? '→' : '↓', z * .55, u[n] ? C.brown : C.blue, 'center', 700); });
const spin = (g, pts, o, t) => pts.map(([x, y]) => [o[0] + (x - o[0]) * Math.cos(t) - (y - o[1]) * Math.sin(t), o[1] + (x - o[0]) * Math.sin(t) + (y - o[1]) * Math.cos(t)]);
return {name: 'Amounts that never go below zero: the partial solution', poster: 207, logic: {ROW, RECT, UNI, SMALL, PSMALL, PROWS: product(ROW), PRECT: product(RECT), PUNI: product(UNI), PRE, COUNT, SEVEN, TWICE, HARD, SHAPE, NUMS: [0, 1].map(u => cells(SHAPE).map(c => two(SHAPE, c, u)))}, scenes: [
  /* 1 */ [22, 'What is settled', (g, s) => {
    const n = Math.floor(629 * go(s, .8, 8)), at = i => [43 + i % 37 * 15, 62 + Math.floor(i / 37) * 13]; span(629).forEach(i => { const [x, y] = at(i), h = i < 404 ? HUES[0] : i < 616 ? HUES[2] : HUES[4]; g.box(x, y, 13, 11, ...(i < n ? [h[1], h[1]] : [C.paper, C.faint]), 2, 1.3); }); if (s < 8) { const [x, y] = at(Math.min(628, n)); g.halo(1, x + 6, y + 5, 10, s); } else { const a = Math.floor(s / 3) % 3, y0 = [0, 404, 616][a], i = y0 + Math.floor((s % 3) / 3 * COUNT[a]), [x, y] = at(i); g.halo(1, x + 6, y + 5, 11, s, C.rust); }
    g.say(on(s, .2), 320, 28, 'Which amounts surely have no minus sign?', {w: 600, tone: 'big', size: 21});
    g.say(on(s, 2.4), 320, 316, 'One little box for each amount, for all products with up to $8$ squares.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 9), 320, 358, '$404$ green ones: two proved rules cover them.', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 14), 320, 400, '$212$ blue ones wait for a check. For $13$ red ones **no rule** is known.', {w: 600, tone: 'red', size: 17.5});
  }],
  /* 2 */ [22, 'Two numbers in every box', (g, s) => {
    const z = 42, x0 = 60, y0 = 72, L = cells(SHAPE), n = Math.floor(s / 2.1) % L.length, c = L[n], A = two(SHAPE, c, 1), B = two(SHAPE, c, 0), X = x0 + c[1] * z + z / 2 - 1, Y = y0 + c[0] * z + z / 2 - 1; diag(g, SHAPE, x0, y0, z); span(SHAPE[c[0]] - c[1] - 1).forEach(q => g.box(X + (q + 1) * z - z / 2 + 1, Y - z / 2 + 1, z - 3, z - 3, ...UPP, 4, 3)); span(leg(SHAPE, ...c)).forEach(q => g.box(X - z / 2 + 1, Y + (q + 1) * z - z / 2 + 1, z - 3, z - 3, ...LOW, 4, 3)); g.box(X - z / 2 + 1, Y - z / 2 + 1, z - 3, z - 3, C.paper, C.rust, 4, 4); g.halo(1, X, Y, 12, s); g.text(330, 196, '→', 26, C.brown, 'center', 700); g.text(330, 236, '↓', 26, C.blue, 'center', 700); g.text(362, 196, word(A), 24, C.brown, 'left', 700); g.text(362, 236, word(B), 24, C.blue, 'left', 700);
    g.say(on(s, .2), 320, 28, 'Every box of a shape carries **two** numbers.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.6), 474, 76, 'arm: boxes to the right', {w: 300, tone: 'gold', size: 17.5});
    g.say(on(s, 3), 474, 120, 'leg: boxes below', {w: 300, tone: 'blue', size: 17.5});
    g.say(on(s, 6), 320, 296, 'First number: $\\alpha\\cdot(\\text{arm}+1)+\\text{leg}$', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 9), 320, 342, 'Second number: $\\alpha\\cdot\\text{arm}+\\text{leg}+1$', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 14), 320, 388, 'The dial $\\alpha$ is positive. So neither has a **minus sign**.', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 3 */ [24, 'Two numbers in every box', (g, s) => {
    const m = Math.min(STEPS.length, Math.floor(go(s, 1.6, 19.6) * STEPS.length + .001)), f = s < 1.6 ? 1 : Math.min(1, (go(s, 1.6, 19.6) * STEPS.length % 1) * 2.4), Q = PRE[m], P0 = PRE[Math.max(0, m - 1)], top = Math.max(...Q, 1), t0 = Math.max(...P0, 1); span(9).forEach(k => { const v = m === STEPS.length ? Q[k] || 0 : mix(P0[k] || 0, Q[k] || 0, f), h = 150 * Math.sqrt(v / (m === STEPS.length ? top : mix(t0, top, f))), x = 40 + k * 64; if (v > .5) { g.box(x, 246 - h, 52, h, ...HUES[0], 4, 2.6); g.text(x + 26, 246 - h - 14, Math.round(v), 19, C.ink, 'center', 700); } g.text(x + 26, 264, k ? 'α' + ['', '', '²', '³', '⁴', '⁵', '⁶', '⁷', '⁸'][k] : '1', 17, C.soft); }); g.line([[30, 247], [610, 247]], C.ink, 2.4); if (m && m < STEPS.length) { g.text(320, 63, '× ( ' + word(STEPS[Math.min(m, STEPS.length) - 1]) + ' )', 24, C.rust, 'center', 700); g.glow(1, 244, 47, 152, 32, s); } if (m === STEPS.length) { const k = 4 + Math.floor(s) % 4, h = 150 * Math.sqrt(Q[k] / top); g.glow(1, 36 + k * 64, 220 - h, 60, 54 + h, s); }
    g.say(on(s, .2), 320, 28, 'Now multiply such numbers, one box after another.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 3), 320, 304, 'Each bar is the number in front of a power of $\\alpha$.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 9), 320, 346, 'Every step only adds and multiplies positive numbers.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 16), 320, 388, 'So a product of box numbers **can’t** hide a minus sign.', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 4 */ [22, 'Rule one: add a row', (g, s) => {
    const [mu, , la] = ROW.map(r => r[0]), z = 46, x0 = 210, y0 = 78, NEW = [[0, 3], [1, 1], [2, 0]]; diag(g, mu, x0, y0, z); NEW.forEach(([i, j], q) => { const k = go(s, 3 + q * 1.4, 4.4 + q * 1.4), a = [x0 + j * z, y0 + i * z], b = [440 + q * z, 210]; const p = between(b, a, k); g.box(p[0], p[1], z - 3, z - 3, ...HUES[1], 4, 3); }); if (s > 8) { const j = Math.floor(s / 1.3) % 4; g.glow(1, x0 + j * z - 3, y0 - 4, z + 2, [3, 2, 1, 1][j] * z + 4, s); }
    g.say(on(s, .2), 320, 28, 'The oldest rule: multiply by a block with **one row**.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.4), 520, 164, '$3$ new tiles', {w: 200, tone: 'gold', size: 17.5});
    g.say(on(s, 2.4), 105, 62, 'the shape you start with', {w: 200, tone: 'bare', size: 17});
    g.say(on(s, 8), 320, 290, 'No column may get two new tiles.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 12.4), 320, 332, 'Then every box of the three shapes picks **one** of its two numbers.', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 17), 320, 384, '**Richard Stanley** proved the rule himself, in $1989$, for all such rows.', {w: 600, tone: 'gold', size: 17.5});
  }],
  /* 5 */ [22, 'Rule one: add a row', (g, s) => {
    const X = [36, 236, 420], z = 42, k = [go(s, 1.4, 4.6), go(s, 5, 7), go(s, 7.4, 12)], P = product(ROW); ROW.forEach(([l, u], i) => diag(g, l, X[i], 92, z, u, k[i])); g.text(206, 114, '×', 24, C.soft); g.text(392, 114, '×', 24, C.soft); [[0, [0, 1, 2]], [2, [0, 1, 3]]].forEach(([i, col]) => { const c = Math.floor(s / 1.1) % 3, j = col[c], hgt = ROW[i][0].filter(v => v > j).length; if (hgt) g.glow(1, X[i] + j * z - 3, 89, z + 2, hgt * z + 2, s, C.rust); }); const f = go(s, 13, 15); if (f > 0) P.forEach((v, q) => { if (v) { g.fade(f, () => { g.box(24 + (q - 6) * 100, 232, 94, 34, C.mint, C.teal, 6, 2.6); g.text(71 + (q - 6) * 100, 249, v + ' α' + ['', '', '²', '³', '⁴', '⁵', '⁶', '⁷', '⁸', '⁹', '¹⁰', '¹¹', '¹²', '¹³'][q], 17.5, C.ink, 'center', 700); }); } });
    g.say(on(s, .2), 320, 28, 'Which box picks which number?', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.4), 320, 62, 'gold →: the first number · blue ↓: the second number', {w: 600, tone: 'bare', size: 17});
    g.say(on(s, 5.6), 320, 300, 'Old shape: gold in every column that gets a new tile, else blue.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 9.4), 320, 342, 'New shape: just the other way round. The row itself is gold.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 15), 320, 384, 'Multiply all $14$ numbers: a list with only positive entries.', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 6 */ [23, 'Rule two: fill a rectangle', (g, s) => {
    const z = 40, w = 5, h = 3, x0 = 80, y0 = 78, mu = RECT[0][0], bar = RECT[1][0]; diag(g, mu, x0, y0, z); g.box(x0 - 3, y0 - 3, w * z + 3, h * z + 3, null, C.ink, 4, 3.4); const k = go(s, 4, 8.6), o = between([440, 110], [x0 + w * z - 3, y0 + h * z - 3], k), t = pi * k; cells(bar).forEach(([i, j]) => { const q = [[j * z, i * z], [j * z + z - 3, i * z], [j * z + z - 3, i * z + z - 3], [j * z, i * z + z - 3]].map(([x, y]) => [o[0] + x * Math.cos(t) - y * Math.sin(t), o[1] + x * Math.sin(t) + y * Math.cos(t)]); g.area(q, ...HUES[1], 3); }); if (k > 0 && k < 1) g.halo(1, ...o, 9, s); if (k === 1) { const M = cells([5, 5, 5]), c = M[Math.floor(s * 2) % 15]; g.halo(1, x0 + c[1] * z + z / 2, y0 + c[0] * z + z / 2, 12, s); }
    g.say(on(s, .2), 320, 28, 'Take a shape inside a rectangle. What’s missing?', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 2, 4.1), 490, 75, 'the missing part', {w: 260, tone: 'gold', size: 17.5});
    g.say(on(s, 4.4), 490, 75, 'Turn it halfway round.', {w: 270, tone: 'blue', size: 17.5});
    g.say(on(s, 9.4), 320, 300, 'It fits exactly. So the rectangle appears in the product of these two blocks.', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 14.6), 320, 356, 'For this amount, too, each box picks one of its two numbers.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 19), 320, 398, '**Tommy Wuxing Cai** and **Naihuan Jing** proved it in $2013$.', {w: 600, tone: 'blue', size: 17.5});
  }],
  /* 7 */ [24, 'Rule two: fill a rectangle', (g, s) => {
    const X = [40, 216, 390], z = 34, k = [go(s, 1.2, 3.6), go(s, 4, 6), go(s, 6.6, 10.6)]; RECT.forEach(([l, u], i) => diag(g, l, X[i], 84, z, u, k[i])); g.text(196, 100, '×', 24, C.soft); g.text(371, 100, '×', 24, C.soft); if (s > 11) { const M = cells(RECT[0][0]), n = Math.floor(s / 1.2) % M.length, [i, j] = M[n], f = lap(s, 0, 1.2), a = [X[0] + j * z + z / 2 - 1, 84 + i * z + z / 2 - 1], b = [X[2] + j * z + z / 2 - 1, 84 + (2 - i) * z + z / 2 - 1]; g.halo(1, ...a, 11, s); ball(g, between(a, b, go(f, .1, .8)), 7, HUES[4]); g.halo(1, ...b, 11, s); }
    g.say(on(s, .2), 320, 28, 'The pattern of choices inside a rectangle', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.6), 108, 226, 'shape: all blue', {w: 150, tone: 'blue', size: 17.5});
    g.say(on(s, 4.4), 284, 226, 'rest: all gold', {w: 150, tone: 'gold', size: 17.5});
    g.say(on(s, 7.4), 475, 226, 'rectangle: both', {w: 220, tone: 'bare', size: 17});
    g.say(on(s, 11), 320, 290, 'In the rectangle, the shape upside down is gold.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 15.4), 320, 332, 'Swap the roles of the two parts: the product stays the same.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 19.4), 320, 374, 'All $30$ numbers are positive, so there’s no minus.', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 8 */ [25, 'Rule three: any shape', (g, s) => {
    const [mu, bar, la] = UNI.map(r => r[0]), z = 36, x0 = 60, y0 = 74, k = go(s, 2.6, 5), dx = mix(300, 0, k); diag(g, mu, x0, y0, z); g.box(x0 - 3 + dx, y0 - 3, 3 * z + 3, 4 * z + 3, null, C.blue, 4, 4); const GAP = cells(la).filter(([i, j]) => (mu[i] || 0) <= j), f = go(s, 6, 7.6), t = go(s, 9, 13); if (f > 0) GAP.forEach(([i, j], q) => { const o = [x0 + 3 * z - 3, y0 + 4 * z - 3], T = pi * t, e = between(o, [400, 86], t), P = [[j, i], [j + 1, i], [j + 1, i + 1], [j, i + 1]].map(([a, b], m) => { const px = x0 + a * z - (a > j ? 3 : 0) - o[0], py = y0 + b * z - (b > i ? 3 : 0) - o[1]; return [e[0] + px * Math.cos(T) - py * Math.sin(T), e[1] + px * Math.sin(T) + py * Math.cos(T)]; }); g.fade(f, () => { if (t > 0) g.box(x0 + j * z, y0 + i * z, z - 3, z - 3, C.sand, C.rust, 4, 2.4); g.area(P, ...HUES[1], 2.6); }); }); { const c = GAP[Math.floor(s * 1.4) % GAP.length]; if (s > 6) g.halo(1, x0 + c[1] * z + z / 2, y0 + c[0] * z + z / 2, 11, s); else g.halo(1, x0 + dx + 3 * z, y0 + 4 * z, 9, s); }
    g.say(on(s, .2), 320, 28, 'The newer rule: lay a rectangle over **any** shape.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.8, 8.6), 480, 262, 'The shape may stick out below and to the right.', {w: 270, tone: 'blue', size: 17.5});
    g.say(on(s, 9), 480, 240, 'Collect only the boxes that the rectangle adds.', {w: 270, tone: 'gold', size: 17.5});
    g.say(on(s, 13.4), 320, 305, 'Shape times added part: the union appears, just once.', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 17.4), 320, 347, '**Per Alexandersson** and **Ryan Mickler**, a preprint of $2023$', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 21), 320, 389, 'It contains rule two: then nothing sticks out.', {w: 600, tone: 'gold', size: 17.5});
  }],
  /* 9 */ [25, 'Rule three: any shape', (g, s) => {
    const X = [40, 254, 420], z = 36, k = [go(s, 1.2, 4), go(s, 4.4, 6), go(s, 6.4, 11)]; UNI.forEach(([l, u], i) => diag(g, l, X[i], 70, z, u, k[i])); g.text(218, 88, '×', 24, C.soft); g.text(380, 88, '×', 24, C.soft); if (s > 11) { g.box(X[2] + z - 2, 70 + z - 2, 2 * z + 1, 3 * z + 1, null, C.red, 4, 4); const M = [[0, 2], [2, 2], [2, 0], [4, 0]], [i, j] = M[Math.floor(s / 1.6) % 4], u = UNI[2][1][cells(UNI[2][0]).findIndex(c => c[0] === i && c[1] === j)]; g.halo(1, X[2] + j * z + z / 2 - 1, 70 + i * z + z / 2 - 1, 12, s, u ? C.rust : C.blue); }
    g.say(on(s, .2), 320, 28, 'The rule for the example of the last scene', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 11.4), 250, 206, 'red frame: the small rectangle at the gap', {w: 210, tone: 'red', size: 17.5});
    g.say(on(s, 13), 320, 286, 'Inside the red frame it’s rule two again.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 16.4), 320, 328, 'Left of it and above it, whole blocks of boxes pick the same number.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 20), 320, 384, '$14$ boxes choose gold, $14$ choose blue. This site tested the rule for all sizes up to $8$: no miss.', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 10 */ [24, 'Why does it work?', (g, s) => {
    const X = [20, 140, 274, 392, 510], z = 28, y0 = 96, n = Math.floor(s / 1.7) % 5; SEVEN.forEach((l, i) => { const lit = i === 2 && s > 6; diag(g, l, X[i], y0, z); const c = [X[i] + z + z / 2 - 1, y0 + 2 * z + z / 2 - 1], has = (l[2] || 0) > 1; g.fade(go(s, 3 + i * .5, 3.6 + i * .5), () => g.box(X[i] + z - 1, y0 + 2 * z - 1, z - 1, z - 1, has ? C.gold : null, C.red, 3, 3.2)); if (s > 6) has ? g.tick(X[i] + 50, y0 + 4.4 * z, 11) : g.cross(X[i] + 60, y0 + 5.4 * z, 8); if (i === n) g.halo(1, ...c, 15, s); }); 
    g.say(on(s, .2), 320, 28, 'The trick: a searchlight on **one** box', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.6), 320, 64, 'Shape $(3,1,1)$ times a column of two: these five shapes come out.', {w: 620, tone: 'bare', size: 17});
    g.say(on(s, 7), 320, 288, 'Red: the corner of the rectangle. Only **one** shape has it.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 12), 320, 342, 'Mickler has a formula that adds up all amounts, with a separate signal for each box.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 17.6), 320, 398, 'Listen to the red corner, and you hear just one amount.', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 11 */ [24, 'Why does it work?', (g, s) => {
    const z = 32, x0 = 70, y0 = 72, core = [3, 2, 2, 1], ADD = [[0, 3], [4, 0]], w = 3, m = s < 5 ? 0 : s < 12 ? 1 : 2, base = [[3, 2, 2, 1], [4, 2, 2, 1], [4, 2, 2, 1, 1]][m]; diag(g, base, x0, y0, z); cells([3, 3, 3, 3]).filter(([i, j]) => core[i] <= j).forEach(([i, j]) => g.box(x0 + j * z, y0 + i * z, z - 3, z - 3, ...UPP, 4, 2.4)); g.box(x0 - 3, y0 - 3, 3 * z + 3, 4 * z + 3, null, C.blue, 4, 3.4); ADD.forEach(([i, j], q) => { const T = [5, 12][q], k = go(s, T, T + 1.6), p = between([290, 100 + q * 90], [x0 + j * z, y0 + i * z], k); g.box(p[0], p[1], z - 3, z - 3, ...HUES[4], 4, 3); if (s > T + 1.8 && s < T + 7) { const f = lap(s, T + 1.8, 1.4), e = q ? [x0 + 14, y0 + mix(4, 0, f) * z + 14] : [x0 + mix(3, 0, f) * z + 14, y0 + 14]; g.halo(1, ...e, 12, s); } }); if (s >= 19) { const c = cells([4, 3, 3, 3, 1])[Math.floor(s * 2) % 14]; g.halo(1, x0 + c[1] * z + 14, y0 + c[0] * z + 14, 11, s); }
    g.say(on(s, .2), 320, 28, 'From the rectangle to any shape', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.4), 480, 82, 'Start with what lies inside the rectangle: rule two.', {w: 260, tone: 'gold', size: 17.5});
    g.say(on(s, 6), 480, 162, 'Then add the outside boxes, one at a time.', {w: 260, tone: 'red', size: 17.5});
    g.say(on(s, 9), 320, 284, 'A new box changes the arms in its row and the legs in its column.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 14), 320, 336, 'All other factors cancel, like $\\frac{3\\,\\cdot\\,5}{5}=3$.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 19), 320, 386, 'At the end there’s one number for each box, as promised.', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 12 */ [24, 'What is left', (g, s) => {
    const F = [[2, 1], [1, 2]], k = go(s, 1, 3); HARD.slice(4).forEach((v, i) => { const h = 74 * Math.sqrt(v / 378) * k, x = 40 + i * 58; g.box(x, 150 - h, 50, h, ...HUES[0], 4, 2.6); g.text(x + 25, 150 - h - 13, v, 18, C.ink, 'center', 700); }); { const T = [['6α⁴', 82], ['2 + α', 92], ['1 + 2α', 100], ['2 + 11α + 2α²', 190]]; let x = 60; T.forEach(([t, w], i) => { g.fade(go(s, 4 + i, 5 + i), () => { g.box(x, 172, w, 40, ...(i === 3 ? HUES[4] : HUES[1]), 7, 3); g.text(x + w / 2, 192, t, 20, C.ink, 'center', 700); }); if (i === 3 && s > 7) g.glow(1, x - 4, 168, w + 8, 48, s, C.red); x += w + 18; }); } if (s > 12) { const q = Math.floor(s / 2.4) % 2, t = [['(1 + α) · (2 + 2α)', '2 + 4α + 2α²'], ['(1 + 2α) · (2 + α)', '2 + 5α + 2α²']][q]; g.text(200, 244, t[0], 20, C.brown, 'center', 700); g.text(330, 244, '=', 20, C.soft); g.text(430, 244, t[1], 20, C.brown, 'center', 700); g.cross(546, 244, 9); }
    g.say(on(s, .2), 320, 28, 'Here the box rule **breaks down**.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.4), 480, 92, '$(2,1)$ times $(2,1)$: the amount of $(3,2,1)$', {w: 270, tone: 'blue', size: 17.5});
    g.say(on(s, 8), 320, 295, 'The red factor should be two box numbers multiplied.', {w: 600, tone: 'red', size: 17.5});
    g.say(on(s, 12), 320, 350, 'But two box numbers with $2$ and $2\\alpha^2$ give $4\\alpha$ or $5\\alpha$ in the middle, never $11\\alpha$.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 19), 320, 406, 'There’s no minus here either. But the reason must be another one.', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 13 */ [22, 'What is left', (g, s) => {
    const Ks = Object.keys(TWICE).map(Number); g.line([[60, 262], [600, 262]], C.ink, 2.4); Ks.forEach((n, i) => { const [a, b] = TWICE[n], p = 100 * b / (a + b), h = 14 * p * go(s, 1 + i * .8, 2 + i * .8), x = 70 + i * 66; g.box(x, 262 - h, 50, h, ...HUES[4], 4, 2.6); g.fade(go(s, 1.6 + i * .8, 2 + i * .8), () => g.text(x + 25, 262 - 14 * p - 13, p.toFixed(1) + ' %', 17, C.red, 'center', 700)); g.text(x + 25, 279, n, 18, C.soft); }); { const i = Math.floor(s / 1.1) % 8, [a, b] = TWICE[i + 6], h = 14 * 100 * b / (a + b); g.glow(1, 66 + i * 66, 236 - h, 58, 52 + h, s); }
    g.say(on(s, .2), 320, 28, 'The hard amounts take a bigger and bigger share.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 2), 214, 92, 'red: shapes that can be built in **two or more** ways', {w: 320, tone: 'red', size: 17.5});
    g.say(on(s, 9), 320, 316, 'Below: how many boxes the new shape has.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 13), 320, 358, 'With $6$ boxes it’s $1$ of $78$. With $13$ boxes it’s $1132$ of $9276$.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 17.4), 320, 400, 'For $\\alpha=1$ a box rule always gives **one** way. So it can’t work here.', {w: 600, tone: 'red', size: 17.5});
  }],
  /* 14 */ [23, 'What is left', (g, s) => {
    const n1 = 404 + Math.floor(212 * go(s, 4, 10)), at = i => [43 + i % 37 * 15, 62 + Math.floor(i / 37) * 11.5]; span(629).forEach(i => { const [x, y] = at(i), wave = i >= 404 && i < n1; g.box(x, y, 13, 9.5, ...(i < 404 ? [C.teal, C.teal] : i >= 616 ? [C.red, C.red] : wave ? [C.gold, C.brown] : [C.sky, C.blue]), 2, 1.3); }); { const i = s < 10 ? Math.min(615, n1) : 616 + Math.floor(s * 2) % 13, [x, y] = at(i); g.halo(1, x + 6, y + 5, 11, s); }
    g.say(on(s, .2), 320, 28, 'December $2026$: a rule for **all** amounts built in one way?', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 2.4), 320, 282, '**Nikita Safonkin** announces a rule for shapes that come out once.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 8.6), 320, 326, '**Ryan Mickler** reports a proof tested by a computer, in Lean.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 13), 320, 370, 'Neither has a referee yet, and this site hasn’t checked them.', {w: 600, tone: 'red', size: 17.5});
    g.say(on(s, 17.6), 320, 406, 'Even then the red ones would stay open.', {w: 600, tone: 'bare', size: 17});
  }],
  /* 15 */ [18, 'Where it stands', (g, s) => {
    const Z = 26; [[ROW, 40, 'one row'], [RECT, 180, 'rectangle'], [UNI, 338, 'any + rectangle']].forEach(([T, x, t], i) => { diag(g, T[2][0], x, 84, Z, T[2][1], go(s, .6 + i, 1.6 + i)); g.text(x + T[2][0][0] * 13, 234, t, 17, C.deep); g.tick(x + T[2][0][0] * 13, 62, 9); }); g.disc(556, 146, 52, null, C.red, 3); g.text(556, 148, '?', 48, C.red, 'center', 700); g.text(556, 234, 'the rest', 17, C.red); { const a = s * 3, i = Math.floor(s / 1.8) % 4; ball(g, [556 + 64 * Math.cos(a), 146 + 64 * Math.sin(a)], 6, HUES[4]); g.halo(1, [92, 245, 390, 556][i], 146, i === 3 ? 30 : 16, s, i === 3 ? C.red : C.rust); }
    g.say(on(s, .2), 320, 28, 'Where it stands', {w: 560, tone: 'big', size: 21});
    g.say(on(s, 3), 230, 280, '**Solved:** three families, with a rule for each box', {w: 400, tone: 'green', size: 17.5});
    g.say(on(s, 7), 556, 284, '**Open**', {w: 150, tone: 'red', size: 17.5});
    g.say(on(s, 9), 320, 346, 'For shapes that can be built in two or more ways there’s no general proof that a minus sign never appears.', {w: 600, tone: 'gold', size: 18});
  }],
]};
});
