longFilms.add('opac-011-partial', K => {
const {span, sum, go, mix, card, chip, permutations, HUES, C, on, dice, bars} = K;
const title = (g, s, w) => g.say(on(s, .2), 320, 28, w, {tone: 'big', size: 21, w: 610}), lap = (s, a, d) => s < a ? 0 : (s - a) / d % 1, ball = (g, p, r = 9, h = HUES[1]) => g.disc(p[0], p[1], r, ...h, 2.6), run = (g, a, b, k, r, h) => ball(g, [mix(a[0], b[0], k), mix(a[1], b[1], k)], r, h), bob = (s, d = 3) => .5 - .5 * Math.cos(s * 2 * Math.PI / d);
const pick1 = (L, s, d = 1.6) => L[Math.floor(s / d) % L.length], trail = (P, k) => { const n = P.length - 1, i = Math.min(n - 1, Math.floor(k * n)), t = k * n - i; return [mix(P[i][0], P[i + 1][0], t), mix(P[i][1], P[i + 1][1], t)]; };
const forced = w => w.map((a, i) => w.slice(i + 1).filter(b => b < a).map(b => b - 1)), falls = w => w.some((a, i) => w.some((b, j) => j > i && b < a && w.some((c, k) => k > j && c < b)));
const nested = w => { const R = forced(w).filter(r => r.length).sort((a, b) => a.length - b.length); return R.every((r, i) => !i || R[i - 1].every(c => r.includes(c))); };
const FOUR = permutations([1, 2, 3, 4]).filter(w => !falls(w)).sort((a, b) => nested(b) - nested(a)), STEP = [2, 3, 5, 1, 4], COLS = [0, 3, 1, 2, 4], ROWS = [2, 0, 1, 3, 4], FREE = [3, 4, 4, 5, 5], PAIR = [2, 1, 4, 3];
// Polynomials are lists, lowest power first. One row more: a new direction (q^a − q^ρ)/(q − 1) = q^ρ[a − ρ], or an old one, q^ρ.
const mul = (p, r) => { const o = Array(p.length + r.length - 1).fill(0); p.forEach((a, i) => r.forEach((b, j) => { o[i + j] += a * b; })); return o; }, add = (p, r) => span(Math.max(p.length, r.length)).map(i => (p[i] || 0) + (r[i] || 0)), num = k => Array(k).fill(1), pow = k => [...Array(k).fill(0), 1];
const RANKS = FREE.reduce((D, a) => span(6).map(r => add(mul(D[r], pow(r)), r && a >= r ? mul(D[r - 1], mul(pow(r - 1), num(a - r + 1))) : [0])), [[1], [0], [0], [0], [0], [0]]).map(p => { while (p.length > 1 && !p.at(-1)) p.pop(); return p; });
const fact = n => n ? mul(fact(n - 1), num(n)) : [1], binom = (n, k) => k ? binom(n - 1, k - 1) * n / k : 1, TOP = span(5).map(i => span(i + 2).reduce((p, j) => add(p, fact(2 * (i + 1) - j).map(v => v * (-1) ** j * binom(i + 1, j))), [0])), LAYERS = [fact(4), fact(3).map(v => -2 * v), fact(2)], CLEAR = [0, 0, 1, 1, 1, 0], SHORT = [0, 0, 0, 2, 1, 1];
// Rank 1 for k pairs: ((2q − 1)^k q^2k − 2q^2k + 1) / (q − 1)², highest power first. Dividing by q − 1 is taking running totals.
const totals = a => { let t = 0; return a.map(v => t += v); }, START = k => { const a = Array(3 * k + 1).fill(0); span(k + 1).forEach(j => { a[j] += binom(k, j) * 2 ** (k - j) * (-1) ** j; }); a[k] -= 2; a[3 * k] += 1; return a; }, LOWEST = k => totals(totals(START(k)).slice(0, -1)).slice(0, -1), ONES = span(5).map(i => LOWEST(i + 1)), RUNS = [START(5), totals(START(5)), totals(totals(START(5)))].map(a => a.slice(0, 7));
const CAT = span(14).reduce((o, i) => [...o, Math.round(o.at(-1) * 2 * (2 * i + 1) / (i + 2))], [1]).slice(1), STAIRS = span(14).map(i => i + 1).map(n => 2 ** (n + 1) - (n + 1) * n * (n - 1) / 6 - 2 * n - 1), minus = v => String(v).replace('-', '−'), thin = n => String(n).replace(/\B(?=(\d{3})+$)/g, ',');
const board = (g, w, x, y, z, k = 1, rows = span(w.length), cols = span(w.length), t = 0) => { const F = forced(w), n = w.length; span(n).forEach(r => span(n).forEach(c => { const u = mix(r, rows.indexOf(r), t), v = mix(c, cols.indexOf(c), t), zero = F[r].includes(c); g.box(x + v * z, y + u * z, z - 2, z - 2, ...(zero && k > .5 ? HUES[1] : [C.paper, C.line]), z > 20 ? 4 : 2, z > 20 ? 2 : 1.2); if (zero && z > 24) g.fade(k, () => g.text(x + v * z + z / 2 - 1, y + u * z + z / 2, 0, z * .5)); })); };
const crestOf = (a, x, z, top, t) => { const u = t * (a.length - 1), i = Math.min(a.length - 2, Math.floor(u)); return [x + (u + .43) * z, 262 - 176 * mix(a[i], a[i + 1], u - i) / top - 9]; };
const plusBars = (g, a, x, y, z, h, hue, k = () => 1, size = 17) => a.forEach((v, i) => { const t = Math.abs(v) * h * k(i); if (t > 1.6) g.box(x + i * z, v < 0 ? y : y - t, z - Math.max(2, z * .14), t, ...(v < 0 ? HUES[4] : hue), 3, z > 14 ? 2.2 : 1.2); if (size) g.fade(k(i), () => g.text(x + (i + .43) * z, v < 0 ? y + t + 12 : y - t - 12, minus(v), size, v < 0 ? C.red : C.ink)); });
return {name: 'Forced zeros: the partial solution', poster: 180, logic: {FOUR, STAIRFOUR: FOUR.filter(nested).length, STEP, COLS, ROWS, FREE, RANKS, TOP, LAYERS, CLEAR, SHORT, ONES, RUNS, CAT, STAIRS}, scenes: [
  /* 1 */ [24, 'What is settled', (g, s) => {
    FOUR.forEach((w, i) => { const x = 30 + (i % 7) * 85, y = 62 + Math.floor(i / 7) * 100, k = go(s, .6 + i * .35, 1.2 + i * .35), st = nested(w); g.fade(k, () => { board(g, w, x, y, 17, k); g.text(x + 34, y + 79, w.join(' '), 16, st ? C.deep : C.brown); }); }); { const n = Math.min(14, Math.floor((s - .6) / .35) + 1), i = s < 6 ? Math.max(0, n - 1) : s < 13 ? Math.floor(s / .7) % 13 : s < 19 ? 13 : Math.floor(s / .7) % 14; g.glow(1, 26 + (i % 7) * 85, 58 + Math.floor(i / 7) * 100, 74, 74, s, i === 13 ? C.red : C.rust); }
    g.say(on(s, .2), 320, 30, 'The $14$ orders of four numbers without three going down', {w: 600, tone: 'big', size: 21});
    g.say(on(s, 2.4), 320, 270, 'Gold squares must hold a zero. Count the grids of each rank.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 7), 320, 327, 'For $13$ of them the answer **never** has a minus sign. That is proved for every rank.', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 13.4), 320, 393, 'For $2\\,1\\,4\\,3$ it is proved at the highest rank, and also for its longer relatives $2\\,1\\,4\\,3\\,6\\,5\\dots$', {w: 600, tone: 'gold', size: 17.5});
  }],
  /* 2 */ [24, 'Staircases', (g, s) => {
    const t = go(s, 7, 10), x = 190, y = 72, z = 42; board(g, STEP, x, y, z, go(s, 1, 2), ROWS, COLS, t); const F = forced(STEP); span(5).forEach(c => g.text(x + mix(c, COLS.indexOf(c), t) * z + 20, y - 14, c + 1, 17, C.soft)); if (s < 7) { const i = Math.floor(s / 1.2) % 3; g.glow(1, x - 3, y + i * z - 3, 5 * z + 4, z + 4, s); } else if (s > 10.4) { const p = [[2, 0], [2, 1], [1, 1], [1, 3], [0, 3], [0, 5]].map(([a, b]) => [x + a * z - 1, y + b * z - 1]); g.grow(p, go(s, 10.4, 12.4), C.red, 6); if (s > 12.4) { const q = trail(p.slice(0, 5), bob(s, 4)); ball(g, q, 9, HUES[4]); g.halo(1, ...q, 14, s); } } g.text(108, 96, 'the order', 17, C.soft); g.text(108, 122, STEP.join(' '), 22, C.ink);
    g.say(on(s, .2), 320, 28, 'Why are those thirteen easy?', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 2), 519, 120, 'Look at the zeros in each row. One row’s zeros always lie inside another’s.', {w: 230, tone: 'blue', size: 17.5});
    g.say(on(s, 7.6), 515, 226, 'So you may swap rows and columns until a **staircase** appears.', {w: 230, tone: 'gold', size: 17.5});
    g.say(on(s, 13), 320, 330, 'Swapping rows or columns doesn’t change the rank.', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 17), 320, 386, 'This works for every order without three going down that also hides no $2\\,1\\,4\\,3$.', {w: 600, tone: 'gold', size: 17.5});
  }],
  /* 3 */ [27, 'Staircases', (g, s) => {
    const x = 40, y = 58, z = 42, n = Math.max(0, Math.min(5, Math.floor((s - 1.4) / 2.7) + 1)); span(5).forEach(r => { span(5).forEach(c => { const free = c >= 5 - FREE[r]; g.box(x + c * z, y + r * z, z - 2, z - 2, ...(free ? r < n ? HUES[2] : [C.paper, C.line] : HUES[1]), 4, 2); if (!free) g.text(x + c * z + 20, y + r * z + 21, 0, 21); else if (r < n) { const v = Math.floor(s * 3 + r * 2 + c * c * 1.7) % 5; g.text(x + c * z + 20, y + r * z + 21, r === n - 1 && s < 15 ? v : (r * 3 + c * 2 + r * c) % 5, 20, C.blue); } }); if (r < n) { g.text(330, y + r * z + 21, 'q' + '⁰¹²³⁴⁵'[FREE[r]] + ' − ' + (r ? 'q' + (r > 1 ? '⁰¹²³⁴⁵'[r] : '') : '1'), 23); g.arrow([400, y + r * z + 21], [474, y + r * z + 21], C.rust, 3); g.fade(go(s, 2.4 + r * 2.7, 3.2 + r * 2.7), () => num(FREE[r] - r).forEach((_, j) => { g.box(486 + j * 34, y + r * z + 5, 30, 30, ...HUES[0], 4, 2.2); g.text(501 + j * 34, y + r * z + 20, '+', 21, C.deep); })); } }); { const r = n && s < 15 ? n - 1 : Math.floor(s / .9) % 5; g.glow(1, x + (5 - FREE[r]) * z - 3, y + r * z - 3, FREE[r] * z + 4, z + 4, s); }
    g.say(on(s, .2), 320, 28, 'Fill the staircase row by row. Start where there is least room.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 2.4), 320, 306, '$q^3$ ways to fill the first row. But a new row must not be made from the rows above. So subtract $1$, $q$, $q^2$, …', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 14.6), 320, 363, 'Take out $q-1$ and some $q$’s: **only pluses** stay.', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 20), 320, 405, 'Multiply five sums with only pluses. No minus can appear!', {w: 600, tone: 'gold', size: 17.5});
  }],
  /* 4 */ [25, 'Staircases', (g, s) => {
    const X = i => 60 + i * 72, Y = r => 262 - r * 40, P = [[0, 1, 2, 2, 3, 3], [0, 1, 1, 2, 3, 4], [0, 0, 1, 2, 3, 4], [0, 1, 2, 3, 3, 4], [0, 1, 1, 2, 2, 3]]; span(6).forEach(i => span(i + 1).forEach(r => { if (i < 5) { g.line([[X(i), Y(r)], [X(i + 1), Y(r)]], C.line, 2.4); if (FREE[i] > r) g.line([[X(i), Y(r)], [X(i + 1), Y(r + 1)]], C.line, 2.4); } })); const j = Math.floor(s / 3.2) % 5, k = Math.min(1, s % 3.2 / 2.6), p = P[j].map((r, i) => [X(i), Y(r)]); g.grow(p, k, C.rust, 6); span(6).forEach(i => span(i + 1).forEach(r => g.disc(X(i), Y(r), 8, ...HUES[r % 4], 2.4))); ball(g, trail(p, k), 9, HUES[4]); g.halo(1, ...trail(p, k), 14, s); span(6).forEach(r => g.text(26, Y(r), r, 16, C.soft)); const R = RANKS[P[j][5]], top = Math.max(...R), z = Math.min(20, 178 / R.length); g.text(538, 78, 'rank ' + P[j][5], 19, C.brown); plusBars(g, R, 450, 240, z, 136 / top, HUES[0], () => 1, 0); g.text(538, 258, 'the numbers in front', 16, C.soft);
    g.say(on(s, .2), 320, 28, 'At lower ranks a row may also bring nothing new.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 2.6), 320, 304, 'Up: the row brings a new direction. Level: it doesn’t. Both steps count with pluses only.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 11), 320, 360, 'Each path is a product of pluses, and you add up the paths.', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 17), 320, 404, '**James Haglund** proved this for all staircases in 1998.', {w: 600, tone: 'gold', size: 17.5});
  }],
  /* 5 */ [23, 'The pairs', (g, s) => {
    const x = 60, y = 78, z = 46; board(g, PAIR, x, y, z, go(s, .6, 1.4)); [[0, 1], [2, 3]].forEach(([r], j) => { const t = go(s, 4 + j * 1.4, 5.4 + j * 1.4), yy = mix(y + r * z, 110 + j * 74, t), xx = mix(x, 356, t); g.fade(t, () => span(4).forEach(c => { const zero = c === r; g.box(xx + c * z, yy, z - 2, z - 2, ...(zero ? HUES[1] : HUES[2]), 4, 2.4); if (zero) g.text(xx + c * z + 22, yy + 23, 0, 22); })); }); if (s > 8) { const j = Math.floor(s / 1.6) % 2; g.glow(1, 356 + (j ? 2 : 0) * z - 2, 106, z + 2, 126, s, C.red); g.text(356 + (j ? 2.5 : .5) * z, 90, j ? 'only the lower has 0' : 'only the upper has 0', 16, C.red); } else g.glow(1, x - 3, y + (s < 5 ? 0 : 2) * z - 3, 4 * z + 4, z + 4, s);
    g.say(on(s, .2), 320, 28, 'Now $2\\,1\\,4\\,3$. Here the trick breaks.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 3), 176, 292, 'Rows $1$ and $3$ have one zero each.', {w: 300, tone: 'blue', size: 17.5});
    g.say(on(s, 8), 488, 286, 'But in **different** columns. Neither fits inside the other: no staircase.', {w: 250, tone: 'red', size: 17.5});
    g.say(on(s, 14), 320, 354, 'Fill one row. The room for the other depends on **what** you wrote.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 18.6), 320, 400, 'So the count doesn’t split into a simple product.', {w: 600, tone: 'red', size: 17.5});
  }],
  /* 6 */ [26, 'The pairs', (g, s) => {
    const x = 76, z = 56, y = 232, h = 17, n = s < 4 ? 0 : s < 9 ? 1 : 2, base = i => LAYERS[0][i], take = i => -(LAYERS[1][i] || 0), back = i => LAYERS[2][i] || 0; span(7).forEach(i => { const a = base(i), t = go(s, 4 + i * .3, 5 + i * .3) * take(i), b = go(s, 9.4 + i * .4, 10.4 + i * .4) * back(i), v = a - t + b; g.box(x + i * z, y - a * h * go(s, .5, 1.6), 44, a * h * go(s, .5, 1.6), C.paper, C.line, 3, 2); if (v > .02) g.box(x + i * z, y - v * h * go(s, .5, 1.6), 44, v * h * go(s, .5, 1.6), ...HUES[0], 3, 2.4); if (v < -.02) g.box(x + i * z, y, 44, -v * h, ...HUES[4], 3, 2.4); if (s > 4 && take(i)) g.fade(go(s, 4, 4.6), () => g.text(x + i * z + 22, 268, '−' + take(i), 18, C.red)); if (back(i)) g.fade(go(s, 9.4, 10), () => g.text(x + i * z + 22, 290, '+' + back(i), 18, C.blue)); g.fade(go(s, 13, 14), () => g.text(x + i * z + 22, y - Math.max(0, v) * h - 13, Math.round(v), 19, C.deep, 'center', 700)); }); g.line([[60, y], [476, y]], C.ink, 2.6); { const i = Math.floor(s / .7) % (n === 0 ? 7 : n === 1 ? 4 : s < 14 ? 2 : 7); g.glow(1, x + i * z - 4, 96, 52, n ? 204 : 146, s, n === 1 ? C.red : C.rust); }
    g.say(on(s, .2), 320, 28, 'Another way: count too many, then take away', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.6), 556, 98, 'all grids without forced zeros', {w: 150, tone: 'green', size: 17});
    g.say(on(s, 4.4), 556, 187, 'minus those that break a rule', {w: 150, tone: 'red', size: 17});
    g.say(on(s, 9.4), 559, 276, 'plus those that were taken away twice', {w: 150, tone: 'blue', size: 17});
    g.say(on(s, 14), 242, 336, '$1,4,5,3,1$ remain (at $q^2$ to $q^6$). This time the plus wins.', {w: 480, tone: 'gold', size: 17.5});
    g.say(on(s, 19), 320, 392, 'But it is a **subtraction**. Who says that it never goes below zero, for any number of pairs?', {w: 600, tone: 'red', size: 17.5});
  }],
  /* 7 */ [25, 'The pairs', (g, s) => {
    const n = Math.max(1, Math.min(5, Math.floor((s - .6) / 2.2) + 1)), i = s < 12 ? n - 1 : Math.floor(s / 2) % 5, a = TOP[i], top = Math.max(...a), z = Math.min(56, 560 / a.length), x = 320 - a.length * z / 2; plusBars(g, a, x, 262, z, 176 / top, HUES[i % 4 === 1 ? 2 : 0], j => go(s < 12 ? s - .6 - i * 2.2 : 1.5, j * .02, .5 + j * .02), a.length < 18 ? 16 : 0); g.box(20, 263, 600, 26, C.sky, null, 0); g.line(span(61).map(j => [20 + j * 10, 264 + 2.4 * Math.sin(j * .9 + s * 3)]), C.blue, 3); span(5).forEach(j => { g.fade(j < n ? 1 : .3, () => chip(g, 210 + j * 55, 309, 14, j + 1, ...(j === i ? HUES[1] : [C.paper, C.line]))); }); g.text(122, 309, 'pairs', 18, C.soft); g.halo(1, 210 + i * 55, 309, 15, s); ball(g, crestOf(a, x, z, top, bob(s, 4)), 8, HUES[4]);
    g.say(on(s, .2), 320, 28, 'It never does. That is **OPAC-012**, now proved.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 13), 320, 341, 'For any number of pairs, all the bars stay above the water.', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 16.4), 320, 394, 'A preprint of September $2026$: AI systems, directed by David Anderson. **Lean** has checked a proof.', {w: 612, tone: 'gold', size: 17});
  }],
  /* 8 */ [23, 'The pairs', (g, s) => {
    const x = 80, z = 74, y = 262, h = 42; span(6).forEach(i => { const a = CLEAR[i] * go(s, .8 + i * .2, 1.6 + i * .2), b = SHORT[i] * go(s, 6 + i * .3, 7 + i * .3); if (a) { g.box(x + i * z, y - a * h, 58, a * h, ...HUES[1], 4, 2.6); g.text(x + i * z + 29, y - a * h / 2, '+', 22, C.brown); } if (b) span(SHORT[i]).forEach(j => { const yy = mix(60, y - (CLEAR[i] + j + 1) * h, go(s, 6 + i * .3 + j * .2, 7 + i * .3 + j * .2)); g.box(x + i * z, yy, 58, h, ...HUES[2], 4, 2.6); g.text(x + i * z + 29, yy + h / 2, '+', 22, C.blue); }); g.text(x + i * z + 29, y + 17, i ? 'q' + '⁰¹²³⁴⁵'[i] : '1', 18, C.soft); }); g.line([[60, y + 1], [540, y + 1]], C.ink, 2.6); { const i = 2 + Math.floor(s / .9) % 4, t = CLEAR[i] + SHORT[i]; g.glow(1, x + i * z - 4, s < 7 ? y - h * CLEAR[i] - 3 : y - t * h - 3, 66, (s < 7 ? CLEAR[i] : t) * h + 6, s); }
    g.say(on(s, .2), 320, 28, 'The idea: write the subtraction as **two piles of pluses**.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 2), 146, 110, 'gold: one clear product, $q^2\\,(1+q+q^2)$', {w: 210, tone: 'gold', size: 17.5});
    g.say(on(s, 6.6), 536, 90, 'blue: a short list of extras', {w: 190, tone: 'blue', size: 17.5});
    g.say(on(s, 12), 320, 326, 'Together: $q^2+3q^3+2q^4+q^5$. Times $1+q$ it gives $1,4,5,3,1$ again.', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 16.6), 320, 384, 'The hard part was to show that the extras are never negative, however many pairs there are.', {w: 600, tone: 'gold', size: 17.5});
  }],
  /* 9 */ [25, 'A surprise at rank one', (g, s) => {
    const i = Math.min(4, Math.floor(s / 3.2)), a = ONES[i].slice(0, 9), top = Math.max(...a), h = 104 / top; plusBars(g, a, 80, 206, 54, h, HUES[0], j => go(s - i * 3.2, .1 + j * .08, .8 + j * .08), 19); g.line([[60, 206], [580, 206]], C.ink, 2.6); span(5).forEach(j => chip(g, 210 + j * 55, 300, 16, j + 1, ...(j === i ? HUES[1] : [C.paper, C.line]))); g.text(122, 300, 'pairs', 18, C.soft); g.halo(1, 210 + i * 55, 300, 18, s); if (i === 4 && s > 14) g.glow(1, 80 + 54 - 5, 200, 56, 96, s, C.red); else { const j = Math.floor(s / .6) % Math.min(9, a.length); g.glow(1, 80 + j * 54 - 3, 206 - a[j] * h - 24, 52, a[j] * h + 26, s); }
    g.say(on(s, .2), 320, 28, 'The other end: only grids of rank $1$', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 2), 320, 64, 'the numbers in front, highest power of $q$ first', {w: 560, tone: 'bare', size: 16.5});
    g.say(on(s, 14.4), 420, 254, 'Five pairs: there is a $-16$!', {w: 300, tone: 'red', size: 18});
    g.say(on(s, 17), 320, 337, 'So for $2\\,1\\,4\\,3\\,6\\,5\\,8\\,7\\,10\\,9$ a minus does appear, at rank $1$.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 20.4), 320, 392, 'The $2017$ paper guessed “never a minus” only for the **highest** rank. The web list said “every rank”. That is too much.', {w: 600, tone: 'blue', size: 17});
  }],
  /* 10 */ [27, 'A surprise at rank one', (g, s) => {
    const names = ['(2q − 1)⁵ − 2', 'running total', 'running total again'], x = 186, z = 62; RUNS.forEach((a, r) => { const y = 78 + r * 63, k = go(s, 1 + r * 6, 2 + r * 6); g.fade(k, () => g.text(94, y, names[r], 15.5, C.soft)); a.forEach((v, i) => { const t = go(s, 1.4 + r * 6 + i * .6, 2 + r * 6 + i * .6); g.fade(t, () => { g.box(x + i * z - 25, y - 21, 50, 42, ...(v < 0 ? HUES[4] : r === 2 ? HUES[0] : [C.paper, C.line]), 6, 2.4); g.text(x + i * z, y + 1, minus(v), 20, v < 0 ? C.red : C.ink); }); if (r && t > 0 && i) g.fade(t, () => { g.arrow([x + i * z, y - 41], [x + i * z, y - 23], C.line, 2.4); }); }); }); { const r = Math.min(2, Math.max(0, Math.floor((s - 1) / 6))), i = s < 19 ? Math.max(0, Math.min(6, Math.floor((s - 1.4 - r * 6) / .6))) : 1, y = 78 + r * 63; g.glow(1, x + i * z - 27, y - 23, 54, 46, s, RUNS[r][i] < 0 ? C.red : C.rust); if (r && i && s < 19) ball(g, [x + i * z - 31, y], 6, HUES[1]); }
    g.say(on(s, .2), 320, 28, 'You can check that minus yourself.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 2.4), 320, 258, 'A rank $1$ grid is a times table: a column times a row. In each pair one place must give $0$: $2q-1$ ways.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 9), 320, 325, 'Divide by $q-1$: that means running totals. $32$, then $32-80=-48$, and so on.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 19), 320, 391, 'Again: $32$, then $32-48=-16$. There it is. A calculation made for this site.', {w: 600, tone: 'red', size: 17.5});
  }],
  /* 11 */ [23, 'What is left', (g, s) => {
    const n = Math.min(16796, Math.floor(go(s, .6, 7) * 16796)), W = 172, z = 3.3, x0 = 34, y0 = 60; g.box(x0 - 4, y0 - 4, W * z + 8, 98 * 2.2 + 8, C.paper, C.line, 4, 2); const rows = Math.floor(n / W); if (rows) g.box(x0, y0, W * z, rows * 2.2, C.mint, null, 0); for (let r = 0; r <= rows && r < 98; r += 1) g.line([[x0, y0 + r * 2.2], [x0 + (r < rows ? W : n % W) * z, y0 + r * 2.2]], '#a9cfc4', .8); if (s > 8) { const r = dice(11); const P = span(9).map(() => [x0 + r() * W * z, y0 + 8 + r() * 200]); P.forEach((p, i) => g.fade(go(s, 8 + i * .3, 8.6 + i * .3), () => g.disc(...p, 5, C.red, '#fff', 1.6))); const i = Math.floor(s / .8) % 9; g.halo(1, ...P[i], 11, s, C.red); } else if (rows < 98) ball(g, [x0 + n % W * z, y0 + rows * 2.2], 7, HUES[1]);
    g.say(on(s, .2), 320, 30, 'All $16\\,796$ such orders of ten numbers, at rank $1$', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 9), 320, 306, 'Only $9$ have a minus. With fewer than ten numbers none has.', {w: 600, tone: 'red', size: 17.5});
    g.say(on(s, 14), 320, 354, 'So the question now is the guess of the paper: the **highest** rank.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 18), 320, 402, 'There, no one has ever seen a minus.', {w: 600, tone: 'blue', size: 17.5});
  }],
  /* 12 */ [25, 'What is left', (g, s) => {
    const x = 52, z = 40.6, y = 262; span(14).forEach(i => { const k = go(s, .8 + i * .4, 1.8 + i * .4), p = STAIRS[i] / CAT[i], H = 190 * k; g.box(x + i * z, y - H, 32, H, ...HUES[4], 4, 2); g.box(x + i * z, y - H * p, 32, H * p, ...HUES[0], 4, 2); g.text(x + i * z + 16, y + 16, i + 1, 17, C.soft); }); { const i = s < 7 ? Math.min(13, Math.max(0, Math.floor((s - .8) / .4))) : [13, 9, 6, 13, 4][Math.floor(s / 1.8) % 5], p = STAIRS[i] / CAT[i]; g.glow(1, x + i * z - 2, y - 192, 36, 194, s); g.text(320, 56, i + 1 + ' numbers: ' + thin(STAIRS[i]) + ' of ' + thin(CAT[i]) + ' are staircases', 18, C.brown, 'center', 700); }
    g.say(on(s, .2), 320, 28, 'How many orders are proved?', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 3), 166, 300, 'green: staircases, **proved**', {w: 280, tone: 'green', size: 17});
    g.say(on(s, 6), 470, 300, 'red: a $2\\,1\\,4\\,3$ is hidden inside', {w: 300, tone: 'red', size: 17});
    g.say(on(s, 10), 320, 343, 'With $14$ numbers only about one in $83$ is a staircase.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 15), 320, 393, 'In red, only the pure pairs are proved. Computers have tested all orders up to $14$ numbers. **Open.**', {w: 600, tone: 'blue', size: 17.5});
  }],
  /* 13 */ [24, 'What is left', (g, s) => {
    const w = [[2, 1, 4, 3], [2, 4, 1, 3, 6, 5], [3, 1, 2, 6, 4, 5], [2, 1, 4, 5, 3]][Math.floor(s / 4) % 4], z = 160 / w.length, x = 64, y = 66; board(g, w, x, y, z); g.text(144, y + 180, w.join(' '), 19, C.ink); const F = forced(w), rs = span(w.length).filter(r => F[r].length), i = Math.floor(s / 1) % rs.length; g.glow(1, x - 3, y + rs[i] * z - 3, 162, z + 4, s); const T = [[4, 1], [-2, 3], [1, 2]]; span(5).forEach(j => { const up = j % 2 === 0, h = [88, 58, 50, 30, 14][j], k = go(s, 1 + j * .8, 2 + j * .8), xx = 330 + j * 54; g.box(xx, up ? 172 - h * k : 172, 42, h * k, ...HUES[up ? 0 : 4], 4, 2.4); g.fade(k, () => g.text(xx + 21, up ? 172 - h - 13 : 172 + h + 13, up ? '+' : '−', 22, up ? C.deep : C.red, 'center', 700)); }); g.line([[316, 172], [610, 172]], C.ink, 2.6); ball(g, [mix(340, 590, lap(s, 0, 4)), 172], 7, HUES[1]);
    g.say(on(s, .2), 320, 28, 'Why don’t the proofs reach further?', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 3), 144, 298, 'No staircase: the row trick fails.', {w: 250, tone: 'red', size: 17.5});
    g.say(on(s, 7), 466, 298, 'You must add and take away by turns.', {w: 300, tone: 'blue', size: 17.5});
    g.say(on(s, 11.6), 320, 356, 'For the pure pairs there is one short formula to work with.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 17), 320, 403, 'The best proof would **count** something. No one has found it yet.', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 14 */ [21, 'What is left', (g, s) => {
    board(g, STEP, 56, 74, 26, 1, ROWS, COLS, 1); board(g, [2, 1, 4, 3, 6, 5], 256, 74, 22); board(g, [2, 4, 1, 3, 6, 5], 456, 74, 22); g.text(120, 230, 'staircases', 18, C.deep); g.text(321, 230, 'pure pairs', 18, C.deep); g.text(521, 230, 'all others', 18, C.red); { const i = Math.floor(s / 1.6) % 3; g.glow(1, 50 + i * 200, 68, 142, 142, s, i === 2 ? C.red : C.rust); ball(g, [mix(56, 186, lap(s, 0, 1.6)) + i * 200, 206], 6, HUES[i === 2 ? 4 : 1]); } g.tick(120, 254, 9); g.tick(321, 254, 9); g.text(521, 254, '?', 28, C.red, 'center', 700);
    g.say(on(s, .2), 320, 34, 'Where it stands', {w: 560, tone: 'big', size: 21});
    g.say(on(s, 2), 120, 302, '**Solved** for every rank', {w: 190, tone: 'green', size: 17.5});
    g.say(on(s, 5), 321, 302, '**Solved** at the highest rank', {w: 190, tone: 'green', size: 17.5});
    g.say(on(s, 8), 521, 302, '**Open** at the highest rank', {w: 190, tone: 'red', size: 17.5});
    g.say(on(s, 12), 320, 376, 'At rank $1$ a minus can appear, from ten numbers on. At the highest rank the guess still stands.', {w: 600, tone: 'gold', size: 18});
  }],
]};
});
