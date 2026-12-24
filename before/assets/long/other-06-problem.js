longFilms.add('other-06-problem', K => {
const {span, sum, permutations, C, go, mix, on, card, chip, years, HUES} = K;
/* ---- the score of a grid ---- */
const prod = a => a.reduce((x, y) => x * y, 1), rows = A => A.map(sum), cols = A => A[0].map((_, j) => sum(A.map(r => r[j]))), per = A => sum(permutations(span(A.length)).map(p => prod(p.map((j, i) => A[i][j])))), phi = A => prod(rows(A)) + prod(cols(A)) - per(A), fact = n => n ? n * fact(n - 1) : 1, least = n => fact(n) / n ** n, even = n => span(n).map(() => Array(n).fill(1 / n));
const START = [[.8, .4], [.2, .6]], EQUAL = [[.5, .3, .2], [.2, .5, .3], [.3, .2, .5]], TRY = [even(3), [[0, .5, .5], [.5, 0, .5], [.5, .5, 0]], [[.5, .5, .5], [.5, .5, .5], [0, 0, 0]]], blend = k => START.map(r => r.map(v => mix(v, .5, k)));
// Two darts: they fail only if both hit the same cell. The chance to win, worked out over all pairs of cells.
const covers = (hits, n) => new Set(hits.map(h => h[0])).size === n || new Set(hits.map(h => h[1])).size === n;
const win = A => { const n = A.length, cells = span(n * n).map(k => [Math.floor(k / n), k % n]); let t = 0; const go = (hits, p) => { if (hits.length === n) { if (covers(hits, n)) t += p; return; } cells.forEach(([i, j]) => go([...hits, [i, j]], p * A[i][j] / n)); }; go([], 1); return t; };
const THROWS = [[[0, 0], [1, 0], [2, 1]], [[0, 0], [0, 1], [1, 0]], [[0, 1], [2, 0], [1, 2]]], HARD = [3, 5, 10].map(n => [n, n * n, fact(n)]);
/* ---- drawing ---- */
const n2 = v => v.toFixed(2), n1 = v => v.toFixed(1), R = [C.sand, C.rust], B = [C.sky, C.blue], P = [C.lilac, C.plum], DRY = [C.mint, C.teal], thin = n => n.toLocaleString('en-GB').replace(/,/g, ' ');
const square = (g, A, x, y, z, o = {}) => A.forEach((r, i) => r.forEach((v, j) => g.fade(o.k ? o.k(i, j) : 1, () => card(g, x + (j + .5) * z, y + (i + .5) * z, z - 5, o.name ? o.name(v, i, j) : n1(v), ...[...(o.look?.(i, j) || DRY), C.ink].slice(0, 3), o.size ?? z * .28))));
const line = (g, y, words, v, k, colour, x = 420, to = 606) => g.fade(k, () => { g.text(x, y, words, 19, C.soft, 'left', 500); g.text(to, y, v, 23, colour, 'right', 700); });
const YEARS = ['1926', '1981', '1983', '2026'];
return {name: 'The Dittert conjecture: the problem', poster: 78, logic: {phi, per, rows, cols, START, EQUAL, TRY, least, win, THROWS, covers, HARD}, scenes: [
  /* 1 */ [20, 'A score for a grid', (g, s) => {
    const x = 50, y = 92, z = 116, hot = s > 7 && s < 13.6 ? (s < 10 ? 0 : 1) : -1; square(g, START, x, y, z, {k: (i, j) => go(s, .6 + (2 * i + j) * .4, 1 + (2 * i + j) * .4), look: i => i === hot && R});
    rows(START).forEach((v, i) => g.fade(go(s, 7.4 + i * 3, 7.9 + i * 3), () => { g.arrow([x + 2 * z + 4, y + (i + .5) * z], [x + 2 * z + 40, y + (i + .5) * z], C.rust, 4); g.text(x + 2 * z + 74, y + (i + .5) * z, n1(v), 28, C.brown); }));
    g.say(on(s, .3), 320, 38, 'Put numbers in a grid. Together they must make 2.', {w: 600, size: 20.5, tone: 'bare'});
    g.stack(s, [[2.6, 'This is a **matrix** $A$. The cell in row $i$ and column $j$ holds $a_{ij}\\ge0$.'], [7, 'Add up each row. The totals are $r_1=1.2$ and $r_2=0.8$.', {tone: 'gold'}], [13.5, 'Multiply them: $r_1r_2=' + n2(prod(rows(START))) + '$', {tone: 'gold'}]], {x: 516, top: 84, w: 226, gap: 16});
    g.say(on(s, 16.6), 166, 372, 'This is the **row product**.', {w: 280});
  }],
  /* 2 */ [18, 'A score for a grid', (g, s) => {
    const x = 50, y = 82, z = 104, hot = s > 1.4 && s < 6 ? (s < 3.6 ? 0 : 1) : -1; square(g, START, x, y, z, {look: (i, j) => j === hot && B});
    cols(START).forEach((v, j) => g.fade(go(s, 1.6 + j * 2.2, 2.1 + j * 2.2), () => { g.arrow([x + (j + .5) * z, y + 2 * z + 4], [x + (j + .5) * z, y + 2 * z + 40], C.blue, 4); g.text(x + (j + .5) * z, y + 2 * z + 66, n1(v), 28, C.blue); }));
    g.say(on(s, .3), 320, 36, 'Do the same with the columns.', {w: 600, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'The totals are $c_1=1$ and $c_2=1$.', {tone: 'blue'}], [6, 'The **column product** is $c_1c_2=' + prod(cols(START)) + '$.', {tone: 'blue'}], [9.4, 'Rows: $1.2\\times0.8=0.96$\nColumns: $1\\times1=1$'], [12.6, 'With the same sum, a product is biggest when all its numbers are **equal**.', {tone: 'green'}]], {x: 500, top: 72, w: 252, gap: 14});
  }],
  /* 3 */ [24, 'A score for a grid', (g, s) => {
    const x = 50, y = 82, z = 104, w = s < 2 ? -1 : s < 5.4 ? 0 : s < 9 ? 1 : -1; square(g, START, x, y, z, {look: (i, j) => (i + j) % 2 === w && P});
    g.fade(go(s, 2.6, 3.1), () => g.text(x + z, y + 2 * z + 34, '0.8 × 0.6 = 0.48', 22, C.plum)); g.fade(go(s, 6, 6.5), () => g.text(x + z, y + 2 * z + 70, '0.4 × 0.2 = 0.08', 22, C.plum));
    g.say(on(s, .3), 320, 36, 'Now pick one cell in every row and in every column.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'There are two ways. Multiply the picked cells, and add.', {until: 14}], [9, 'The sum is the **permanent**: $\\operatorname{per}A=' + n2(per(START)) + '$', {tone: 'blue'}], [14.5, '$\\displaystyle\\operatorname{per}A=\\sum_{\\sigma\\in S_n}\\prod_{i=1}^{n}a_{i\\sigma(i)}$ for any size $n$', {size: 18}], [17.6, '$\\sigma$ (sigma) is one way to pick: in row $i$ it takes column $\\sigma(i)$.', {tone: 'gold'}]], {x: 500, top: 72, w: 252, gap: 14});
  }],
  /* 4 */ [18, 'A score for a grid', (g, s) => {
    square(g, START, 60, 78, 90); g.say(on(s, .3), 320, 38, 'The three numbers make one score.', {w: 600, size: 20.5, tone: 'bare'});
    line(g, 104, 'row product', n2(prod(rows(START))), go(s, 1, 1.5), C.brown, 330); line(g, 146, '+ column product', n2(prod(cols(START))), go(s, 2, 2.5), C.blue, 330); line(g, 188, '− permanent', n2(per(START)), go(s, 3, 3.5), C.plum, 330);
    g.fade(go(s, 4, 4.5), () => { g.line([[330, 212], [606, 212]], C.ink, 2.4); g.text(330, 246, 'score', 23, C.ink, 'left'); g.text(606, 246, n2(phi(START)), 38, C.deep, 'right', 700); });
    g.say(on(s, 6), 320, 330, '$\\Phi(A)=\\displaystyle\\prod_{i}r_i+\\prod_{j}c_j-\\operatorname{per}A$', {w: 420, size: 22, tone: 'green'}); g.say(on(s, 8.6, 13), 320, 396, 'We say “phi of $A$”. The sign $\\prod$ means: multiply them all.', {w: 560, size: 18.5, tone: 'bare'});
    g.say(on(s, 13.6), 320, 396, '**Which grid gets the highest score?**', {w: 460, tone: 'gold', size: 20});
  }],
  /* 5 */ [23, 'Where it comes from', (g, s) => {
    years(g, on(s, .2), YEARS, 0); const x = 50, y = 84, z = 70; square(g, EQUAL, x, y, z, {k: (i, j) => go(s, 1 + (i * 3 + j) * .15, 1.4 + (i * 3 + j) * .15), size: 22});
    span(3).forEach(i => g.fade(go(s, 3.4, 4), () => { g.text(x + 3 * z + 20, y + (i + .5) * z, '1', 23, C.brown); g.text(x + (i + .5) * z, y + 3 * z + 20, '1', 23, C.blue); }));
    g.say(on(s, .3), 320, 38, 'The story starts with a question by **B. L. van der Waerden**.', {w: 610, size: 19.5, tone: 'bare'});
    g.stack(s, [[3.4, 'Take only grids where every row and column makes 1. How small can the permanent be?'], [10, 'The guess: $\\ \\operatorname{per}A\\ge\\dfrac{n!}{n^n}$', {tone: 'gold', size: 20}], [13.6, '$n!=1\\cdot2\\cdot3\\cdots n$. For $n=3$ this is $\\frac{6}{27}\\approx' + least(3).toFixed(3) + '$.', {tone: 'blue'}], [19, 'Our grid has $' + per(EQUAL).toFixed(3) + '$.', {tone: 'green'}]], {x: 474, top: 68, w: 300, gap: 12, bottom: 372});
  }],
  /* 6 */ [20, 'Where it comes from', (g, s) => {
    years(g, on(s, .2), YEARS, 1); const u = go(s, 3, 6), M = EQUAL.map(r => r.map(v => mix(v, 1 / 3, u))); square(g, M, 50, 84, 70, {size: 22, name: v => u > .99 ? '⅓' : n2(v), look: () => u > .99 && [C.gold, C.brown]}); g.fade(1, () => g.text(155, 318, 'permanent ' + per(M).toFixed(3), 21, C.plum));
    g.say(on(s, .3), 320, 38, 'In 1981 **G. P. Egorychev** and **D. I. Falikman** proved it.', {w: 610, size: 19.5, tone: 'bare'});
    g.stack(s, [[3, 'The smallest permanent belongs to the **even grid**, with $\\frac1n$ in every cell.', {tone: 'gold'}], [7.6, 'No other grid of this kind reaches it.'], [10.6, 'Here both products are 1, so $\\Phi=1+1-\\operatorname{per}A$.', {tone: 'blue'}], [14.5, 'The even grid has the best score, **if all totals are 1**.', {tone: 'green'}]], {x: 474, top: 66, w: 300, gap: 12, bottom: 374});
  }],
  /* 7 */ [21, 'Where it comes from', (g, s) => {
    years(g, on(s, .2), YEARS, 2); const A = [[.7, .5, .1], [.4, .3, .4], [.1, .3, .2]], x = 50, y = 92, z = 66, u = go(s, 4, 5); square(g, A, x, y, z, {size: 21, k: () => go(s, .6, 1.2)}); rows(A).forEach((v, i) => g.fade(u, () => g.text(x + 3 * z + 26, y + (i + .5) * z, n1(v), 23, C.brown))); cols(A).forEach((v, j) => g.fade(u, () => g.text(x + (j + .5) * z, y + 3 * z + 22, n1(v), 23, C.blue)));
    g.say(on(s, .3), 320, 38, 'But what if the totals may be **different**?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'In 1983 **Henry Minc** put this question on a list of open problems, as Conjecture 28.'], [7.4, 'E. T. H. Wang had passed it on. Minc believed, but wasn’t sure, that it came from **Eric Dittert**.', {tone: 'blue'}], [14.5, 'Today it is called the **Dittert conjecture**.', {tone: 'gold'}]], {x: 474, top: 70, w: 300, gap: 14, bottom: 374});
  }],
  /* 8 */ [23, 'A game of chance', (g, s) => {
    const x = 46, y = 84, z = 80, q = s < 9.6 ? 0 : s < 13.4 ? 1 : 2, a = [6, 9.6, 13.4][q], T = THROWS[q]; span(3).forEach(i => span(3).forEach(j => g.box(x + j * z + 2, y + i * z + 2, z - 4, z - 4, C.mint, C.teal, 8, 2)));
    if (s > 6) { const full = i => new Set(T.map(h => h[i])).size === 3; T.forEach(([i, j], m) => { const k = go(s, a + m * .5, a + .4 + m * .5); g.fade(k, () => { g.disc(x + (j + .5) * z, y + (i + .5) * z - (1 - k) * 60, 15, C.red, C.brown, 2.4); g.text(x + (j + .5) * z, y + (i + .5) * z - (1 - k) * 60, m + 1, 17, '#fff'); }); }); g.fade(go(s, a + 1.9, a + 2.3), () => g.text(x + 1.5 * z, y + 3 * z + 34, covers(T, 3) ? (full(0) && full(1) ? 'all rows and columns: win' : full(0) ? 'all rows hit: win' : 'all columns hit: win') : 'no win: row 3 and column 3 are empty', 19, covers(T, 3) ? C.deep : C.red)); }
    g.say(on(s, .3), 320, 38, 'The score also has a meaning in a game with darts.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'Throw $n$ darts at the grid. Each dart hits a cell with chance $\\dfrac{a_{ij}}{n}$.'], [6, 'You win if you hit **every row** or **every column**.', {tone: 'gold'}], [17, 'The chance to win is exactly $\\dfrac{n!}{n^n}\\,\\Phi(A)$.', {tone: 'green', size: 20}]], {x: 478, top: 84, w: 288, gap: 18});
  }],
  /* 9 */ [25, 'A game of chance', (g, s) => {
    const p = START.flat().map(v => v / 2), x = 76, y = 84, L = 280, at = [0, ...p.map((_, i) => sum(p.slice(0, i + 1)))]; span(4).forEach(i => span(4).forEach(j => { const k = go(s, 2 + (i + j) * .3, 2.5 + (i + j) * .3), bad = i === j; g.fade(k, () => g.box(x + at[j] * L + 1, y + at[i] * L + 1, p[j] * L - 2, p[i] * L - 2, bad && s > 7 ? C.blush : C.mint, bad && s > 7 ? C.red : C.teal, 3, bad && s > 7 ? 3 : 1.4)); }));
    p.forEach((v, i) => g.fade(go(s, 1, 1.6), () => { g.text(x + (at[i] + v / 2) * L, y + L + 18, v.toFixed(1), 18, C.soft); g.text(x - 22, y + (at[i] + v / 2) * L, v.toFixed(1), 18, C.soft); })); g.fade(go(s, 1, 1.6), () => g.text(x + L / 2, y + L + 46, 'first dart', 18, C.ink));
    g.say(on(s, .3), 320, 38, 'Check it with 2 darts. Every box is one way they can land.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[2, 'Its area is its chance. Both darts have chances 0.4, 0.2, 0.1 and 0.3.'], [7, 'You lose only if both darts hit the **same cell**: the red squares.', {tone: 'red'}], [12.5, 'Red area: $.4^2+.2^2+.1^2+.3^2=' + n2(sum(p.map(v => v * v))) + '$', {size: 18}], [16.5, 'So you win with chance $' + n2(win(START)) + '$. And $\\frac12\\,\\Phi(A)=\\frac12\\cdot' + n2(phi(START)) + '$ is the same!', {tone: 'green'}]], {x: 503, top: 70, w: 250, gap: 11});
  }],
  /* 10 */ [19, 'A game of chance', (g, s) => {
    const A = blend(go(s, 1.4, 6)), p = A.flat().map(v => v / 2), x = 76, y = 84, L = 280, at = [0, ...p.map((_, i) => sum(p.slice(0, i + 1)))]; span(4).forEach(i => span(4).forEach(j => { const bad = i === j; g.box(x + at[j] * L + 1, y + at[i] * L + 1, p[j] * L - 2, p[i] * L - 2, bad ? C.blush : C.mint, bad ? C.red : C.teal, 3, bad ? 3 : 1.4); }));
    g.fade(on(s, .6), () => g.text(x + L / 2, y + L + 30, 'chance to win: ' + win(A).toFixed(3), 22, C.deep));
    g.say(on(s, .3), 320, 38, 'Now slide all four cells to the same number.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'The red area shrinks. It is smallest when all squares are equal.', {tone: 'red'}], [7, 'Then the score is $\\Phi=' + n2(phi(even(2))) + '$.'], [10, 'For $2\\times2$ the even grid is the **only winner**.', {tone: 'green'}], [13.6, 'Is the same true for $3\\times3$, $4\\times4$, …?', {tone: 'gold'}]], {x: 503, top: 84, w: 250, gap: 14});
  }],
  /* 11 */ [22.5, 'The question', (g, s) => {
    g.say(on(s, .3), 320, 36, 'In bigger grids there is something to gain by being uneven.', {w: 620, size: 19.5, tone: 'bare'});
    TRY.forEach((A, q) => g.fade(go(s, 1 + q * 3.4, 1.5 + q * 3.4), () => { const x = 158 + q * 164, z = 42; square(g, A, x, 68, z, {size: 17, name: v => v ? (v < .4 ? '⅓' : '½') : '0', look: (i, j) => A[i][j] ? (q ? null : [C.gold, C.brown]) : [C.paper, C.red]}); const R = prod(rows(A)), Q = prod(cols(A)), p = per(A); [[R, C.brown], [Q, C.blue], [p, C.plum], [phi(A), C.deep]].forEach(([v, c], i) => g.fade(go(s, 2 + q * 3.4 + i * .4, 2.4 + q * 3.4 + i * .4), () => g.text(x + 63, 222 + i * 32 + (i > 2 ? 8 : 0), i < 2 ? v.toFixed(0) : v.toFixed(3), i > 2 ? 25 : 20, c, 'center', 700))); }));
    ['row product', 'column product', 'permanent', 'score'].forEach((t, i) => g.fade(go(s, 1.4, 1.9), () => g.text(20, 222 + i * 32 + (i > 2 ? 8 : 0), t, 17.5, C.soft, 'left', 500))); g.line([[20, 306], [610, 306]], C.line, 2);
    if (s > 9.6) g.glow(on(s, 9.6, 14), 502, 270, 104, 32, s, C.plum); if (s > 14) g.glow(on(s, 14, 18.4), 502, 206, 104, 32, s, C.rust);
    g.say(on(s, 9.6, 13.7), 320, 384, 'An empty row makes the permanent $0$. That saves $0.222$.', {w: 560, tone: 'blue'}); g.say(on(s, 14.2), 320, 384, 'But it costs the whole row product. The score is a **trade-off**, and we need the best deal of all.', {w: 580, tone: 'gold'});
  }],
  /* 12 */ [22, 'The question', (g, s) => {
    g.say(on(s, .3), 320, 40, 'The **Dittert conjecture**', {tone: 'big', size: 24, w: 560});
    g.say(on(s, 1.4), 320, 90, 'Let $A$ be an $n\\times n$ grid of numbers $a_{ij}\\ge0$ that sum to $n$. Then', {w: 600, size: 19.5, tone: 'bare'});
    g.say(on(s, 4.4), 320, 150, '$\\Phi(A)\\ \\le\\ 2-\\dfrac{n!}{n^n}$', {w: 420, size: 27, tone: 'green'});
    g.say(on(s, 7), 142, 288, '$1+1$: both products are at most 1.', {w: 230, to: [304, 198], bend: 12, tone: 'gold'}); g.say(on(s, 10.6), 486, 288, 'the permanent of the even grid', {w: 230, to: [398, 198], bend: -10, tone: 'blue'});
    g.say(on(s, 14), 320, 350, 'And only one grid gets this score: $a_{ij}=\\frac1n$ in **every** cell.', {w: 560, size: 20, tone: 'gold'});
    g.say(on(s, 17.6), 320, 402, 'For $n=3$ the best score would be $2-\\frac{6}{27}=\\frac{16}{9}\\approx' + phi(even(3)).toFixed(3) + '$.', {w: 560, size: 19, tone: 'bare'});
  }],
  /* 13 */ [18.5, 'Why it is hard', (g, s) => {
    g.say(on(s, .3), 320, 38, 'Every cell is a dial that you can turn.', {w: 600, size: 20.5, tone: 'bare'});
    HARD.forEach(([n, c, t], q) => g.fade(go(s, 1.2 + q * 2.4, 1.7 + q * 2.4), () => { const x = 112 + q * 208, z = 120 / n; span(n).forEach(i => span(n).forEach(j => { const X = x - 60 + (j + .5) * z, Y = 78 + (i + .5) * z, a = s * .7 + i * 1.3 + j * 2.1; g.disc(X, Y, z * .4, C.mint, C.teal, n > 5 ? 1 : 1.8); g.line([[X, Y], [X + Math.cos(a) * z * .3, Y + Math.sin(a) * z * .3]], C.rust, n > 5 ? 1.4 : 2.6); })); g.text(x, 222, c + ' dials', 21, C.deep); g.text(x, 254, thin(t) + ' products', n > 5 ? 19 : 20, C.plum); }));
    g.say(on(s, 9), 320, 310, 'The permanent adds $n!$ products. They all pull in different directions.', {w: 580, tone: 'blue'});
    g.say(on(s, 13), 320, 376, 'And $n$ isn’t fixed. A computer can’t test **every** size.', {w: 560, size: 19.5, tone: 'gold'});
  }],
  /* 14 */ [21, 'Why it is hard', (g, s) => {
    const X = u => 60 + u * 230, f1 = u => 240 - 122 * (1 - 4 * (u - .5) ** 2), f2 = u => 240 - 122 * (1 - .9 * u - .1 * u * u); [f1, f2].forEach((f, q) => { const dx = q * 296, k = go(s, 1.2 + q * 6, 3 + q * 6); g.fade(go(s, .8 + q * 6, 1.3 + q * 6), () => { g.line([[60 + dx, 70], [60 + dx, 248], [290 + dx, 248]], C.line, 3); g.text(175 + dx, 266, 'one number in the grid', 17, C.soft, 'center', 500); g.text(52 + dx, 266, '0', 18, C.ink); }); g.grow(span(41).map(i => [X(i / 40) + dx, f(i / 40)]), k, C.teal, 5); const top = q ? 0 : .5; g.halo(on(s, 3 + q * 6), X(top) + dx, f(top), 9, s); if (!q) g.grow([[X(.5) - 60, 118], [X(.5) + 60, 118]], go(s, 3.6, 4.4), C.rust, 4); else g.grow([[X(0) + dx, f(0)], [X(0) + dx + 100, f(0) + 122 * .9 * 100 / 230]], go(s, 9.6, 10.4), C.rust, 4); });
    g.say(on(s, .3), 320, 38, 'The real trouble is the **edge**: cells that are empty.', {w: 610, size: 20.5, tone: 'bare'});
    g.say(on(s, 3.6), 175, 328, 'A top in the middle is **flat**. That gives equations to solve.', {w: 270, tone: 'green'}); g.say(on(s, 9.6), 470, 328, 'A top at 0 can still be steep. The number just can’t go lower.', {w: 270, tone: 'red'});
    g.say(on(s, 15.5), 320, 404, 'So a grid with empty cells might be a hidden winner.', {w: 560, size: 19.5, tone: 'gold'});
  }],
  /* 15 */ [24, 'How far people came', (g, s) => {
    g.say(on(s, .3), 320, 36, 'Many people worked on it, one size at a time.', {w: 600, size: 20.5, tone: 'bare'});
    span(17).forEach(i => { const n = i + 2, a = n === 2 ? 1.6 : n === 3 ? 4 : n === 4 ? 12 : n === 16 ? 14.5 : n > 16 ? 14.5 : 0, old = n < 4, x = 38 + i * 35, lit = a && s > a; g.box(x - 15, 74, 30, 46, lit ? old ? C.mint : C.gold : C.paper, lit ? old ? C.teal : C.brown : C.line, 6, 2); g.text(x, 97, n === 18 ? '…' : n, 17, C.ink); }); g.text(320, 140, 'the size n of the grid', 17, C.soft, 'center', 500);
    g.say(on(s, 1.6), 112, 196, '$n=2$:\n**Richard Sinkhorn**', {w: 180, tone: 'green'}); g.say(on(s, 4), 112, 292, '$n=3$:\n**Suk-Geun Hwang**', {w: 180, tone: 'green'});
    g.say(on(s, 7), 420, 218, 'Hwang also proved for **every** size: a winner without empty cells must be the even grid.', {w: 360, tone: 'gold'});
    g.say(on(s, 12), 420, 316, '2026: $n=4$ by Li, Xiong and Yang, $n=16$ by Kafidov, and all $n\\ge17$ by Zhekai Pang', {w: 360, tone: 'blue'});
    g.say(on(s, 18), 320, 392, 'Still wanted: **one proof for all sizes**, empty cells included', {w: 580, size: 19.5});
  }],
  /* 16 */ [18, 'How far people came', (g, s) => {
    g.say(on(s, .2), 320, 36, 'The problem in one picture', {tone: 'big', size: 23, w: 500});
    const A = [[.7, 0, .3], [.2, .8, .1], [0, .3, .6]], u = go(s, 5, 6); square(g, A, 22, 86, 58, {size: 19, look: (i, j) => A[i][j] ? null : [C.paper, C.red], name: v => v || '0'}); g.text(109, 284, 'score ' + phi(A).toFixed(3), 21, C.ink); g.fade(u, () => { g.text(218, 173, '<', 40, C.rust); square(g, even(3), 242, 86, 58, {size: 23, name: () => '⅓', look: () => [C.gold, C.brown]}); g.text(329, 284, 'score ' + phi(even(3)).toFixed(3), 21, C.deep); });
    g.say(on(s, 1.6), 528, 120, '$\\Phi$: row product plus column product minus permanent', {w: 196, size: 18}); g.say(on(s, 6.4), 528, 236, 'Does the even grid **always** win?', {w: 196, size: 19, tone: 'gold'});
    g.say(on(s, 10), 320, 374, 'In 2026 Xinan Dai and four co-authors posted a proof for every size. **The next film shows the idea.**', {w: 580, size: 19, tone: 'green'});
  }]
]};
});
