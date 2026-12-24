longFilms.add('other-07-problem', K => {
const {span, sum, mod, dice, C, go, mix, on, spot, years, card, chip} = K;
/* ---- squares ---- */
const clock = n => span(n).map(i => span(n).map(j => (i + j) % n)), KLEIN = span(4).map(i => span(4).map(j => i ^ j)), MIXED = [[0, 1, 2, 3, 4], [1, 0, 3, 4, 2], [2, 3, 4, 0, 1], [3, 4, 1, 2, 0], [4, 2, 0, 1, 3]];
const good = (L, p) => [p.map(c => c[0]), p.map(c => c[1]), p.map(([i, j]) => L[i][j])].every(a => new Set(a).size === p.length);
const full = L => { const n = L.length, all = []; const step = (i, p) => { if (i === n) { all.push(p); return; } for (let j = 0; j < n; j++) if (good(L, [...p, [i, j]])) step(i + 1, [...p, [i, j]]); }; step(0, []); return all; };
const THREE = clock(3), DIAG = [[0, 0], [1, 1], [2, 2]], BAD = [[0, 0], [1, 2], [2, 1]], FOUR = clock(4), NEAR = [[0, 0], [1, 1], [2, 3]], KBEST = full(KLEIN)[0], COUNTS = [3, 4, 5].map(n => full(clock(n)).length), KCOUNT = full(KLEIN).length, BEST5 = span(5).map(i => [i, i]), MBEST = full(MIXED)[0];
// Two 3 × 3 squares with different symbols, set into the clock with 2 hours: 6 symbols, and no full choice.
const INNER = [[[0, 1, 2], [1, 2, 0], [2, 0, 1]], [[0, 2, 1], [2, 1, 0], [1, 0, 2]]], HIDDEN = span(6).map(i => span(6).map(j => { const h = ((i / 3 | 0) + (j / 3 | 0)) % 2; return 3 * h + INNER[(i / 3 | 0) ^ h][i % 3][j % 3]; })), HCOUNT = full(HIDDEN).length;
// Going down the rows and always taking a cell that still fits, until nothing fits.
const greedy = (L, seed) => { const r = dice(seed), p = []; for (let i = 0; i < L.length; i++) { const free = span(L.length).filter(j => good(L, [...p, [i, j]])); if (free.length) p.push([i, free[Math.floor(r() * free.length)]]); } return p; }, SEVEN = clock(7), STUCK = (() => { for (let q = 1; ; q++) { const p = greedy(SEVEN, q); if (p.length === 5 && p[4][0] === 4) return p; } })();
const TESTED = [[2, 1, 1], [3, 1, 0], [4, 4, 3], [5, 56, 0], [6, 9408, 2100]], REDUCED = [[4, '4'], [5, '56'], [6, '9 408'], [7, '16 942 080'], [8, '535 281 401 856']];
/* ---- drawing ---- */
const HUE = [[C.sand, C.rust], [C.sky, C.blue], [C.mint, C.teal], [C.lilac, C.plum], [C.blush, C.red], ['#e9efc9', '#7a8a2a'], ['#e3e6ea', '#546675']], ABC = v => 'ABCDEFG'[v];
const square = (g, L, x, y, z, {k = () => 1, name = v => v + 1, lit = [], show = () => 1, dim = 0, s = 0} = {}) => { L.forEach((r, i) => r.forEach((v, j) => g.fade(k(i, j), () => { const q = lit.findIndex(c => c[0] === i && c[1] === j), a = q < 0 ? 0 : show(q); g.fade(q < 0 || a < .5 ? 1 - dim : 1, () => card(g, x + (j + .5) * z, y + (i + .5) * z, z - 4, name(v), ...HUE[v], C.ink)); if (a > 0) g.fade(a, () => g.disc(x + (j + .5) * z, y + (i + .5) * z, z * .4, null, C.ink, Math.max(3, z / 14))); }))); };
return {name: 'Choosing cells in a Latin square: the problem', poster: 55, logic: {THREE, DIAG, BAD, FOUR, NEAR, KLEIN, KBEST, KCOUNT, COUNTS, MIXED, MBEST, HIDDEN, HCOUNT, SEVEN, STUCK, TESTED, REDUCED, good}, scenes: [
  /* 1 */ [20, 'Latin squares', (g, s) => {
    const z = 62; square(g, MIXED, 44, 76, z, {k: (i, j) => go(s, 1 + (i * 5 + j) * .16, 1.4 + (i * 5 + j) * .16)}); const r = Math.floor((s - 6.5) / .7); if (r >= 0 && r < 10) r < 5 ? g.glow(1, 46, 78 + r * z, 5 * z - 4, z - 4, s) : g.glow(1, 46 + (r - 5) * z, 78, z - 4, 5 * z - 4, s);
    g.say(on(s, .3), 320, 36, 'This is a Latin square of order $n=5$.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.5, 'It has $n$ rows, $n$ columns and $n$ different symbols.', {tone: 'blue'}], [6.5, 'Every row holds each symbol exactly once. Every column too.', {tone: 'green'}], [12.5, 'It is like a sudoku, but without the small boxes inside.']], {x: 512, top: 88, w: 236, gap: 16});
  }],
  /* 2 */ [22, 'Latin squares', (g, s) => {
    const z = 76, x0 = 56, y0 = 84; span(4).forEach(i => span(4).forEach(j => { g.box(x0 + j * z + 1, y0 + i * z + 1, z - 2, z - 2, ['#f3ead6', '#ece4cf', '#e6ddc4', '#dfd5b8'][j], null, 3); })); square(g, KLEIN, x0 + 0, y0, z, {k: (i, j) => go(s, 5.5 + (i + j) * .35, 6 + (i + j) * .35), name: ABC}); g.fade(go(s, 1.6, 2.1), () => { g.arrow([x0, 74], [x0 + 4 * z, 74], C.soft, 3); g.arrow([x0 - 12, y0], [x0 - 12, y0 + 4 * z], C.soft, 3); });
    g.say(on(s, .3), 320, 36, 'What are they good for? Fair tests, for example on a field.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[1.6, 'The soil may change from left to right, and from top to bottom.'], [5.5, 'Test four kinds of wheat $A, B, C, D$ in a Latin square. Each kind meets every row and every column.', {tone: 'green'}], [12, '**Ronald Fisher** planned farm experiments like this.', {tone: 'gold'}], [16, 'Long before, in 1782, **Leonhard Euler** studied such squares.', {tone: 'blue'}]], {x: 516, top: 72, w: 230, gap: 12});
  }],
  /* 3 */ [24, 'Choose without repeats', (g, s) => {
    const z = 92, bad = s > 14.5; square(g, THREE, 60, 86, z, {lit: bad ? BAD : DIAG, show: q => bad ? go(s, 14.8 + q * .7, 15.2 + q * .7) : go(s, 2 + q * .9, 2.5 + q * .9)}); const list = bad ? BAD : DIAG; g.fade(bad ? go(s, 17, 17.5) : go(s, 5, 5.5), () => { list.forEach(([i, j], q) => card(g, 140 + q * 58, 392, 44, THREE[i][j] + 1, ...HUE[THREE[i][j]], C.ink)); bad ? g.cross(318, 392, 11) : g.tick(318, 392, 12); });
    g.say(on(s, .3), 320, 36, 'Now play a game: choose cells without any repeat.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'No two chosen cells may share a **row**, a **column** or a **symbol**.', {tone: 'blue'}], [6.5, 'Here you get $1, 3, 2$: one cell in every row. This is called a **full transversal**.', {tone: 'green'}], [14.5, 'These three cells don’t work. The symbol 1 comes three times.', {tone: 'red'}]], {x: 512, top: 86, w: 238, gap: 16});
  }],
  /* 4 */ [23, 'Choose without repeats', (g, s) => {
    const z = 44; square(g, KLEIN, 28, 96, z, {lit: KBEST, show: q => go(s, 2 + q * .6, 2.4 + q * .6)}); square(g, FOUR, 222, 96, z, {lit: NEAR, show: q => go(s, 11.5 + q * .6, 12 + q * .6)}); g.fade(go(s, 4.6, 5.1), () => { g.text(116, 300, KCOUNT + ' full choices', 19, C.deep); g.tick(116, 334, 13); }); g.fade(go(s, 7.5, 8), () => { g.text(310, 300, 'no full choice', 19, C.red); }); g.fade(go(s, 13.4, 14), () => g.text(310, 332, 'but 3 cells work', 19, C.deep));
    g.say(on(s, .3), 320, 36, 'Two squares of order 4. They look similar.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'In the left one you can choose 4 cells, one in every row.', {tone: 'green'}], [7.5, 'In the right one it is **impossible**. A computer can try all 24 ways.', {tone: 'red'}], [12, 'But 3 cells are possible. That is called a **partial transversal** of size 3.', {tone: 'gold'}], [18, 'Only one row, one column and one symbol are left out.']], {x: 524, top: 72, w: 220, gap: 12});
  }],
  /* 5 */ [23, 'An obstacle for even sizes', (g, s) => {
    const z = 50, x0 = 78, y0 = 98; g.fade(go(s, 1, 1.5), () => span(6).forEach(i => { g.text(x0 + (i + .5) * z, y0 - 14, i, 18, C.blue); g.text(x0 - 16, y0 + (i + .5) * z, i, 18, C.blue); })); square(g, clock(6), x0, y0, z, {name: v => v, k: (i, j) => go(s, 3 + (i + j) * .3, 3.4 + (i + j) * .3)}); g.glow(on(s, 8.5), x0 + 5 * z + 2, y0 + 4 * z + 2, z - 4, z - 4, s);
    g.say(on(s, .3), 320, 36, 'Where does the trouble come from? Look at a clock table.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[1.6, 'Take a clock with $n=6$ hours, from $0$ to $5$.', {tone: 'blue'}], [4.5, 'In row $x$ and column $y$ write the hour $x+y$.', {tone: 'green'}], [8.5, 'Example: $4+5=9$. On this clock that is $3$ hours.', {tone: 'gold'}], [13.5, 'Every row is the row above, shifted by one. So it is a Latin square.'], [18, 'Now add things up.', {tone: 'gold'}]], {x: 522, top: 72, w: 222, gap: 12});
  }],
  /* 6 */ [25, 'An obstacle for even sizes', (g, s) => {
    g.say(on(s, .3), 320, 36, 'Suppose a clock table with 6 hours had a full transversal.', {w: 610, size: 20, tone: 'bare'});
    const line = (y, a, t, col) => g.fade(go(s, a, a + .6), () => g.text(46, y, t, 19.5, col, 'left')); line(104, 2, 'rows:       0 + 1 + 2 + 3 + 4 + 5 = 15', C.ink); line(146, 3.4, 'columns:  0 + 1 + 2 + 3 + 4 + 5 = 15', C.ink); line(204, 8, 'row + column, all cells:  15 + 15 = 30', C.deep); line(262, 13, 'symbols:  0 + 1 + 2 + 3 + 4 + 5 = 15', C.red);
    [[424, 366, 0, 10, C.deep], [562, 366, 3, 15, C.red]].forEach(([x, y, h, a, c]) => g.fade(go(s, a, a + .6), () => { g.disc(x, y, 46, C.paper, c, 3); span(6).forEach(i => { const p = spot(x, y, 34, i, 6); g.text(...p, i, 16.5, C.soft); }); const q = spot(x, y, 24, h, 6); g.arrow([x, y], q, c, 4); }));
    g.stack(s, [[2, 'All rows and all columns are used once.', {tone: 'blue'}], [8, 'Symbol = row + column. So they add up to 30.', {tone: 'green'}]], {x: 530, top: 60, w: 212, gap: 8});
    g.say(on(s, 10.4), 190, 316, '30 is hour $0$ on this clock.', {w: 270, tone: 'green'}); g.say(on(s, 13.4), 530, 279, 'But each symbol is used once: 15!', {w: 212, tone: 'red'}); g.say(on(s, 18), 190, 382, '15 is hour $3$, not $0$. So it is **impossible**. The same works for every even $n$.', {w: 340, tone: 'gold'});
  }],
  /* 7 */ [21, 'An obstacle for even sizes', (g, s) => {
    const z = 58; square(g, clock(5), 60, 88, z, {name: v => v, lit: BEST5, show: q => go(s, 2 + q * .6, 2.4 + q * .6)}); const X = i => 60 + (i + .5) * z;
    g.say(on(s, .3), 320, 36, 'For an odd clock there is no such trouble.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'Take the cells on the diagonal: row $x$ and column $x$.', {tone: 'blue'}], [6, 'Their symbols are $0, 2, 4, 1, 3$. All different!', {tone: 'green', size: 19}], [10, 'So odd clocks always have a full transversal.', {tone: 'gold'}], [14.5, 'But most Latin squares don’t come from a clock. What about them?', {tone: 'red'}]], {x: 516, top: 80, w: 230, gap: 14});
  }],
  /* 8 */ [23, 'The questions', (g, s) => {
    years(g, on(s, .2), ['1782', '1967', '1970s'], s < 11 ? 1 : 2); square(g, SEVEN, 52, 78, 40, {name: v => v + 1, k: () => go(s, .6, 1.2)});
    g.say(on(s, .3), 320, 36, 'Who asked the question?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'In 1967 **Herbert Ryser** wrote: a Latin square of **odd** order always has a full transversal.', {tone: 'green'}], [7, 'The case of order 5 had been checked by then. A proof was missing.'], [11, 'Later **Richard Brualdi** asked about every order: are $n-1$ cells always possible?', {tone: 'gold'}], [17, '**Sherman Stein** made related conjectures in the 1970s.', {tone: 'blue'}]], {x: 502, top: 68, w: 258, gap: 12, bottom: 374});
  }],
  /* 9 */ [25, 'The questions', (g, s) => {
    g.say(on(s, .3), 320, 40, 'Two questions, for **every** Latin square of order $n$', {tone: 'big', size: 22, w: 600});
    g.say(on(s, 1.8), 166, 124, '**Ryser:** if $n$ is odd, is there a transversal with $n$ cells?', {w: 290, size: 19, tone: 'green'}); g.say(on(s, 6), 476, 124, '**Brualdi:** is there always a partial transversal with $n-1$ cells?', {w: 290, size: 19, tone: 'gold'});
    const draw = (x, L, p, a) => square(g, L, x, 184, 31, {lit: p, show: q => go(s, a + q * .3, a + .3 + q * .3)}); g.fade(go(s, 2.4, 3), () => draw(90, MIXED, MBEST, 3)); g.fade(go(s, 6.6, 7.2), () => draw(414, FOUR, NEAR, 7.4));
    g.say(on(s, 11), 320, 306 + 82, 'Together they are called the **Ryser–Brualdi–Stein conjecture**. For even $n$, one missing cell can’t always be avoided.', {w: 590, tone: 'blue'});
  }],
  /* 10 */ [22, 'The questions', (g, s) => {
    TESTED.forEach(([n, all, no], i) => g.fade(go(s, 1.6 + i * .8, 2.1 + i * .8), () => { const y = 126 + i * 43; g.text(56, y, n, 20, C.blue); g.text(160, y, all === 9408 ? '9 408' : all, 20, C.ink); g.text(300, y, no === 2100 ? '2 100' : no, 20, no ? C.red : C.deep); })); g.fade(go(s, 1, 1.5), () => { g.text(56, 82, 'n', 18, C.soft); g.text(160, 82, 'squares', 17, C.soft); g.text(300, 74, 'without a full', 16.5, C.soft); g.text(300, 92, 'transversal', 16.5, C.soft); }); g.line([[26, 102], [380, 102]], C.line, 2.5);
    g.say(on(s, .3), 320, 36, 'What do small squares say? (First row and column in order.)', {w: 610, size: 19.5, tone: 'bare'});
    g.stack(s, [[1.8, 'For this film all squares up to order 6 were tried.', {tone: 'blue'}], [6.5, 'The odd orders never fail. And $n-1$ cells were **always** possible.', {tone: 'green'}], [12, 'Computers have confirmed Ryser’s claim for the odd orders up to $9$.', {tone: 'gold'}]], {x: 516, top: 82, w: 232, gap: 15});
    g.say(on(s, 16.5), 214, 372, 'But a check of small cases is not a proof for all.', {w: 350, tone: 'red'});
  }],
  /* 11 */ [23, 'Why it is hard', (g, s) => {
    const z = 44; square(g, SEVEN, 54, 84, z, {lit: STUCK, show: q => go(s, 1.6 + q * .9, 2 + q * .9)}); [5, 6].forEach((i, q) => g.fade(go(s, 7.5 + q * .8, 8 + q * .8), () => { g.glow(1, 56, 86 + i * z, 7 * z - 4, z - 4, s, C.red); }));
    g.say(on(s, .3), 320, 36, 'Just start choosing, row by row. What goes wrong?', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[1.6, 'At first nearly every cell is allowed.', {tone: 'green'}], [7.5, 'But here the last two rows are stuck. Each free column there holds a used symbol.', {tone: 'red'}], [13.5, 'So you must go back and **exchange** earlier choices.', {tone: 'gold'}], [17.5, 'The last few cells are always the problem.']], {x: 520, top: 76, w: 224, gap: 13});
  }],
  /* 12 */ [24, 'Why it is hard', (g, s) => {
    const z = 48, x0 = 60, y0 = 88; square(g, HIDDEN, x0, y0, z, {k: (i, j) => go(s, 1.4 + (i * 6 + j) * .06, 1.8 + (i * 6 + j) * .06)}); g.fade(go(s, 7, 7.6), () => [[0, 0, C.deep], [0, 1, C.red], [1, 0, C.red], [1, 1, C.deep]].forEach(([i, j, c]) => g.box(x0 + j * 3 * z + 1, y0 + i * 3 * z + 1, 3 * z - 2, 3 * z - 2, null, c, 8, 5)));
    g.say(on(s, .3), 320, 36, 'The clock can hide inside another square.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'This square of order 6 looks quite irregular.'], [7, 'But it has four parts. Green parts use only $1, 2, 3$, red parts only $4, 5, 6$.', {tone: 'blue'}], [12.5, 'That is the clock with 2 hours in disguise. So it has **no** full transversal.', {tone: 'red'}], [18, 'A proof must notice such hidden order, even in a huge square.', {tone: 'gold'}]], {x: 520, top: 76, w: 226, gap: 13});
  }],
  /* 13 */ [21, 'Why it is hard', (g, s) => {
    REDUCED.forEach(([n, t], i) => g.fade(go(s, 1.6 + i * .8, 2.1 + i * .8), () => { const y = 100 + i * 46; g.text(60, y, 'n = ' + n, 20, C.blue, 'left'); g.text(372, y, t, 21 - 0, C.ink, 'right'); }));
    g.say(on(s, .3), 320, 36, 'Could a computer check all squares?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'The number of Latin squares explodes. Here the first row and column are in order.', {tone: 'red'}], [8, 'And the question is about **every** $n$.', {tone: 'blue'}], [12, 'So one needs an argument that treats orderly and wild squares **at the same time**.', {tone: 'gold'}]], {x: 516, top: 84, w: 232, gap: 16});
  }],
  /* 14 */ [19, 'Why it is hard', (g, s) => {
    g.say(on(s, .2), 320, 36, 'The problem in one picture', {tone: 'big', size: 23, w: 500}); square(g, MIXED, 54, 84, 60, {lit: MBEST, show: q => go(s, 1 + q * .5, 1.4 + q * .5)});
    g.stack(s, [[1.6, 'No repeated row, column or symbol.'], [4.5, 'Odd order: are $n$ cells always possible?', {tone: 'green', size: 19}], [7.8, 'Any order: are $n-1$ cells always possible?', {tone: 'gold', size: 19}], [11.5, 'The second question is solved for all **large** squares. The next film shows the idea.', {tone: 'blue'}]], {x: 512, top: 78, w: 240, gap: 14});
  }]
]};
});
