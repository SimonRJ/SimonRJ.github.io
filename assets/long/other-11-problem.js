longFilms.add('other-11-problem', K => {
const {span, C, go, mix, on, years} = K;
/* ---- points are [x, y] with 0 at the bottom left. Three are in line when the two steps between them have the same direction ---- */
const inLine = (a, b, c) => (b[0] - a[0]) * (c[1] - a[1]) === (c[0] - a[0]) * (b[1] - a[1]), triples = P => P.flatMap((a, i) => P.slice(0, i).flatMap((b, j) => P.slice(0, j).filter(c => inLine(a, b, c)).map(c => [c, b, a])));
const hits = (P, q) => P.some((a, i) => P.some((b, j) => j < i && inLine(a, b, q)));
// A full grid: two points in every row, found by trying, with some points fixed.
const full = (n, fixed = []) => { const P = fixed.slice(), used = span(n).map(x => P.filter(p => p[0] === x).length), row = y => { if (y === n) return true; const more = (need, x) => { if (!need) return row(y + 1); for (; x < n; x++) if (used[x] < 2 && !hits(P, [x, y])) { P.push([x, y]); used[x]++; if (more(need - 1, x + 1)) return true; used[x]--; P.pop(); } return false; }; return more(2 - fixed.filter(p => p[1] === y).length, 0); }; return row(0) ? P : null; };
const turns = (S, n) => S.flatMap(([x, y]) => [[x, y], [y, n - 1 - x], [n - 1 - x, n - 1 - y], [n - 1 - y, x]]);
const BAD = [[0, 0], [3, 1], [1, 2], [4, 3], [2, 4]], HIT = triples(BAD), SIX = [[0, 0], [1, 0], [0, 1], [2, 1], [1, 2], [2, 2]], EIGHT = full(8, [[3, 3], [4, 4]]), SMALL = span(6).map(i => full(i + 2)), WAYS = [1, 2, 11, 32, 50, 132], DONE = span(91).filter(n => n > 1 && (n < 81 || n % 2 === 0)), GAPS = [81, 83, 85, 87, 89];
// The 30 seeds for side 60 from Table 1 of Prellberg's paper; each one stands for four points.
const SEEDS = [[0, 20], [3, 15], [3, 19], [4, 26], [5, 9], [6, 8], [6, 23], [7, 29], [8, 18], [10, 5], [11, 21], [12, 12], [13, 0], [13, 7], [15, 27], [16, 23], [16, 25], [17, 2], [17, 11], [18, 4], [19, 14], [20, 1], [21, 24], [22, 9], [24, 1], [25, 27], [26, 22], [28, 2], [28, 10], [29, 14]], SIXTY = turns(SEEDS, 60), TEN = turns([[0, 0], [1, 3], [1, 5], [2, 3], [2, 4]], 10), CURVE = span(11).map(x => [x, x * x % 11]);
const TRIPLE = [8, 44, 152, 372, 824, 1544, 2712, 4448];
// Going through the 10 × 10 grid row by row and taking every point that is still allowed.
const GREEDY = span(100).map(i => [i % 10, Math.floor(i / 10)]).reduce((P, q) => hits(P, q) ? P : [...P, q], []);
/* ---- drawing ---- */
const board = (g, n, x, y, size, k = 1) => { const z = size / (n - 1), at = ([i, j]) => [x + i * z, y + (n - 1 - j) * z]; g.fade(k, () => { if (n < 21) span(n).forEach(i => { g.line([at([i, 0]), at([i, n - 1])], C.faint, 1.5); g.line([at([0, i]), at([n - 1, i])], C.faint, 1.5); }); else span(7).forEach(i => { const u = i * size / 6; g.line([[x + u, y], [x + u, y + size]], C.faint, 1.2); g.line([[x, y + u], [x + size, y + u]], C.faint, 1.2); }); if (n < 13) span(n * n).forEach(i => g.disc(...at([i % n, Math.floor(i / n)]), Math.min(3.5, z * .1), C.line)); }); return at; };
const dots = (g, at, P, r, k = () => 1, red = []) => P.forEach((p, i) => g.fade(k(i), () => { const bad = red.some(q => q[0] === p[0] && q[1] === p[1]); g.disc(...at(p), r, bad ? C.red : C.gold, bad ? '#7d2f0d' : C.brown, r > 6 ? 2.5 : 1.2); }));
const thin = n => String(n).replace(/\B(?=(\d{3})+$)/g, ' ');
return {name: 'The no-three-in-line problem', poster: 104, logic: {inLine, triples, hits, BAD, HIT, SIX, EIGHT, SMALL, WAYS, DONE, GAPS, SIXTY, TEN, CURVE, TRIPLE, GREEDY}, scenes: [
  /* 1 */ [21, 'Points on a grid', (g, s) => {
    const at = board(g, 5, 60, 92, 280, go(s, .3, .9)); if (s > 9) g.line([at(HIT[0][0]), at(HIT[0][0].map((v, i) => mix(v, HIT[0][2][i], go(s, 9, 10.2))))], C.red, 5); dots(g, at, BAD, 13, i => go(s, 1.8 + i * .7, 2.2 + i * .7), s > 10 ? HIT[0] : []);
    g.say(on(s, .3), 320, 36, 'Put points on a square grid.', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'There is only one rule: never three points on one straight line.', {tone: 'blue'}], [9, 'Here the rule is broken! These three are in line.', {tone: 'red'}], [14, 'Slanted lines count too.', {tone: 'gold'}]], {x: 512, top: 90, w: 230, gap: 16});
  }],
  /* 2 */ [23, 'Points on a grid', (g, s) => {
    const at = board(g, 7, 50, 90, 300), show = (P, from, hue) => { const w = span(2).map(i => go(s, from + .8 + i * 2, from + 2 + i * 2)); span(2).forEach(i => { if (w[i] <= 0) return; const [a, b] = [at(P[i]), at(P[i + 1])], m = [b[0], a[1]]; g.grow([a, m, b], w[i], hue, 3.5); g.fade(w[i], () => { g.text((a[0] + m[0]) / 2, a[1] + (hue === C.blue ? 17 : -15), P[1][0] - P[0][0], 18, hue); g.text(m[0] + 14, (m[1] + b[1]) / 2, Math.abs(P[1][1] - P[0][1]), 18, hue); }); }); if (s > from + 5.4) g.line([at(P[0]), at(P[2])], C.red, 3, [8, 6]); dots(g, at, P, 11, i => go(s, from + i * 2, from + .4 + i * 2)); };
    show([[0, 0], [2, 1], [4, 2]], 1.6, C.blue); show([[0, 6], [3, 4], [6, 2]], 11, C.teal);
    g.say(on(s, .3), 320, 36, 'How do you see that three points are in line?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Look at the step: 2 to the right, 1 up. Then the same step again.', {tone: 'blue'}], [7, 'Same step twice: all three are on one line.', {tone: 'red'}], [11, 'This can be a big step: 3 to the right, 2 down.', {tone: 'green'}]], {x: 516, top: 84, w: 226, gap: 15});
  }],
  /* 3 */ [23, 'How many points fit?', (g, s) => {
    const at = board(g, 3, 96, 112, 210), L = triples(span(9).map(i => [i % 3, Math.floor(i / 3)])), i = Math.floor((s - 7) / .9); if (i >= 0 && i < L.length) { const [a, , c] = L[i]; g.line([at(a), at(c)], C.blue, 9); } dots(g, at, SIX, 15, j => go(s, 1.6 + j * .5, 2 + j * .5)); if (i >= 0) g.fade(go(s, 7, 7.4), () => { g.text(200, 372, Math.min(i + 1, L.length) + ' of ' + L.length + ' lines tested', 19, C.blue); });
    g.say(on(s, .3), 320, 36, 'Try a $3\\times3$ grid.', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'Leave one diagonal empty. Then six points are left.', {tone: 'blue'}], [7, 'Test every line with three places: it never holds three points.', {tone: 'gold'}], [15, 'Six points fit. Could there be seven?', {tone: 'green'}]], {x: 512, top: 90, w: 230, gap: 16});
  }],
  /* 4 */ [24, 'How many points fit?', (g, s) => {
    const at = board(g, 5, 90, 92, 270); span(5).forEach(j => g.fade(go(s, 2 + j * .8, 2.4 + j * .8), () => { const [x, y] = at([0, 4 - j]); g.box(x - 24, y - 20, 318, 40, null, C.teal, 18, 2.5); g.text(42, y, '≤ 2', 20, C.deep); })); g.fade(go(s, 12, 12.6), () => dots(g, at, SMALL[3], 12, i => go(s, 12.2 + i * .25, 12.5 + i * .25)));
    g.say(on(s, .3), 320, 36, 'Two for each row, and no more', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'Each row is a line too. So it holds at most two points.', {tone: 'green'}], [7, 'A grid with $n$ rows holds at most $2n$ points.', {tone: 'blue'}], [12, 'For $n=5$ that gives $10$. And here are $10$!', {tone: 'gold'}], [16.5, 'We call a grid with $2n$ points **full**.', {tone: 'green'}]], {x: 520, top: 78, w: 222, gap: 13});
  }],
  /* 5 */ [26, 'Where it comes from', (g, s) => {
    const z = 40, x0 = 40, y0 = 82, at = ([i, j]) => [x0 + (i + .5) * z, y0 + (7.5 - j) * z]; span(64).forEach(i => { const c = i % 8, r = Math.floor(i / 8); g.box(x0 + c * z, y0 + r * z, z, z, (r + c) % 2 ? C.mint : C.paper, null, 0, 0); }); g.box(x0, y0, 8 * z, 8 * z, null, C.teal, 2, 2.5);
    EIGHT.forEach((p, i) => { const k = i < 2 ? go(s, 7 + i * .5, 7.4 + i * .5) : go(s, 12 + i * .35, 12.4 + i * .35); g.fade(k, () => { const [x, y] = at(p), f = i < 2 ? C.red : C.gold, e = i < 2 ? '#7d2f0d' : C.brown; g.box(x - 11, y + 6, 22, 8, f, e, 3, 2); g.line([[x - 5, y + 6], [x, y - 6], [x + 5, y + 6]], e, 5); g.disc(x, y - 7, 7.5, f, e, 2); }); });
    g.say(on(s, .3), 320, 36, 'A puzzle with pawns', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, '1917: **Henry Ernest Dudeney** prints this puzzle in a book.', {tone: 'blue'}], [7, 'Two pawns stand in the middle of a chessboard (red).', {tone: 'red'}], [11.5, 'Add 14 more. No three may be in line, in any direction.', {tone: 'gold'}], [18.5, 'Done! Apart from its mirror image this is the only way.', {tone: 'green'}]], {x: 512, top: 76, w: 236, gap: 13});
  }],
  /* 6 */ [27, 'Where it comes from', (g, s) => {
    const T = [1.6, 8, 14, 20], w = T.filter(t => s >= t).length - 1; years(g, on(s, .2), ['1917', '1951', '1968', '2026'], Math.max(0, w)); const [n, P, r] = [[8, EIGHT, 10], [11, CURVE, 9], [10, TEN, 9], [60, SIXTY, 2.6]][Math.max(0, w)], at = board(g, n, 88, 82, 262, go(s, T[Math.max(0, w)] - .6, T[Math.max(0, w)])); dots(g, at, P, r, i => go(s, T[Math.max(0, w)] + i * 2 / P.length, T[Math.max(0, w)] + .3 + i * 2 / P.length));
    g.say(on(s, .3), 320, 36, 'From one chessboard to every grid', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, '1917: the puzzle asks about an $8\\times8$ board.', {tone: 'blue'}], [8, '1951: **Klaus Roth** prints an idea of **Paul Erdős** for large grids.', {tone: 'green'}], [14, '1968: **R. K. Guy** and **P. A. Kelly** ask what happens in very large grids.', {tone: 'gold'}], [20, '2026: computers fill a grid of side $90$. Here you see side $60$.', {tone: 'blue'}]], {x: 512, top: 68, w: 240, gap: 11, bottom: 374});
  }],
  /* 7 */ [22, 'Full grids', (g, s) => {
    SMALL.forEach((P, i) => { const n = i + 2, k = go(s, 1.4 + i * .9, 1.9 + i * .9), x = 42 + (i % 3) * 124, y = 86 + Math.floor(i / 3) * 154; if (k <= 0) return; const at = board(g, n, x, y, 88, k); dots(g, at, P, Math.min(8, 42 / n), () => k); g.fade(k, () => g.text(x + 44, y + 112, n + ' × ' + n + ':  ' + WAYS[i], 17.5, C.ink)); });
    g.say(on(s, .3), 320, 36, 'Small grids can all be filled.', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'Each picture shows one full grid: two points in every row.', {tone: 'gold'}], [7.5, 'Below it: how many full grids there are. Turned copies count too.', {tone: 'blue'}], [13.5, '$7\\times7$ has $132$. That looks easy!', {tone: 'green'}]], {x: 520, top: 88, w: 222, gap: 16});
  }],
  /* 8 */ [23, 'Full grids', (g, s) => {
    span(89).forEach(i => { const n = i + 2, ok = DONE.includes(n), x = 34 + (i % 10) * 35, y = 74 + Math.floor(i / 10) * 37; g.fade(go(s, 1.4 + i * .09, 1.7 + i * .09), () => { g.box(x, y, 32, 34, ok ? C.gold : C.paper, ok ? C.brown : C.red, 4, ok ? 1.4 : 3); g.text(x + 16, y + 18, n, 16.5, ok ? C.ink : C.red); }); });
    g.say(on(s, .3), 320, 36, 'For which $n$ do we know a full grid?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Gold: someone has found $2n$ points. **Achim Flammenkamp** collects them.', {tone: 'gold'}], [10, 'The first gap is $n=81$. Then $83$, $85$, $87$ and $89$.', {tone: 'red'}], [14.5, 'A gap doesn’t mean impossible. In December 2026 people filled the gaps at $75$, $77$ and $79$.', {tone: 'blue'}]], {x: 516, top: 82, w: 230, gap: 15});
  }],
  /* 9 */ [22, 'Full grids', (g, s) => {
    const at = board(g, 60, 52, 80, 318), all = [], i = Math.floor((s - 8.5) * 9); if (i >= 0 && s < 16) span(5).forEach(j => { const a = SIXTY[(i * 7 + j * 13) % 120], b = SIXTY[(i * 11 + j * 29 + 5) % 120]; if (a !== b) g.line([at(a), at(b)], C.blue, 1.6); }); dots(g, at, SIXTY, 3.6, j => go(s, 1.6 + j * .045, 1.9 + j * .045));
    g.say(on(s, .3), 320, 36, 'A full grid with $n=60$', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'Here are $120$ points: two in every row and two in every column.', {tone: 'gold'}], [8.5, 'Is that right? A computer tests all $280\\,840$ groups of three.', {tone: 'blue'}], [15.5, 'No three are in line. So this grid is really full.', {tone: 'green'}]], {x: 516, top: 84, w: 230, gap: 16});
  }],
  /* 10 */ [26, 'The question', (g, s) => {
    g.say(on(s, .3), 320, 42, 'What we want to know', {tone: 'big', size: 23, w: 600});
    g.say(on(s, 1.6), 320, 108, '$D(n)$: the largest number of points in an $n\\times n$ grid with no three in line.', {tone: 'blue', size: 19.5, w: 590});
    g.say(on(s, 7.5), 320, 188, 'We know $D(n)\\le2n$, because each row holds at most two.', {tone: 'green', size: 19.5, w: 590});
    g.say(on(s, 12.5), 164, 276, '**1.** Is $D(n)=2n$ for every $n\\ge2$?', {tone: 'gold', size: 19.5, w: 290}); g.say(on(s, 16.5), 478, 276, '**2.** If not, how big is $D(n)$ compared with $n$?', {tone: 'gold', size: 19.5, w: 290});
    g.say(on(s, 21), 320, 362, 'Both questions are **open**.', {tone: 'red', size: 20, w: 400});
  }],
  /* 11 */ [22, 'Why it is hard', (g, s) => {
    TRIPLE.forEach((v, i) => g.fade(go(s, 1.6 + i * .6, 2 + i * .6), () => { const y = 100 + i * 36, n = i + 3; g.text(50, y, n + ' × ' + n, 18, C.blue); g.box(92, y - 12, Math.max(3, v / 4448 * 210), 24, C.blush, C.red, 3, 1.8); g.text(100 + Math.max(3, v / 4448 * 210), y, thin(v), 18, C.ink, 'left'); })); g.fade(go(s, 1.2, 1.6), () => g.text(196, 72, 'groups of three in line', 17, C.soft));
    g.say(on(s, .3), 320, 36, 'The number of forbidden groups explodes.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Count all groups of three grid places that lie in line.', {tone: 'red'}], [7.5, 'In a $3\\times3$ grid there are only $8$. In a $10\\times10$ grid there are $4448$.', {tone: 'gold'}], [14.5, 'You have to avoid every single one. But you only get $2n$ points.', {tone: 'blue'}]], {x: 520, top: 88, w: 222, gap: 15});
  }],
  /* 12 */ [25, 'Why it is hard', (g, s) => {
    const at = board(g, 10, 56, 90, 300), k = Math.min(GREEDY.length, Math.floor((s - 1.6) / .95) + 1), P = GREEDY.slice(0, Math.max(0, k)); if (P.length > 1) span(100).forEach(i => { const q = [i % 10, Math.floor(i / 10)]; if (!P.some(p => p[0] === q[0] && p[1] === q[1]) && hits(P, q)) { const [x, y] = at(q); g.line([[x - 6, y - 6], [x + 6, y + 6]], C.red, 2.5); g.line([[x - 6, y + 6], [x + 6, y - 6]], C.red, 2.5); } }); dots(g, at, P, 11);
    g.say(on(s, .3), 320, 36, 'Each new point blocks other places.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Go row by row. Take each place that is still allowed.', {tone: 'gold'}], [7, 'Red crosses are blocked: they are in line with two points.', {tone: 'red'}], [14.5, 'Stuck! Only $13$ points, and every other place is blocked. Full would be $20$.', {tone: 'blue'}], [20.5, 'You must plan far ahead.', {tone: 'green'}]], {x: 516, top: 80, w: 230, gap: 13});
  }],
  /* 13 */ [24, 'Why it is hard', (g, s) => {
    const X = n => 58 + n * 3, Y = v => 372 - v * 1.4; g.line([[X(0), Y(0)], [X(105), Y(0)]], C.soft, 2.5); g.line([[X(0), Y(0)], [X(0), Y(212)]], C.soft, 2.5); g.grow([[X(0), Y(0)], [X(100), Y(200)]], go(s, 1.4, 3), C.teal, 4); g.grow([[X(0), Y(0)], [X(100), Y(100 * Math.PI / Math.sqrt(3))]], go(s, 8, 9.6), C.rust, 4); g.fade(go(s, 3, 3.5), () => { g.text(X(80), Y(192), '2n', 20, C.deep); }); g.fade(go(s, 9.6, 10.2), () => g.text(X(86), Y(124), '1.814 n', 20, C.rust)); g.text(X(56), 394, 'side n', 17, C.soft); g.text(X(16), Y(204), 'points', 17, C.soft);
    g.say(on(s, .3), 320, 36, 'What do experts expect?', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'Full grids lie on the green line: $2n$ points.', {tone: 'green'}], [7, 'Guy and Kelly estimated the chances. Corrected in 2004, this gives about $1.814\\,n$ for huge $n$.', {tone: 'gold'}], [14.5, 'That would mean: only finitely many grids can be full.', {tone: 'blue'}], [19.5, 'This is a guess, not a proof.', {tone: 'red'}]], {x: 516, top: 74, w: 234, gap: 12});
  }],
  /* 14 */ [20, 'Why it is hard', (g, s) => {
    const at = board(g, 10, 70, 96, 270, go(s, .3, .8)); dots(g, at, TEN, 11, i => go(s, 1 + i * .15, 1.3 + i * .15));
    g.say(on(s, .3), 320, 36, 'The problem in one picture', {tone: 'big', size: 22, w: 610});
    g.stack(s, [[1.4, 'An $n\\times n$ grid, and never three points in line.', {tone: ''}], [5, 'More than $2n$ points is impossible.', {tone: 'green'}], [8.5, 'Is $2n$ always possible? Nobody knows.', {tone: 'gold'}], [12.5, 'The next film shows what can be proved.', {tone: 'blue'}]], {x: 512, top: 84, w: 226, gap: 15});
  }]
]};
});
