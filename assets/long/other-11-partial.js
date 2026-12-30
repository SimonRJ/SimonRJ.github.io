longFilms.add('other-11-partial', K => {
const {span, C, go, mix, on, dice} = K;
/* ---- points are [x, y] with 0 at the bottom left. Three are in line when the two steps between them have the same direction ---- */
const inLine = (a, b, c) => (b[0] - a[0]) * (c[1] - a[1]) === (c[0] - a[0]) * (b[1] - a[1]), triples = P => P.flatMap((a, i) => P.slice(0, i).flatMap((b, j) => P.slice(0, j).filter(c => inLine(a, b, c)).map(c => [c, b, a])));
const hits = (P, q) => P.some((a, i) => P.some((b, j) => j < i && inLine(a, b, q)));
const turns = (S, n) => S.flatMap(([x, y]) => [[x, y], [y, n - 1 - x], [n - 1 - x, n - 1 - y], [n - 1 - y, x]]);
// The 30 seeds for side 60 from Table 1 of Prellberg's paper; each one stands for four points.
const SEEDS = [[0, 20], [3, 15], [3, 19], [4, 26], [5, 9], [6, 8], [6, 23], [7, 29], [8, 18], [10, 5], [11, 21], [12, 12], [13, 0], [13, 7], [15, 27], [16, 23], [16, 25], [17, 2], [17, 11], [18, 4], [19, 14], [20, 1], [21, 24], [22, 9], [24, 1], [25, 27], [26, 22], [28, 2], [28, 10], [29, 14]], SIXTY = turns(SEEDS, 60), TEN = turns([[0, 0], [1, 3], [1, 5], [2, 3], [2, 4]], 10), TENSEED = [[0, 0], [1, 3], [1, 5], [2, 3], [2, 4]];
// Curves in clock arithmetic: rests after division by a prime p.
const parabola = p => span(p).map(x => [x, x * x % p]), LINE = span(7).map(x => [x, (2 * x + 3) % 7]), MEET = parabola(7).filter(([x, y]) => LINE[x][1] === y), hyper = p => span(p * p).map(i => [i % p, Math.floor(i / p)]).filter(([x, y]) => x * y % p === 1);
// A window of side 2p on the repeated curve xy = 1, moved half a pattern to the right; then the middle p by p square is left out.
const windowOf = p => span(4 * p * p).map(i => [i % (2 * p), Math.floor(i / 2 / p)]).filter(([x, y]) => (x + (p + 1) / 2) * y % p === 1), mid = p => [(p + 1) / 2, (p + 1) / 2 + p], inside = (p, [x, y]) => x >= mid(p)[0] && x < mid(p)[1] && y >= mid(p)[0] && y < mid(p)[1], ring = p => windowOf(p).filter(q => !inside(p, q));
const WINDOW = windowOf(7), RING = ring(7), TROUBLE = triples(WINDOW), DIAGS = [1, -1].flatMap(m => span(27).map(i => { const c = m > 0 ? i - 13 : i; return span(14).map(x => [x, m * x + c]).filter(([, y]) => y >= 0 && y < 14); })).filter(l => l.length > 7), WORST = DIAGS.map(l => WINDOW.filter(q => l.some(r => r[0] === q[0] && r[1] === q[1]))).sort((a, b) => b.length - a.length)[0];
const RING_FOUR = (() => { const q = WINDOW.find(([x, y]) => x < 7 && y < 7 && x > 0 && y > 0); return [q, [q[0] + 7, q[1]], [q[0], q[1] + 7], [q[0] + 7, q[1] + 7]]; })();
const TABLE = [7, 13, 101, 1009].map(p => [2 * p, 3 * (p - 1), 3 * (p - 1) / (2 * p)]);
// A small model of a random sweep: far corner first, a dice throw at every place, and only allowed points stay.
const SIDE = 20, ORDER = span(SIDE * SIDE).map(i => [i % SIDE, Math.floor(i / SIDE)]).sort((a, b) => Math.hypot(SIDE - 1 - b[0], SIDE - 1 - b[1]) - Math.hypot(SIDE - 1 - a[0], SIDE - 1 - a[1])), SWEEP = (() => { const r = dice(11), kept = [], lost = []; ORDER.forEach((q, i) => { if (r() < .17) (hits(kept.map(v => v[0]), q) ? lost : kept).push([q, i]); }); return {kept, lost}; })();
/* ---- drawing ---- */
const board = (g, n, x, y, size, k = 1) => { const z = size / (n - 1), at = ([i, j]) => [x + i * z, y + (n - 1 - j) * z]; g.fade(k, () => { if (n < 21) span(n).forEach(i => { g.line([at([i, 0]), at([i, n - 1])], C.faint, 1.5); g.line([at([0, i]), at([n - 1, i])], C.faint, 1.5); }); else span(7).forEach(i => { const u = i * size / 6; g.line([[x + u, y], [x + u, y + size]], C.faint, 1.2); g.line([[x, y + u], [x + size, y + u]], C.faint, 1.2); }); if (n < 13) span(n * n).forEach(i => g.disc(...at([i % n, Math.floor(i / n)]), Math.min(3.5, z * .1), C.line)); }); return at; };
const dots = (g, at, P, r, k = () => 1, red = []) => P.forEach((p, i) => g.fade(k(i), () => { const bad = red.some(q => q[0] === p[0] && q[1] === p[1]); g.disc(...at(p), r, bad ? C.red : C.gold, bad ? '#7d2f0d' : C.brown, r > 6 ? 2.5 : 1.2); }));
const thin = n => String(n).replace(/\B(?=(\d{3})+$)/g, ' ');
const same = (a, b) => a[0] === b[0] && a[1] === b[1];
return {name: 'No three in a line: what is known', poster: 187, logic: {inLine, triples, hits, turns, SEEDS, SIXTY, TEN, TENSEED, parabola, LINE, MEET, hyper, windowOf, ring, inside, WINDOW, RING, DIAGS, WORST, TABLE, SWEEP, SIDE}, scenes: [
  /* 1 */ [21, 'What is known', (g, s) => {
    [['1 point per row', 'proved, printed in 1951', 1], ['1.5 points per row', 'proved in 1975', 1], ['1.505 points per row', 'preprint, December 2026', 0], ['2 points per row: 2 to 80', 'found by computer, also 82, 84, 86, 88, 90', 1], ['2 points per row for every grid', 'open', 2]].forEach(([a, b, q], i) => g.fade(go(s, 1.6 + i * 1.8, 2.1 + i * 1.8), () => { const y = 98 + i * 64; g.box(26, y - 26, 372, 52, [C.gold, C.mint, C.blush][q], [C.brown, C.teal, C.red][q], 7, 2.5); g.text(40, y - 9, a, 18.5, C.ink, 'left'); g.text(40, y + 13, b, 16.5, C.soft, 'left'); }));
    g.say(on(s, .3), 320, 36, 'How many points fit with no three in line?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'In an $n\\times n$ grid at most $2n$ points fit: two in each row.', {tone: 'green'}], [7, 'What can we reach for sure in **every** large grid?', {tone: 'blue'}], [12.5, 'This film shows three ideas: a curve, a hole and a turn.', {tone: 'gold'}]], {x: 526, top: 84, w: 212, gap: 16});
  }],
  /* 2 */ [24, 'Idea 1: a curve', (g, s) => {
    const at = board(g, 7, 150, 96, 220), P = parabola(7), T = x => 2 + x * 1.5; g.fade(go(s, 1.2, 1.6), () => { g.text(34, 78, 'x', 18, C.blue); g.text(74, 78, 'x²', 18, C.ink); g.text(116, 78, 'rest', 17, C.rust); }); P.forEach(([x, y]) => g.fade(go(s, T(x), T(x) + .4), () => { const h = 106 + x * 36; g.text(34, h, x, 19, C.blue); g.text(74, h, x * x, 19, C.ink); g.text(116, h, y, 19, C.rust); })); dots(g, at, P, 11, i => go(s, T(i) + .4, T(i) + .8)); span(7).forEach(i => { g.text(at([i, 0])[0], 344, i, 16.5, C.blue); g.text(392, at([0, i])[1], i, 16.5, C.rust); });
    g.say(on(s, .3), 320, 36, 'Draw $y=x^2$ on a $7\\times7$ grid.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'The squares get too big. So divide by $7$ and keep only the **rest**.', {tone: 'blue'}], [8, 'For example $5^2=25=3\\cdot7+4$. The rest is $4$.', {tone: 'gold'}], [14, 'One point in each column: $7$ points. We write $y\\equiv x^2\\pmod 7$.', {tone: 'green'}]], {x: 524, top: 80, w: 218, gap: 14});
  }],
  /* 3 */ [26, 'Idea 1: a curve', (g, s) => {
    const at = board(g, 7, 76, 92, 270), P = parabola(7); LINE.forEach((q, i) => g.fade(go(s, 2 + i * .6, 2.4 + i * .6), () => { const [x, y] = at(q); g.box(x - 16, y - 16, 32, 32, C.sky, C.blue, 4, 2.5); })); dots(g, at, P, 10, () => 1, s > 13.5 ? MEET : []); if (s > 13.5) MEET.forEach(q => g.halo(on(s, 13.5), ...at(q), 20, s, C.red));
    g.say(on(s, .3), 320, 36, 'Why are there never three in line?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Blue: the line $y=2x+3$, also with rests. It jumps back to the bottom.', {tone: 'blue'}], [7.5, 'It meets the curve where $x^2\\equiv2x+3$. That is a quadratic equation.', {tone: 'gold'}], [13.5, 'With a prime number like $7$ it has at most **two** solutions. Here: $x=3$ and $x=6$.', {tone: 'red'}], [20.5, 'So no line can hold three points.', {tone: 'green'}]], {x: 520, top: 74, w: 228, gap: 12});
  }],
  /* 4 */ [22, 'Idea 1: a curve', (g, s) => {
    const at = board(g, 12, 60, 84, 300), P = parabola(11); g.fade(go(s, 5.5, 6), () => { const a = at([0, 10]), b = at([10, 0]); g.box(a[0] - 11, a[1] - 11, b[0] - a[0] + 22, b[1] - a[1] + 22, null, C.teal, 8, 3); }); dots(g, at, P, 9.5, i => go(s, 6.5 + i * .3, 6.8 + i * .3));
    g.say(on(s, .3), 320, 36, 'What about other grids?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'This grid has $n=12$, and $12$ isn’t prime.', {tone: 'blue'}], [5.5, 'Take the largest prime below it: $p=11$. That gives $11$ points.', {tone: 'gold'}], [11.5, 'Large primes lie close together. So you get almost $n$ points.', {tone: 'green'}], [16.5, 'This idea comes from **Paul Erdős**.', {tone: 'blue'}]], {x: 518, top: 80, w: 226, gap: 14});
  }],
  /* 5 */ [23, 'Idea 2: a hole', (g, s) => {
    const at = board(g, 7, 76, 92, 270), P = hyper(7); dots(g, at, P, 12, i => go(s, 6 + i * .5, 6.4 + i * .5)); if (s > 9.5) P.forEach(q => g.fade(go(s, 9.5, 10), () => g.text(at(q)[0], at(q)[1] - 22, q[0] + ' · ' + q[1], 16.5, C.deep)));
    g.say(on(s, .3), 320, 36, 'A better curve', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'Now take all points where $x\\cdot y$ has rest $1$. In symbols: $xy\\equiv1\\pmod 7$.', {tone: 'blue'}], [9.5, 'For example $3\\cdot5=15=2\\cdot7+1$.', {tone: 'gold'}], [14, 'Again a line meets it at most twice. But this curve can be repeated!', {tone: 'green'}]], {x: 520, top: 80, w: 226, gap: 14});
  }],
  /* 6 */ [24, 'Idea 2: a hole', (g, s) => {
    const at = board(g, 14, 52, 80, 318), row = 4; dots(g, at, WINDOW, 8.5, i => go(s, 1.8 + i * .16, 2.1 + i * .16), s > 14 ? WORST : []); if (s > 8 && s < 14) { const [x, y] = at([0, row]); g.box(x - 12, y - 11, 342, 22, null, C.teal, 11, 3); } if (s > 14) g.line([at(WORST[0]), at(WORST.at(-1))], C.red, 4); span(2).forEach(i => g.fade(go(s, 1, 1.5), () => { const a = at([6.5 + i * 0, 13.4]), b = at([6.5, -.4]); g.line([a, b], C.line, 2, [6, 6]); const c = at([-.4, 6.5]), d = at([13.4, 6.5]); g.line([c, d], C.line, 2, [6, 6]); }));
    g.say(on(s, .3), 320, 36, 'Repeat the curve and cut out a window of side $14$.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'The pattern comes back after $7$ steps. The window holds $24$ points.', {tone: 'blue'}], [8, 'Now almost every row has two points!', {tone: 'green'}], [14, 'But some diagonals hold too many. Here are $' + WORST.length + '$ in line.', {tone: 'red'}]], {x: 524, top: 84, w: 218, gap: 15});
  }],
  /* 7 */ [25, 'Idea 2: a hole', (g, s) => {
    const at = board(g, 14, 52, 80, 318), A = RING_FOUR; dots(g, at, WINDOW, 6.5); A.forEach((q, i) => g.fade(go(s, 7 + i * .5, 7.4 + i * .5), () => g.disc(...at(q), 11, C.red, '#7d2f0d', 2.5))); const pairs = [[0, 1, C.teal, 11.5], [0, 2, C.teal, 12.5], [0, 3, C.red, 16.5], [1, 2, C.red, 17]]; pairs.forEach(([a, b, c, t]) => g.grow([at(A[a]), at(A[b])], go(s, t, t + .8), c, 3.5));
    g.say(on(s, .3), 320, 36, 'Why does it go wrong only on diagonals?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Three points in line? A line meets the pattern in at most two kinds of points.', {tone: 'blue'}], [7, 'So two of the three are copies, $7$ steps apart (red).', {tone: 'gold'}], [11.5, 'In a row or column that is fine: there are never more than two.', {tone: 'green'}], [16.5, 'Only the two diagonal directions can be bad.', {tone: 'red'}]], {x: 524, top: 74, w: 220, gap: 12});
  }],
  /* 8 */ [25, 'Idea 2: a hole', (g, s) => {
    const at = board(g, 14, 52, 80, 318), out = go(s, 2, 4), i = Math.floor((s - 8) / .3); g.fade(go(s, 1.4, 2), () => { const a = at([3.5, 10.5]), b = at([10.5, 3.5]); g.box(a[0], a[1], b[0] - a[0], b[1] - a[1], C.blush, C.red, 6, 2.5); }); if (i >= 0 && i < DIAGS.length) g.line([at(DIAGS[i][0]), at(DIAGS[i].at(-1))], C.blue, 5); WINDOW.forEach(q => g.fade(inside(7, q) ? 1 - out : 1, () => { const l = i >= 0 && i < DIAGS.length && DIAGS[i].some(r => same(r, q)); g.disc(...at(q), l ? 10.5 : 8.5, l ? C.sky : C.gold, l ? C.blue : C.brown, 2.5); }));
    g.say(on(s, .3), 320, 36, 'Leave out the middle square!', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'The $7\\times7$ square in the middle holds each kind of point once.', {tone: 'red'}], [8, 'Now test the long diagonals in both directions: never more than two points.', {tone: 'blue'}], [17, 'The hole costs a quarter. $24-6=18$ points are left, with $n=14$.', {tone: 'green'}]], {x: 524, top: 80, w: 220, gap: 14});
  }],
  /* 9 */ [23, 'Idea 2: a hole', (g, s) => {
    g.fade(go(s, 1.2, 1.6), () => { g.text(70, 92, 'n = 2p', 18, C.blue); g.text(186, 92, 'points', 18, C.ink); g.text(314, 92, 'per row', 18, C.deep); g.line([[30, 110], [384, 110]], C.line, 2); }); TABLE.forEach(([n, m, r], i) => g.fade(go(s, 2 + i * 1.6, 2.5 + i * 1.6), () => { const y = 140 + i * 48; g.text(70, y, thin(n), 21, C.blue); g.text(186, y, thin(m), 21, C.ink); g.text(314, y, r.toFixed(3), 21, C.deep); })); g.fade(go(s, 9, 9.5), () => { g.line([[30, 320], [384, 320]], C.line, 2); g.text(186, 350, 'p huge', 19, C.soft); g.text(314, 350, '→ 1.5', 23, C.rust); });
    g.say(on(s, .3), 320, 36, 'It works for every prime $p$.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'The grid has side $2p$. We get $3(p-1)$ points.', {tone: 'blue'}], [8, 'So large grids hold almost $1.5$ points for each row.', {tone: 'green'}], [13, '**Hall, Jackson, Sudbery** and **Wild** proved this in 1975. It stood as the record for a very long time.', {tone: 'gold'}]], {x: 522, top: 90, w: 222, gap: 16});
  }],
  /* 10 */ [25, 'A new record?', (g, s) => {
    const at = board(g, SIDE, 56, 84, 306), now = mix(0, 400, go(s, 2, 15)), N = SWEEP.kept.filter(v => v[1] < now).length; if (now < 400 && s > 2) { const q = ORDER[Math.floor(now)], c = at([SIDE - 1, SIDE - 1]), z = 306 / (SIDE - 1), r = Math.hypot(SIDE - 1 - q[0], SIDE - 1 - q[1]) * z; g.line(span(41).map(i => { const t = Math.PI / 2 + i * Math.PI / 80; return [c[0] + r * Math.cos(t), c[1] + r * Math.sin(t)]; }).filter(([x, y]) => x >= 48 && y <= 398), C.blue, 3); } SWEEP.lost.forEach(([q, i]) => { if (i < now) g.cross(...at(q), 4.5, C.red, 2.2); }); SWEEP.kept.forEach(([q, i]) => { if (i < now) g.disc(...at(q), 6.5, C.gold, C.brown, 1.8); }); 
    g.say(on(s, .3), 320, 36, 'December 2026: throw dice instead', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Sweep over the grid. At each place a dice throw decides. Forbidden points are dropped (red).', {tone: 'blue'}], [8.5, '**Thomas Prellberg** picks the chances very cleverly and reports about $1.505$ points per row.', {tone: 'gold'}], [16, 'This is a preprint. Part of the proof is a computer check.', {tone: 'red'}], [20.5, 'The picture is only a small model.', {tone: ''}]], {x: 520, top: 72, w: 230, gap: 11});
  }],
  /* 11 */ [24, 'Idea 3: a turn', (g, s) => {
    const at = board(g, 10, 60, 90, 300), i = Math.min(4, Math.floor((s - 2) / 2.4)); g.fade(go(s, 1.2, 1.7), () => { const a = at([4.5, 9.4]), b = at([4.5, -.4]), c = at([-.4, 4.5]), d = at([9.4, 4.5]); g.line([a, b], C.teal, 2.5, [7, 6]); g.line([c, d], C.teal, 2.5, [7, 6]); }); TENSEED.forEach((q, j) => { const t = 2 + j * 2.4, four = turns([q], 10); four.forEach((r, m) => g.fade(go(s, t + m * .4, t + .3 + m * .4), () => g.disc(...at(r), 11, i === j && s < 14 ? C.sky : C.gold, i === j && s < 14 ? C.blue : C.brown, 2.5))); });
    g.say(on(s, .3), 320, 36, 'How do computers fill a grid?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Choose one point. Then turn the grid a quarter turn, again and again: four points at once.', {tone: 'blue'}], [9, 'So you only search for $5$ points, and get $20$. That is a full $10\\times10$ grid.', {tone: 'gold'}], [17, 'It is a trick, not a rule. A full grid need not look the same when you turn it.', {tone: 'green'}]], {x: 520, top: 76, w: 228, gap: 13});
  }],
  /* 12 */ [24, 'Idea 3: a turn', (g, s) => {
    const at = board(g, 60, 52, 80, 318), c = at([29.5, 29.5]); g.fade(go(s, 1, 1.5), () => { g.line([[52, c[1]], [370, c[1]]], C.teal, 2, [6, 6]); g.line([[c[0], 80], [c[0], 398]], C.teal, 2, [6, 6]); }); SEEDS.forEach((q, j) => g.fade(go(s, 1.6 + j * .12, 1.9 + j * .12), () => g.disc(...at(q), 4.4, C.sky, C.blue, 1.8))); [1, 2, 3].forEach(m => { const t = go(s, 7 + m * 1.5, 8.2 + m * 1.5); if (t > 0) SEEDS.forEach(q => { const [x, y] = at(q), a = Math.PI / 2 * (m - 1 + t), dx = x - c[0], dy = y - c[1]; g.disc(c[0] + dx * Math.cos(a) - dy * Math.sin(a), c[1] + dx * Math.sin(a) + dy * Math.cos(a), 3.8, C.gold, C.brown, 1.3); }); });
    g.say(on(s, .3), 320, 36, 'The same trick with $n=60$', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, '$3600$ places, but only $900$ yes-or-no choices.', {tone: 'blue'}], [7.5, 'These $30$ points turn into $120$.', {tone: 'gold'}], [13, 'Prellberg listed them in a paper in February 2026. Others went on to $n=90$.', {tone: 'green'}], [18.5, 'Anyone can check them quickly.', {tone: ''}]], {x: 518, top: 84, w: 230, gap: 14});
  }],
  /* 13 */ [24, 'What is still open', (g, s) => {
    const X = n => 52 + n * 3.1, Y = v => 372 - v * 1.42; g.line([[X(0), Y(0)], [X(104), Y(0)]], C.soft, 2.5); g.line([[X(0), Y(0)], [X(0), Y(210)]], C.soft, 2.5); g.grow([[X(0), Y(0)], [X(100), Y(200)]], go(s, 1.4, 2.6), C.teal, 3.5); span(79).map(i => i + 2).filter(n => ![75, 77, 79].includes(n)).forEach(n => g.fade(go(s, 2 + n * .03, 2.3 + n * .03), () => g.disc(X(n), Y(2 * n), 3.4, C.gold, C.brown, 1.2))); g.grow([[X(0), Y(0)], [X(100), Y(150)]], go(s, 7, 8.2), C.blue, 4); g.fade(go(s, 3, 3.5), () => g.text(X(72), Y(182), '2n', 20, C.deep)); g.fade(go(s, 8.2, 8.7), () => g.text(X(88), Y(108), '1.5 n', 20, C.blue)); g.text(X(52), 394, 'side n', 17, C.soft);
    g.say(on(s, .3), 320, 36, 'Where do these ideas stop?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Gold: computers fill one grid at a time. That says nothing about the next one.', {tone: 'gold'}], [7, 'Blue: the curve with the hole works for all large grids, but it stays at $1.5$.', {tone: 'blue'}], [13, 'And to show that some grid **can’t** be filled, you must rule out every way.', {tone: 'green'}], [18.5, 'What is true between blue and green? That is open.', {tone: 'red'}]], {x: 520, top: 72, w: 230, gap: 11});
  }],
  /* 14 */ [21, 'What is still open', (g, s) => {
    g.say(on(s, .2), 320, 36, 'The ideas and the gap', {tone: 'big', size: 23, w: 500});
    K.list(g, s, [[['a curve with', 'a hole in it'], true], [['quarter turns and', 'a computer'], true], [['two points per row', 'in every grid'], false]], {x: 56, y: 112, gap: 98, from: 1.2, each: 3, size: 20});
    g.say(on(s, 1.6), 484, 112, 'Proved: almost $1.5\\,n$ points in every large grid.', {w: 270, tone: 'green'}); g.say(on(s, 4.6), 484, 210, 'Full grids for $n\\le74$ and for $76$, $78$, $80$.', {w: 270, tone: 'gold'}); g.say(on(s, 7.6), 484, 308, 'Unknown. Can you fill a grid with $n=75$?', {w: 270, tone: 'red'});
    g.say(on(s, 12), 320, 388, 'Try it on squared paper first: $8\\times8$ with $16$ points.', {w: 580, tone: 'blue'});
  }]
]};
});
