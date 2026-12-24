longFilms.add('other-15-problem', K => {
const {span, sum, C, go, mix, on, years, dice} = K;
/* ---- a set is a list of points; a colouring gives 1 (red) or 0 (blue) to each point ---- */
const colourings = n => span(1 << n).map(c => span(n).map(i => c >> i & 1)), mono = (F, c) => F.filter(e => e.every(i => c[i] === c[e[0]])), choose = (n, k) => k === 0 ? [[]] : span(n).flatMap(m => choose(m, k - 1).map(l => [...l, m])), good = (F, n) => colourings(n).find(c => !mono(F, c).length) || null;
const TRI = [[0, 1], [1, 2], [0, 2]], PATH = [[0, 1], [1, 2]], TWO = [[0, 1], [2, 3]], FOUR = [[0, 1, 2], [2, 3, 4], [4, 5, 0], [1, 3, 5]], FANO = [[0, 1, 2], [2, 3, 4], [4, 5, 0], [0, 6, 3], [2, 6, 5], [4, 6, 1], [1, 3, 5]], FINE = good(FOUR, 6), TESTS = colourings(7), FEW = Math.min(...TESTS.map(c => mono(FANO, c).length));
// Six sets of three on seven points: points 5 and 6 never meet in a set, so they can be glued together.
const SIX = [[0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 4, 5], [0, 1, 6], [2, 3, 6]], GLUED = SIX.map(e => e.map(i => i === 6 ? 5 : i)), GLUE = good(GLUED, 6), OPENED = [...GLUE, GLUE[5]];
// Colour the points one after the other: red, unless a set would become all red.
const LINEUP = [0, 1, 2, 3, 4, 5], greedy = (F, L) => { const c = []; L.forEach(p => { c[p] = 1; if (F.some(e => e.every(i => c[i] === 1))) c[p] = 0; }); return c; }, CAREFUL = greedy(FOUR, LINEUP);
const TEN = choose(5, 3), KNOWN = [1, 3, 7, 23], LOW = 32, NEWLOW = 35, HIGH = 51, binom = (n, k) => { let r = 1n; for (let i = 1n; i <= BigInt(k); i++) r = r * (BigInt(n) - i + 1n) / i; return r; }, SETS11 = Number(binom(11, 5)), WAYS = binom(SETS11, LOW).toString().length;
/* ---- drawing ---- */
const dot = (g, [x, y], c, r = 18, k = 1) => g.fade(k, () => g.disc(x, y, r, c === null || c === undefined ? C.paper : c ? C.red : C.blue, c === null || c === undefined ? C.ink : '#fff', 3));
const ring = (cx, cy, R, n, turn = 0) => span(n).map(i => { const a = -Math.PI / 2 + turn + 2 * Math.PI * i / n; return [cx + R * Math.cos(a), cy + R * Math.sin(a)]; }), half = (p, q) => [(p[0] + q[0]) / 2, (p[1] + q[1]) / 2];
const six = (cx, cy, R) => { const a = ring(cx, cy, R, 3); return [a[0], half(a[0], a[1]), a[1], half(a[1], a[2]), a[2], half(a[2], a[0]), [cx, cy]]; };
const picture = (g, P, F, c, R, [cx, cy], w = 4) => F.forEach(e => { const bad = c && e.every(i => c[i] === c[e[0]]), col = bad ? c[e[0]] ? C.red : C.blue : C.line, t = bad ? w + 5 : w; if (e[0] === 1 && e[1] === 3 && e[2] === 5) g.disc(cx, cy, R / 2, null, col, t); else g.line(e.map(i => P[i]), col, t); });
// A blob around a set of points: thick rounded line.
const blob = (g, pts, col, w = 44) => { g.line([...pts, pts[0]], col, w); if (pts.length > 2) g.area(pts, col); };
const thin = n => String(n).replace(/\B(?=(\d{3})+$)/g, ' ');
return {name: 'Property B', poster: 86, logic: {colourings, mono, choose, good, TRI, PATH, TWO, FOUR, FANO, FINE, FEW, SIX, GLUED, GLUE, OPENED, LINEUP, greedy, CAREFUL, TEN, KNOWN, LOW, NEWLOW, HIGH, SETS11, WAYS}, scenes: [
  /* 1 */ [22, 'Two colours', (g, s) => {
    const P = ring(208, 236, 118, 3), t = Math.floor(s / 1.6), c = [1, 0, t % 2]; TRI.forEach(([a, b], i) => { const bad = s > 6.4 && c[a] === c[b]; g.fade(go(s, 1 + i * .4, 1.4 + i * .4), () => g.line([P[a], P[b]], bad ? c[a] ? C.red : C.blue : C.line, bad ? 11 : 5)); }); P.forEach((p, i) => dot(g, p, s > [3, 4, 6.4][i] ? c[i] : null, 25, go(s, .6, 1))); g.fade(go(s, 9, 9.5), () => g.text(208, 344, 'one line has only one colour', 19, C.red));
    g.say(on(s, .3), 320, 36, 'Colour each point red or blue.', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'There are three points and three lines. Each line is a **set** of two points.', {tone: 'blue'}], [6.4, 'Goal: every set gets **both** colours. The third point spoils it each time!', {tone: 'red'}], [13.5, 'Two of three points must match. So a triangle is impossible.', {tone: 'gold'}]], {x: 520, top: 84, w: 226, gap: 15});
  }],
  /* 2 */ [22, 'Two colours', (g, s) => {
    const A = [[70, 200], [150, 120], [230, 200]], B = [[290, 120], [290, 210], [366, 120], [366, 210]], a = [0, 1, 0], b = [1, 0, 1, 0]; PATH.forEach(([i, j]) => g.line([A[i], A[j]], C.line, 5)); TWO.forEach(([i, j]) => g.line([B[i], B[j]], C.line, 5)); A.forEach((p, i) => dot(g, p, s > 3 + i * .5 ? a[i] : null, 21)); B.forEach((p, i) => dot(g, p, s > 5 + i * .4 ? b[i] : null, 21)); g.fade(go(s, 7, 7.5), () => { g.tick(150, 262, 14); g.tick(328, 262, 14); }); g.fade(go(s, 12.5, 13), () => { g.text(208, 338, 'm(2) = 3', 30, C.brown); });
    g.say(on(s, .3), 320, 36, 'With only two pairs it always works.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Two pairs can share a point, or not. Both times there is a good colouring.', {tone: 'green'}], [8, 'So with pairs, you need at least $3$ sets to make it impossible.', {tone: 'blue'}], [12.5, 'We write $m(2)=3$: the smallest number of sets of size $2$ that can’t be coloured.', {tone: 'gold'}]], {x: 522, top: 82, w: 224, gap: 15});
  }],
  /* 3 */ [23, 'Sets of three', (g, s) => {
    const c = [208, 252], P = six(...c, 158); g.fade(go(s, 1, 1.5), () => picture(g, P, FOUR, s > 9 ? FINE : null, 158, c)); P.slice(0, 6).forEach((p, i) => dot(g, p, s > 6 + i * .5 ? FINE[i] : null, 20, go(s, .6, 1))); g.fade(go(s, 10, 10.5), () => g.tick(208, 250, 18));
    g.say(on(s, .3), 320, 36, 'Now every set has three points.', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'Here are four sets: the three sides and the circle.', {tone: 'blue'}], [6, 'This colouring is good: no set is all red or all blue.', {tone: 'green'}], [11.5, 'We say the family has **Property B**. The B is for **Felix Bernstein**, who used it in 1908.', {tone: 'gold'}]], {x: 522, top: 84, w: 224, gap: 15});
  }],
  /* 4 */ [25, 'Sets of three', (g, s) => {
    const c = [208, 250], P = six(...c, 164), i = Math.floor(Math.max(0, s - 4) * 7), t = i % 128, col = s > 4 ? TESTS[t] : null; g.fade(go(s, .8, 1.3), () => picture(g, P, FANO, col, 164, c)); P.forEach((p, j) => dot(g, p, col ? col[j] : null, 19, go(s, .6, 1))); if (s > 4) g.text(208, 384, 'colouring ' + Math.min(128, i + 1) + ' of 128', 19, C.soft);
    g.say(on(s, .3), 320, 36, 'Seven points and seven sets', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'This is the **Fano plane**: six lines and a circle, three points each.', {tone: 'blue'}], [6, 'Try all $2^7=128$ colourings.', {tone: 'gold'}], [12, 'Each time at least one set has a single colour. There is no good colouring!', {tone: 'red'}], [18.5, 'So $m(3)\\le7$. Are six sets enough too?', {tone: 'green'}]], {x: 524, top: 78, w: 222, gap: 13});
  }],
  /* 5 */ [26, 'Sets of three', (g, s) => {
    const P = ring(206, 222, 128, 7), k = go(s, 9, 11), Q = P.map((p, i) => i > 4 ? [mix(p[0], half(P[5], P[6])[0], k), mix(p[1], half(P[5], P[6])[1], k)] : p), hue = ['rgba(47,110,170,.16)', 'rgba(200,120,30,.18)', 'rgba(20,110,90,.16)', 'rgba(110,70,150,.16)', 'rgba(190,60,40,.13)', 'rgba(110,130,40,.18)'], c = s > 15 ? OPENED : null, w = go(s, 1.2, 1.8); g.fade(w, () => SIX.forEach((e, i) => blob(g, e.map(j => Q[j]), hue[i], 26))); Q.forEach((p, i) => { dot(g, p, c ? c[i] : null, 17, go(s, .6, 1)); if (!c) g.fade(go(s, .6, 1), () => g.text(p[0], p[1], i + 1, 18, C.ink)); }); if (s > 4 && s < 9) [5, 6].forEach(i => g.halo(on(s, 4, 9), ...P[i], 27, s, C.rust)); g.fade(go(s, 17, 17.5), () => g.text(206, 384, 'every set has both colours', 19, C.deep));
    g.say(on(s, .3), 320, 36, 'Six sets of three can always be coloured.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Six sets hold at most $6\\cdot3=18$ pairs of points. Seven points have $21$ pairs.', {tone: 'blue'}], [7, 'So two points never meet, like $6$ and $7$ here. Glue them together!', {tone: 'gold'}], [13, 'Repeat until six points are left. Those few cases a computer can test: all are good.', {tone: 'green'}], [20.5, 'So $m(3)=7$.', {tone: 'red'}]], {x: 522, top: 72, w: 228, gap: 11});
  }],
  /* 6 */ [23, 'The question', (g, s) => {
    const w = s < 7 ? 0 : s < 13 ? 1 : 2; years(g, on(s, .2), ['1908', '1961', '2014', '2026'], s < 7 ? 0 : s < 13 ? 1 : s < 17.5 ? 2 : 3); KNOWN.forEach((v, i) => g.fade(go(s, 2 + i * .5, 2.5 + i * .5) * (i < 3 || s > 13 ? 1 : 0), () => { const x = 74 + i * 88; g.box(x - 36, 128, 72, 92, i === 3 ? C.gold : C.mint, i === 3 ? C.brown : C.teal, 7, 2.5); g.text(x, 156, 'm(' + (i + 1) + ')', 18, C.soft); g.text(x, 194, v, 27, C.ink); })); if (s < 13) g.fade(go(s, 4, 4.5), () => { g.box(302, 128, 72, 92, C.paper, C.line, 7, 2); g.text(338, 156, 'm(4)', 18, C.soft); g.text(338, 194, '?', 27, C.red); });
    g.say(on(s, .3), 320, 36, 'A long hunt for small numbers', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, '1908: Bernstein colours infinite families of sets.', {tone: 'blue'}], [7, '1961: **Paul Erdős** and **András Hajnal** ask for the smallest families.', {tone: 'gold'}], [13, '2014: **Patric Östergård** finds $m(4)=23$ with a huge computer search.', {tone: 'green'}], [17.5, '2026: $m(5)$ is still unknown.', {tone: 'red'}]], {x: 512, top: 74, w: 238, gap: 11, bottom: 374});
  }],
  /* 7 */ [25, 'The question', (g, s) => {
    g.say(on(s, .3), 320, 42, 'What we want to know', {tone: 'big', size: 23, w: 600});
    g.say(on(s, 1.6), 320, 108, 'A family has **Property B** if its points can be coloured red and blue so that every set has both colours.', {tone: 'blue', size: 19.5, w: 590});
    g.say(on(s, 8), 320, 196, '$m(n)$: the smallest number of sets with $n$ points each that do **not** have Property B.', {tone: '', size: 19.5, w: 590});
    g.say(on(s, 14), 320, 284, 'How big is $m(n)$ for $n\\ge5$? And what is $m(5)$?', {tone: 'gold', size: 21, w: 590});
    g.say(on(s, 19.5), 320, 362, 'Both questions are **open**.', {tone: 'red', size: 20, w: 400});
  }],
  /* 8 */ [25, 'Bounds from both sides', (g, s) => {
    const t = Math.floor(Math.max(0, s - 2) / 1.5), roll = dice(11 + t), c = span(15).map(() => roll() < .5 ? 1 : 0); span(3).forEach(j => { const y = 122 + j * 68, e = c.slice(j * 5, j * 5 + 5), bad = new Set(e).size === 1; g.box(44, y - 27, 320, 54, bad ? C.blush : C.paper, bad ? C.red : C.line, 26, bad ? 4 : 2); e.forEach((v, i) => dot(g, [80 + i * 62, y], s > 2 ? v : null, 18)); }); g.fade(go(s, 8, 8.5), () => { g.text(204, 324, '5 coins, all equal: 2 ways of 32', 19, C.ink); g.text(204, 356, 'chance 1/16', 23, C.brown); });
    g.say(on(s, .3), 320, 36, 'Few sets? Let a coin decide.', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'Throw a coin for every point: red or blue.', {tone: 'blue'}], [7.5, 'A set of $5$ points gets a single colour with chance $\\frac2{32}=\\frac1{16}$.', {tone: 'gold'}], [13, 'With fewer than $16$ sets, the bad chances add up to less than $1$. So some colouring is good!', {tone: 'green'}], [20, 'In general $m(n)\\ge2^{n-1}$.', {tone: 'red'}]], {x: 522, top: 70, w: 226, gap: 11});
  }],
  /* 9 */ [22, 'Bounds from both sides', (g, s) => {
    const c = [208, 246], P = six(...c, 150), t = i => 6 + i * 1.7, now = LINEUP.findLastIndex((_, i) => s >= t(i)); g.fade(go(s, .8, 1.3), () => picture(g, P, FOUR, null, 150, c)); LINEUP.forEach((p, i) => { dot(g, P[p], s > t(i) + .4 ? CAREFUL[p] : null, 21, go(s, .6, 1)); g.fade(go(s, 2 + i * .3, 2.4 + i * .3), () => g.text(...P[p], i + 1, 19, s > t(i) + .4 ? '#fff' : C.ink)); }); if (now >= 0 && s < t(5) + 1.6) g.halo(1, ...P[LINEUP[now]], 30, s, C.rust);
    g.say(on(s, .3), 320, 36, 'A more careful way than coins', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Put the points in a random order.', {tone: 'blue'}], [5.5, 'Colour each one red. But if a set would become all red, choose blue.', {tone: 'gold'}], [11.5, 'So an all-red set can never appear. All-blue sets are rare too.', {tone: 'green'}], [17, 'The best bounds today use this idea.', {tone: 'red'}]], {x: 522, top: 78, w: 224, gap: 13});
  }],
  /* 10 */ [23, 'Bounds from both sides', (g, s) => {
    const P = ring(206, 216, 124, 5), c = [1, 0, 1, 0, 1], bad = TEN.find(e => e.every(i => c[i])), i = Math.floor(Math.max(0, s - 6.5) / .5); if (s > 6.5 && i < 10) blob(g, TEN[i].map(j => P[j]), 'rgba(47,110,170,.22)', 30); if (s > 13) blob(g, bad.map(j => P[j]), 'rgba(190,60,40,.25)', 34); P.forEach((p, j) => dot(g, p, s > 12 ? c[j] : null, 20)); if (s > 6.5) g.text(206, 376, Math.min(10, i + 1) + ' of 10 sets', 19, C.soft);
    g.say(on(s, .3), 320, 36, 'Many sets? Then it fails for sure.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Take $5$ points. With two colours, one colour is used at least $3$ times.', {tone: 'blue'}], [6.5, 'Now take **all** sets of three: there are $10$.', {tone: 'gold'}], [12, 'Then some set has a single colour, whatever you do.', {tone: 'red'}], [16.5, 'The same with $9$ points gives $126$ sets of five. But better examples exist.', {tone: 'green'}]], {x: 522, top: 74, w: 226, gap: 12});
  }],
  /* 11 */ [24, 'Bounds from both sides', (g, s) => {
    const X = v => 40 + v * 5.6; g.line([[X(0), 210], [X(60), 210]], C.soft, 3); [0, 10, 20, 30, 40, 50, 60].forEach(v => { g.line([[X(v), 203], [X(v), 217]], C.soft, 2.5); g.text(X(v), 236, v, 17, C.soft); }); const k = go(s, 2, 3.5), k2 = go(s, 6.5, 8); g.box(X(0), 176, (X(LOW) - X(0)) * k, 26, C.blush, C.red, 3, 2); g.box(X(60) - (X(60) - X(HIGH)) * k2, 176, (X(60) - X(HIGH)) * k2, 26, C.blush, C.red, 3, 2); if (s > 11) g.box(X(LOW), 176, X(HIGH) - X(LOW), 26, C.gold, C.brown, 3, 2); g.fade(go(s, 3.5, 4), () => g.text(X(LOW), 156, LOW, 21, C.red)); g.fade(go(s, 8, 8.5), () => g.text(X(HIGH), 156, HIGH, 21, C.red)); g.fade(go(s, 11.5, 12), () => { g.text(206, 104, 'm(5) is in the gold part', 21, C.brown); }); g.fade(go(s, 16, 16.5), () => { g.line([[X(NEWLOW), 172], [X(NEWLOW), 206]], C.blue, 4.5); g.arrow([X(NEWLOW), 300], [X(NEWLOW), 252], C.blue, 4); g.text(X(NEWLOW), 320, '35: announced', 19, C.blue); });
    g.say(on(s, .3), 320, 36, 'Where is $m(5)$?', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, '2024: **Grill** and **Linzmayer** show $m(5)\\ge32$. Up to $31$ sets always work.', {tone: 'green'}], [6.5, 'A known example has $51$ sets and no good colouring.', {tone: 'red'}], [11, 'So $m(5)$ is one of the numbers $32$ to $51$.', {tone: 'gold'}], [16, 'November 2026: a team in Shanghai announces $m(5)\\ge35$. This is still being checked.', {tone: 'blue'}]], {x: 522, top: 70, w: 230, gap: 11});
  }],
  /* 12 */ [23, 'Why it is hard', (g, s) => {
    const r = dice(3), P = ring(130, 190, 92, 11); g.fade(go(s, .8, 1.3), () => { span(Math.min(32, Math.floor(Math.max(0, s - 1.5) * 6))).forEach(j => { const e = []; while (e.length < 5) { const v = Math.floor(r() * 11); if (!e.includes(v)) e.push(v); } if (j > Math.floor((s - 1.5) * 6) - 3) blob(g, e.sort((a, b) => a - b).map(i => P[i]), 'rgba(47,110,170,.16)', 16); }); P.forEach(p => dot(g, p, null, 11)); g.text(130, 310, '11 points', 18, C.soft); }); g.fade(go(s, 3, 3.5), () => { g.text(310, 130, '462', 28, C.blue); g.text(310, 158, 'sets of five', 17.5, C.soft); }); g.fade(go(s, 7.5, 8), () => { g.text(310, 218, WAYS + ' digits', 25, C.red); g.text(310, 246, 'for the number', 17, C.soft); g.text(310, 268, 'of families', 17, C.soft); });
    g.say(on(s, .3), 320, 36, 'Far too many families', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'Take only $11$ points. There are $462$ sets of five points.', {tone: 'blue'}], [7.5, 'Choose $32$ of them. The number of ways has $' + WAYS + '$ digits!', {tone: 'red'}], [13, 'And you don’t know how many points you need.', {tone: 'gold'}], [17.5, 'So trying everything is hopeless.', {tone: 'green'}]], {x: 522, top: 84, w: 222, gap: 14});
  }],
  /* 13 */ [22, 'Why it is hard', (g, s) => {
    const X = n => 60 + (n - 1) * 62, Y = v => 350 - Math.log2(v) * 32, up = n => n * n * 2 ** n; g.line([[X(1), 350], [X(6), 350]], C.soft, 2.5); g.line([[X(1), 350], [X(1), 78]], C.soft, 2.5); span(6).forEach(i => g.text(X(i + 1), 372, i + 1, 17, C.soft)); g.grow(span(6).map(i => [X(i + 1), Y(2 ** i)]), go(s, 1.6, 3.4), C.teal, 4); g.fade(go(s, 3.4, 3.9), () => g.text(X(5.4), Y(2 ** 4.4) + 26, 'low', 19, C.deep)); KNOWN.forEach((v, i) => g.fade(go(s, 5 + i * .5, 5.4 + i * .5), () => { g.disc(X(i + 1), Y(v), 9, C.gold, C.brown, 2.5); g.text(X(i + 1) + (i ? -6 : 16), Y(v) - 20, v, 18, C.brown); })); g.fade(go(s, 8.5, 9), () => { g.line([[X(5), Y(LOW)], [X(5), Y(HIGH)]], C.red, 9); g.text(X(5) + 26, Y(41), '?', 26, C.red); }); g.text(76, 80, 'sets (each step doubles)', 17, C.soft, 'left');
    g.say(on(s, .3), 320, 36, 'How fast does $m(n)$ grow?', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'Green: $2^{n-1}$ from the coins. It doubles at every step.', {tone: 'green'}], [6, 'Gold: the true values we know. They lie higher.', {tone: 'gold'}], [11, 'From above, $m(n)$ is at most about $n^2\\,2^n$. The true growth is unknown too.', {tone: 'red'}]], {x: 522, top: 84, w: 222, gap: 14});
  }],
  /* 14 */ [20, 'Why it is hard', (g, s) => {
    const c = [208, 246], P = six(...c, 158), t = Math.floor(s / 1.2) % 128, col = TESTS[(t * 37 + 21) % 128]; picture(g, P, FANO, s > 1 ? col : null, 158, c); P.forEach((p, j) => dot(g, p, s > 1 ? col[j] : null, 19));
    g.say(on(s, .3), 320, 36, 'The problem in one picture', {tone: 'big', size: 22, w: 610});
    g.stack(s, [[1.4, 'Two colours, and both in every set.', {tone: ''}], [4.5, 'How few sets make this impossible?', {tone: 'gold'}], [8, 'Known: $1$, $3$, $7$, $23$ for sets of size $1$ to $4$.', {tone: 'green'}], [12.5, 'For size $5$ the answer is open.', {tone: 'red'}]], {x: 520, top: 86, w: 224, gap: 15});
  }]
]};
});
