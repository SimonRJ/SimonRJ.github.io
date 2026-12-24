longFilms.add('other-19-problem', K => {
const {span, sum, C, go, mix, on, years} = K;
/* ---- a walk is a list of points; each letter is one step ---- */
const MOVE = {R: [1, 0], U: [0, 1], L: [-1, 0], D: [0, -1]}, DIRS = Object.values(MOVE), same = (p, q) => p[0] === q[0] && p[1] === q[1], add = (p, d) => [p[0] + d[0], p[1] + d[1]], trail = t => [...t].reduce((w, c) => [...w, add(w.at(-1), MOVE[c])], [[0, 0]]), fresh = w => w.every((p, i) => w.every((q, j) => i >= j || !same(p, q)));
const walks = n => { let all = [[[0, 0]]]; for (let i = 0; i < n; i++) all = all.flatMap(w => DIRS.map(d => add(w.at(-1), d)).filter(p => !w.some(q => same(p, q))).map(p => [...w, p])); return all; };
const count = n => { if (!n) return 1; const size = 2 * n + 3, seen = new Uint8Array(size * size), mid = (n + 1) * size + n + 1; let c = 0; const f = (at, k) => { if (!k) { c++; return; } seen[at] = 1; for (const d of [1, -1, size, -size]) if (!seen[at + d]) f(at + d, k - 1); seen[at] = 0; }; seen[mid] = 1; f(mid + 1, n - 1); return 4 * c; };
const COUNTS = span(15).map(count), FOUR = walks(4), LOOPS = walks(3).filter(w => Math.abs(w[3][0]) + Math.abs(w[3][1]) === 1), LONG = trail('RRUULURRRDDDDRDDLLLLULDLLUUURULUU'), TRAP = trail('ULLDDDRRRULLU'), OPEN = trail('URRDDDLLLDLLU'), WHOLE = trail('RURRDRUU'), CUT = 4, PARTA = trail('RRUL'), PARTB = trail('DDRR'), CLASH = PARTA.concat(PARTB.slice(1).map(p => add(p, PARTA.at(-1))));
const CHAIN = trail('RRURDRRUULLULURRRDRURR').map(p => [p[0] - 4, p[1] - 2]), free = w => DIRS.map(d => add(w.at(-1), d)).filter(p => !w.some(q => same(p, q)));
const MU = 2.63815853032790, POWER = 11 / 32, HONEY = Math.sqrt(2 + Math.SQRT2), LOW = 2.62, OLD = 2.662342426, NEW = 2.6586513, STEPS79 = '10194710293557466193787900071923676', FACTOR = COUNTS.map((c, n) => c / MU ** n), FIT = 1.21;
// Honeycomb: every corner has a left and a right neighbour, and one straight up or down.
const hexNext = ([i, j]) => [[i - 1, j], [i + 1, j], (i + j) % 2 === 0 ? [i, j + 1] : [i, j - 1]], HEXWALK = [...'RVRRVLVLLLVLLVRVL'].reduce((w, c) => [...w, hexNext(w.at(-1))['LRV'.indexOf(c)]], [[-1, -1]]);
/* ---- drawing ---- */
const at = (cx, cy, z) => p => [cx + p[0] * z, cy - p[1] * z], net = (g, A, a, b, c, d, r = 2.4) => { for (let i = a; i <= b; i++) for (let j = c; j <= d; j++) g.disc(...A([i, j]), r, C.line); };
const path = (g, w, A, k = 1, wide = 6, colour = C.teal) => { g.grow(w.map(A), k, colour, wide); g.disc(...A(w[0]), wide * 1.35, C.gold, C.brown, wide > 3 ? 2.5 : 1); }, head = (g, w, A, k, r = 8, colour = C.deep) => { const t = Math.min(w.length - 1, k * (w.length - 1)), i = Math.min(w.length - 2, Math.floor(t)), a = A(w[i]), b = A(w[i + 1]); g.disc(mix(a[0], b[0], t - i), mix(a[1], b[1], t - i), r, colour, '#fff', 2); };
const thin = n => String(n).replace(/\B(?=(\d{3})+$)/g, ' ');
return {name: 'Self-avoiding walks', poster: 16, logic: {trail, fresh, walks, count, COUNTS, FOUR, LOOPS, LONG, TRAP, OPEN, WHOLE, CUT, PARTA, PARTB, CLASH, CHAIN, free, MU, POWER, HONEY, LOW, OLD, NEW, STEPS79, FACTOR, FIT, HEXWALK, hexNext}, scenes: [
  /* 1 */ [20, 'Never the same point twice', (g, s) => {
    const A = at(156, 220, 40), k = go(s, 2, 14); net(g, A, -3, 5, -3, 3); path(g, LONG, A, k, 7); if (k > 0) head(g, LONG, A, k); g.fade(go(s, 14.5, 15), () => g.text(206, 368, LONG.length - 1 + ' steps, and no point twice', 19, C.deep));
    g.say(on(s, .3), 320, 36, 'Go for a walk on a grid.', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'Each step goes right, left, up or down to the next point.', {tone: 'blue'}], [7, 'One rule: you may **never** visit a point twice.', {tone: 'red'}], [12.5, 'This is a **self-avoiding walk**.', {tone: 'gold'}]], {x: 520, top: 90, w: 226, gap: 16});
  }],
  /* 2 */ [22, 'Never the same point twice', (g, s) => {
    const n = s < 7.5 ? 1 : s < 14 ? 2 : 3, t = [0, 1.6, 7.5, 14][n], A = at(146, 228, 42); net(g, A, -3, 3, -3, 3); walks(n).forEach((w, i) => g.fade(.4, () => g.grow(w.map(p => { const [x, y] = A(p); return [x + (i % 5 - 2) * 1.4, y + (i % 7 - 3) * 1.4]; }), mix((n - 1) / n, 1, go(s, t + .3, t + 1.8)), C.teal, 4))); g.disc(...A([0, 0]), 10, C.gold, C.brown, 2.5); [1, 2, 3].forEach(i => g.fade(go(s, [0, 2.4, 8.4, 15][i], [0, 2.9, 8.9, 15.5][i]), () => { const y = 118 + (i - 1) * 92; g.text(344, y, i + (i > 1 ? ' steps' : ' step'), 18, C.soft); g.text(344, y + 34, COUNTS[i], 32, C.deep); }));
    g.say(on(s, .3), 320, 36, 'How many different walks are there?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'The first step has $4$ choices.', {tone: 'blue'}], [7.5, 'Then you can’t turn back. So there are $3$ choices: $4\\cdot3=12$.', {tone: 'gold'}], [14, 'Three steps: $4\\cdot3\\cdot3=36$. Easy! Does it go on like this?', {tone: 'green'}]], {x: 524, top: 88, w: 220, gap: 16});
  }],
  /* 3 */ [22, 'Never the same point twice', (g, s) => {
    LOOPS.forEach((w, i) => { const z = 50, xs = w.map(p => p[0]), ys = w.map(p => p[1]), A = at(62 + (i % 4) * 96 - (Math.min(...xs) + Math.max(...xs)) / 2 * z, 138 + Math.floor(i / 4) * 116 + (Math.min(...ys) + Math.max(...ys)) / 2 * z, z), a = A(w[3]), b = A(w[0]), k = go(s, 7 + i * .15, 7.6 + i * .15); g.grow([a, [mix(a[0], b[0], .72), mix(a[1], b[1], .72)]], k, C.red, 4); path(g, w, A, go(s, 1.4 + i * .3, 2.8 + i * .3), 5.5); }); g.fade(go(s, 13, 13.5), () => g.text(206, 344, '108 − 8 = ' + FOUR.length, 32, C.brown));
    g.say(on(s, .3), 320, 36, 'The fourth step brings a surprise.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'You would guess $36\\cdot3=108$ walks with four steps.', {tone: 'blue'}], [7, 'But these eight can’t go straight home. The start was already visited!', {tone: 'red'}], [13, 'So only $100$ walks are left.', {tone: 'gold'}], [17.5, 'The past gets in the way.', {tone: 'green'}]], {x: 524, top: 80, w: 220, gap: 14});
  }],
  /* 4 */ [20, 'Never the same point twice', (g, s) => {
    FOUR.forEach((w, i) => g.fade(go(s, 1 + i * .07, 1.3 + i * .07), () => { const z = 7.5, xs = w.map(p => p[0]), ys = w.map(p => p[1]); path(g, w, at(40 + (i % 10) * 37 - (Math.min(...xs) + Math.max(...xs)) / 2 * z, 94 + Math.floor(i / 10) * 31.5 + (Math.min(...ys) + Math.max(...ys)) / 2 * z, z), 1, 2.4); }));
    g.say(on(s, .3), 320, 36, 'All $100$ walks with four steps', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Turned and mirrored walks count as different.', {tone: 'blue'}], [7, 'We write $c_n$ for the number of walks with $n$ steps. So $c_4=100$.', {tone: 'gold'}], [13, 'What about $c_5$, $c_{10}$ or $c_{1000}$?', {tone: 'green'}]], {x: 526, top: 90, w: 216, gap: 16});
  }],
  /* 5 */ [23, 'Where it comes from', (g, s) => {
    const w = s < 12 ? 0 : s < 17 ? 1 : 2, A = p => { const i = CHAIN.indexOf(p); return [204 + p[0] * 38 + 4 * Math.sin(s * 1.6 + i * .8), 208 - p[1] * 38 + 4 * Math.cos(s * 1.3 + i * .7)]; }; years(g, on(s, .2), ['1947', '1982', '2010', '2026'], w); g.line(CHAIN.map(A), C.soft, 5); CHAIN.forEach((p, i) => g.fade(go(s, .8 + i * .1, 1.2 + i * .1), () => g.disc(...A(p), 13, i % 2 ? C.sky : C.gold, i % 2 ? C.blue : C.brown, 2.5)));
    g.say(on(s, .3), 320, 36, 'Long chains of molecules', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, '1947: **W. J. C. Orr** uses such walks as a model for **polymers**, like in plastic.', {tone: 'blue'}], [7, 'Two beads of a chain can’t be in the same place. So the chain avoids itself.', {tone: 'green'}], [12, '1982: **Bernard Nienhuis** predicts how the numbers grow.', {tone: 'gold'}], [17, '2010: a first proof, but for another grid.', {tone: 'red'}]], {x: 512, top: 72, w: 240, gap: 10, bottom: 374});
  }],
  /* 6 */ [22, 'Where it comes from', (g, s) => {
    [['n', 52], ['walks', 142], ['times the one before', 292]].forEach(([t, x]) => g.fade(go(s, 1, 1.4), () => g.text(x, 92, t, 17.5, C.soft))); span(9).forEach(i => { const n = i + 1, y = 122 + i * 28, r = COUNTS[n] / COUNTS[n - 1]; g.fade(go(s, 1.4 + i * .8, 1.8 + i * .8), () => { g.text(52, y, n, 19, C.blue); g.text(182, y, thin(COUNTS[n]), 20, C.ink, 'right'); if (i) { g.box(222, y - 10, 34 * r, 20, C.gold, C.brown, 3, 1.5); g.text(222 + 34 * r + 34, y, r.toFixed(2), 18.5, C.brown); } }); });
    g.say(on(s, .3), 320, 36, 'Look at the first numbers.', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'How many times more walks does one more step give?', {tone: 'blue'}], [8, 'From step $4$ on it is less than $3$. The factor wobbles and slowly goes down.', {tone: 'gold'}], [14, 'Does it settle down? And where?', {tone: 'green'}]], {x: 524, top: 90, w: 220, gap: 16});
  }],
  /* 7 */ [24, 'How the numbers grow', (g, s) => {
    const two = s > 13, A = at(two ? 176 : 118, two ? 218 : 266, two ? 56 : 52), w = two ? CLASH : WHOLE; net(g, A, two ? -2 : -1, two ? 3 : 5, two ? -2 : -1, two ? 2 : 3); if (!two) { path(g, w.slice(0, CUT + 1), A, go(s, 1.2, 3), 8, s > 5 ? C.teal : C.soft); g.grow(w.slice(CUT).map(A), go(s, 3, 4.6), s > 5 ? C.blue : C.soft, 8); if (s > 5) { g.halo(go(s, 5, 5.5), ...A(w[CUT]), 13, s, C.rust); g.text(188, 348, '4 steps', 19, C.deep); g.text(326, 348, '4 steps', 19, C.blue); } } else { path(g, PARTA, A, go(s, 13, 14.2), 8); g.grow(CLASH.slice(4).map(A), go(s, 14.4, 16.4), C.blue, 8); const hit = CLASH[5]; g.fade(go(s, 15.4, 15.8), () => g.cross(...A(hit), 13, C.red, 6)); g.fade(go(s, 16.4, 16.9), () => g.text(200, 356, 'glued together: not allowed', 19, C.red)); }
    g.say(on(s, .3), 320, 36, 'Cut a walk into two parts.', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'Take a walk with $8$ steps. Cut it after step $4$.', {tone: 'blue'}], [6.5, 'Both parts are good walks too. So $c_8\\le c_4\\cdot c_4$: at most $10\\,000$.', {tone: 'gold'}], [13, 'But if you glue two good walks, they may bump into each other.', {tone: 'red'}], [18.5, 'In general $c_{m+n}\\le c_m\\cdot c_n$.', {tone: 'green'}]], {x: 522, top: 74, w: 228, gap: 13});
  }],
  /* 8 */ [24, 'How the numbers grow', (g, s) => {
    const X = n => 46 + n * 24, Y = v => 352 - (v - 2.4) * 158; g.line([[46, 82], [46, 352], [392, 352]], C.soft, 2.5); [2.5, 3, 3.5, 4].forEach(v => { g.line([[41, Y(v)], [51, Y(v)]], C.soft, 2); g.text(24, Y(v), v, 17, C.soft); }); span(14).forEach(i => { const n = i + 1; g.fade(go(s, 2 + i * .45, 2.4 + i * .45), () => g.disc(X(n), Y(COUNTS[n] ** (1 / n)), 7.5, C.gold, C.brown, 2)); if (n % 2) g.text(X(n), 370, n, 17, C.soft); }); g.fade(go(s, 12, 12.5), () => { g.line([[46, Y(MU)], [390, Y(MU)]], C.red, 3); g.text(330, Y(MU) + 18, 'μ ≈ 2.638', 19, C.red); });
    g.say(on(s, .3), 320, 36, 'The numbers have a fixed growth factor.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Take the $n$-th root: $\\sqrt[n]{c_n}$. It tells you the average factor per step.', {tone: 'gold'}], [8, 'From the cutting rule you can prove: this settles down to **one** number.', {tone: 'green'}], [13.5, 'It is called $\\mu$ (say “mew”), the **connective constant**.', {tone: 'red'}], [19, 'But which number is $\\mu$ exactly?', {tone: 'blue'}]], {x: 524, top: 72, w: 226, gap: 12});
  }],
  /* 9 */ [25, 'The question', (g, s) => {
    g.say(on(s, .3), 320, 42, 'What we want to know', {tone: 'big', size: 23, w: 600});
    g.say(on(s, 1.6), 320, 104, '$c_n$: the number of self-avoiding walks with $n$ steps on the square grid.', {tone: 'blue', size: 19.5, w: 594});
    g.say(on(s, 6.5), 320, 176, 'What is $\\mu=\\lim_{n\\to\\infty}\\sqrt[n]{c_n}$ exactly?', {tone: 'gold', size: 21, w: 500});
    g.say(on(s, 12), 320, 262, 'And is there a number $A$, so that $c_n$ gets closer and closer to $A\\cdot\\mu^n\\cdot n^{11/32}$ in comparison?', {tone: '', size: 19.5, w: 590});
    g.say(on(s, 19), 320, 352, 'Both are **open**. Nobody has a fast formula for $c_n$.', {tone: 'red', size: 19.5, w: 560});
  }],
  /* 10 */ [23, 'What we know', (g, s) => {
    const a = 31, A = ([i, j]) => [206 + i * a * .866, 232 + j * a * 1.5 + ((i + j) % 2 === 0 ? a / 4 : -a / 4)]; for (let i = -6; i <= 6; i++) for (let j = -3; j <= 2; j++) { if (i < 6) g.line([A([i, j]), A([i + 1, j])], C.line, 2.5); if ((i + j) % 2 === 0 && j < 2) g.line([A([i, j]), A([i, j + 1])], C.line, 2.5); } const k = go(s, 2.5, 9); path(g, HEXWALK, A, k, 6.5); if (k > 0) head(g, HEXWALK, A, k, 8); g.fade(go(s, 13, 13.5), () => g.text(206, 372, 'μ = √(2 + √2) ≈ ' + HONEY.toFixed(3), 23, C.brown));
    g.say(on(s, .3), 320, 36, 'On a honeycomb it is solved!', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'Here every corner has only three neighbours.', {tone: 'blue'}], [6.5, 'Nienhuis predicted the exact growth factor in 1982.', {tone: 'gold'}], [12, '2010: **Hugo Duminil-Copin** and **Stanislav Smirnov** prove it.', {tone: 'green'}], [18, 'So far their trick doesn’t work on the square grid.', {tone: 'red'}]], {x: 522, top: 78, w: 228, gap: 13});
  }],
  /* 11 */ [23, 'What we know', (g, s) => {
    const X = v => 34 + (v - 2.61) * 5600, up = s < 13.5 ? OLD : mix(OLD, NEW, go(s, 13.5, 14.5)); g.line([[X(2.61), 228], [X(2.67), 228]], C.soft, 3); span(7).forEach(i => { const v = 2.61 + i / 100; g.line([[X(v), 221], [X(v), 235]], C.soft, 2.5); g.text(X(v), 254, v.toFixed(2), 16.5, C.soft); }); g.fade(go(s, 1.6, 2), () => { g.box(X(LOW), 190, X(up) - X(LOW), 28, C.gold, C.brown, 4, 2.5); g.text(X(LOW), 172, '2.62', 19, C.blue); g.text(X(up), 172, up === OLD ? '2.6623' : s > 14.5 ? '2.6587' : '', 19, C.red); g.text(X(up), 146, s < 13.5 ? '2022' : '2026', 17, C.soft); }); g.fade(go(s, 7.5, 8), () => { g.arrow([X(MU), 318], [X(MU), 266], C.deep, 4.5); g.text(X(MU), 338, 'μ ≈ 2.638158530', 22, C.deep); });
    g.say(on(s, .3), 320, 36, 'On the square grid: only limits', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'It is proved that $\\mu$ lies in the gold part.', {tone: 'gold'}], [7, 'Computers estimate $\\mu$ to more than ten digits. But an estimate is not a proof.', {tone: 'green'}], [13.5, 'November 2026: **Tejasvi Singh Tomar** lowers the upper limit. It is a new **preprint**.', {tone: 'red'}], [19.5, 'An exact formula is not known.', {tone: 'blue'}]], {x: 522, top: 72, w: 232, gap: 11});
  }],
  /* 12 */ [23, 'What we know', (g, s) => {
    const X = n => 32 + n * 24, Y = v => 346 - v * 72; g.line([[36, 346], [392, 346]], C.soft, 2.5); span(14).forEach(i => { const n = i + 1, h = FACTOR[n] * go(s, 1.6 + i * .3, 2.2 + i * .3); g.box(X(n) - 8.5, Y(h), 17, 346 - Y(h), C.sky, C.blue, 2, 1.8); if (n % 2) g.text(X(n), 364, n, 17, C.soft); }); if (s > 12) g.grow(span(53).map(i => { const n = 1 + i / 4; return [X(n), Y(FIT * n ** POWER) - 3]; }), go(s, 12, 14.5), C.red, 5); g.text(112, 122, 'cₙ divided by μⁿ', 19, C.blue); g.fade(go(s, 14.5, 15), () => g.text(282, 92, 'A · n to the power 11/32', 18.5, C.red));
    g.say(on(s, .3), 320, 36, 'What is left when you take $\\mu^n$ away?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Divide $c_n$ by $\\mu^n$. A small extra factor is left.', {tone: 'blue'}], [7, 'It grows very slowly. By what rule?', {tone: 'gold'}], [12, 'The prediction from physics is $n^{11/32}$. It fits very well!', {tone: 'red'}], [17.5, 'But nobody could prove it so far.', {tone: 'green'}]], {x: 524, top: 80, w: 222, gap: 14});
  }],
  /* 13 */ [23, 'Why it is hard', (g, s) => {
    const A = at(160, 194, 30), x = mix(-2.6, 5.6, go(s, 8, 15)), w = LONG; net(g, A, -4, 7, -3, 3, 1.8); g.line(w.map(A), s > 7.5 ? C.line : C.teal, 5); if (s > 7.5) { w.slice(1).forEach((p, i) => { const q = w[i], a = Math.min(p[0], q[0]), b = Math.max(p[0], q[0]); if (b <= x) g.line([A(p), A(q)], C.teal, 5); else if (a < x) { g.line([A([a, p[1]]), A([x, p[1]])], C.teal, 5); g.disc(...A([x, p[1]]), 6.5, C.gold, C.brown, 2); } }); g.line([A([x, 3.6]), A([x, -3.6])], C.rust, 3.5); } g.fade(go(s, 1.8, 2.3), () => { const [a, b] = [STEPS79.slice(0, 17), STEPS79.slice(17)]; g.text(206, 326, thin(a), 19, C.brown); g.text(206, 350, b.replace(/(\d{3})(?=\d)/g, '$1 '), 19, C.brown); });
    g.say(on(s, .3), 320, 36, 'Counted up to $79$ steps', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, '$c_{79}$ has $35$ digits. One by one, with a billion walks per second, you would need over $10^{17}$ years.', {tone: 'red'}], [8, '2013: **Iwan Jensen** speeds up a trick. Slide a line across. Remember only how walks cross it.', {tone: 'gold'}], [15.5, 'Even so, each extra step costs more memory.', {tone: 'blue'}]], {x: 520, top: 74, w: 234, gap: 13});
  }],
  /* 14 */ [22, 'Why it is hard', (g, s) => {
    [[OPEN, 118, 1.4], [TRAP, 312, 7]].forEach(([w, cx, t], i) => { const z = 31, xs = w.map(p => p[0]), ys = w.map(p => p[1]), A = at(cx - (Math.min(...xs) + Math.max(...xs)) / 2 * z, 206 + (Math.min(...ys) + Math.max(...ys)) / 2 * z, z), k = go(s, t, t + 4), e = A(w.at(-1)); path(g, w, A, k, 6); if (k > 0) head(g, w, A, k, 7.5); g.fade(go(s, t + 4.2, t + 4.7), () => { free(w).forEach(p => { const q = A(p); g.arrow(e, [mix(e[0], q[0], .8), mix(e[1], q[1], .8)], C.blue, 4.5); }); if (!free(w).length) g.cross(...e, 12, C.red, 5); g.text(cx, 338, free(w).length ? free(w).length + ' ways to go on' : 'no way out!', 20, free(w).length ? C.blue : C.red); }); });
    g.say(on(s, .3), 320, 36, 'A walk remembers its whole past.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Both walks have $13$ steps. Can they go on?', {tone: 'blue'}], [6.5, 'The first is free. The second has trapped itself!', {tone: 'red'}], [13, 'You can’t see this from the last step. You must know **all** visited points.', {tone: 'gold'}], [18.5, 'That is why simple formulas fail.', {tone: 'green'}]], {x: 524, top: 78, w: 224, gap: 13});
  }],
  /* 15 */ [20, 'Why it is hard', (g, s) => {
    const A = at(156, 220, 40), k = go(s, .5, 13); net(g, A, -3, 5, -3, 3); path(g, LONG, A, k, 7, C.blue); if (k > 0) head(g, LONG, A, k);
    g.say(on(s, .3), 320, 36, 'The problem in one picture', {tone: 'big', size: 22, w: 610});
    g.stack(s, [[1.4, 'Walk on a grid. Never visit a point twice.', {tone: ''}], [4.5, 'The number of walks starts $4,12,36,100,284,\\dots$', {tone: 'green'}], [8.5, 'Each step multiplies it by about $2.638$.', {tone: 'gold'}], [12, 'The exact factor and the exact law are open.', {tone: 'red'}]], {x: 520, top: 80, w: 226, gap: 15});
  }]
]};
});
