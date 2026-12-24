longFilms.add('other-09-partial', K => {
const {span, sum, C, go, mix, on, card, spot} = K;
/* ---- words, prices, rings ---- */
const windows = (w, n) => span(w.length - n + 1).map(i => w.slice(i, i + n)), fine = (w, n) => new Set(w).size === n, fact = n => n > 0 ? n * fact(n - 1) : 1;
const price = (a, b) => span(a.length + 1).find(k => a.slice(k) === b.slice(0, a.length - k)), turn = (o, k = 1) => o.slice(k) + o.slice(0, k), ring = o => turn(o, o.indexOf('1'));
const THREE = '123121321', FOUR = '123412314231243121342132413214321', stops = (w, n) => span(w.length - n + 1).filter(i => fine(w.slice(i, i + n), n)), HEX = ['123', '231', '312', '213', '132', '321'];
const PATH = stops(FOUR, 4).map(i => FOUR.slice(i, i + 4)), RINGS = [...new Set(PATH.map(ring))].map(r => { const first = PATH.find(o => ring(o) === r); return span(4).map(k => turn(first, k)); });
const LOW = n => fact(n) + fact(n - 1) + fact(n - 2) + n - 3, HIGH = n => LOW(n) + fact(n - 3), OLD = n => sum(span(n).map(i => fact(i + 1))), JOBS = [4, 23, 5, 1];
// Houston's word with 872 digits, packed: each letter is a run of steps of price 1 and then one dearer step.
const PACK = {a: [5, 2], b: [3, 2], c: [1, 2], d: [2, 2], e: [5, 3]}, CODE = 'aaabaaaaceaaaaeaaaaeaaaabbddcaaaabbaaaacdaaaadadaabbdaaaadacaaabaaaacbbaaaaccaaacdacbaaaaccabaabaaaacdaaaadcaabaabdabaaaacbaaaaccaaaabdcabaaaaca', STEPS = [...CODE].flatMap(c => [...Array(PACK[c][0]).fill(1), PACK[c][1]]).concat(1);
const SIX = STEPS.reduce((w, k) => w + [...w.slice(-6, -6 + k)].reverse().join(''), '123456'), GOOD = stops(SIX, 6), USED = span(867).map(i => fine(SIX.slice(i, i + 6), 6)), GAPS = [1, 2, 3].map(k => STEPS.filter(v => v === k).length);
const SEVEN = [[5913, 'old recipe'], [5908, 'Egan, 2018'], [5907, 'Coanda, 2019'], [5906, 'Egan and Houston, 2019'], [5905, 'Teodorescu, 2026']], TABLE = [[1, 1], [2, 3], [3, 9], [4, 33], [5, 153], [6, 872]];
/* ---- drawing ---- */
const HUE = {1: [C.sand, C.rust], 2: [C.sky, C.blue], 3: [C.mint, C.teal], 4: [C.lilac, C.plum], 5: [C.blush, C.red], 6: ['#e9efc9', '#7a8a2a']}, INK = [C.blue, C.rust, C.plum, C.teal, C.red, '#7a8a2a'], digit = (g, x, y, z, d) => card(g, x, y, z, d, ...HUE[d], C.ink), thin = n => String(n).replace(/\B(?=(\d{3})+$)/g, ' ');
const word = (g, w, x, y, z, {k = () => 1, wrap = 99, gap = z} = {}) => [...w].forEach((d, i) => g.fade(k(i), () => digit(g, x + (i % wrap + .5) * z, y + (Math.floor(i / wrap) + .5) * gap, z - 4, d)));
const label = (g, x, y, t, fill, edge, w = 58, size = 19) => { g.box(x - w / 2, y - 16, w, 32, fill, edge, 7, 2); g.text(x, y + 1, t, size, C.ink); };
const seat = (r, k, R = 40) => { const [x, y] = [76 + (r % 3) * 128, r < 3 ? 144 : 304]; return [[x, y - R], [x + R - 2, y], [x, y + R], [x - R + 2, y]][k]; };
const rings = (g, {show = () => 1, done = () => 1} = {}) => RINGS.forEach((R, r) => g.fade(show(r), () => { const [x, y] = [76 + (r % 3) * 128, r < 3 ? 144 : 304]; g.disc(x, y, 40, null, r < 3 ? C.sky : C.gold, 5); R.forEach((o, k) => { const p = seat(r, k), d = done(r * 4 + k); g.box(p[0] - 22, p[1] - 12, 44, 24, d ? (r < 3 ? '#dbe6f7' : '#fdf0d3') : C.paper, d ? (r < 3 ? C.blue : C.brown) : C.line, 5, 1.8); g.text(...p, o, 16.5, d ? C.ink : C.soft); }); }));
return {name: 'One word with all orders: what is known', poster: 134, logic: {price, turn, ring, THREE, FOUR, HEX, PATH, RINGS, JOBS, SIX, GOOD, GAPS, SEVEN, TABLE, low: [3, 4, 5, 6, 7].map(LOW), high: [4, 5, 6, 7].map(HIGH), old: [5, 6, 7].map(OLD)}, scenes: [
  /* 1 */ [21, 'What is known', (g, s) => {
    TABLE.forEach(([n, v], i) => g.fade(go(s, 1.6 + i * .6, 2 + i * .6), () => { const x = 74 + (i % 3) * 126, y = 108 + Math.floor(i / 3) * 84; g.box(x - 54, y - 32, 108, 64, C.mint, C.teal, 8, 2.5); g.text(x, y - 13, 'n = ' + n, 16.5, C.soft); g.text(x, y + 13, v, 24, C.ink); })); g.fade(go(s, 9, 9.6), () => { g.box(40, 260, 332, 66, C.gold, C.brown, 8, 2.5); g.text(206, 280, 'n = 7', 17, C.brown); g.text(206, 306, 'between 5 900 and 5 905', 22, C.ink); });
    g.say(on(s, .3), 320, 36, 'How short can a word with all orders be?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, '$S(n)$ is the shortest length for $n$ digits. Six values are known.', {tone: 'green'}], [9, 'For $n=7$ only six numbers are left.', {tone: 'gold'}], [13.5, 'Two questions: why can’t a word be shorter? And how do you find short ones?', {tone: 'blue'}]], {x: 520, top: 80, w: 230, gap: 15});
  }],
  /* 2 */ [23, 'Step 1: a map of orders', (g, s) => {
    const row = (y, a, b, at, tone) => { const c = price(a, b), z = 40, w = a + b.slice(b.length - c); g.fade(go(s, at, at + .5), () => word(g, a, 34, y, z)); [...b.slice(b.length - c)].forEach((d, i) => g.fade(go(s, at + 1 + i * .5, at + 1.4 + i * .5), () => { digit(g, 34 + (3 + i + .5) * z, y + z / 2, z - 4, d); g.box(34 + (3 + i) * z + 1, y + 1, z - 2, z - 2, null, C.ink, 6, 3); })); g.fade(go(s, at + 2, at + 2.5), () => { g.text(376, y + 21, 'price ' + c, 21, tone, 'right'); g.text(34, y + 60, a + ' to ' + b, 18, C.soft, 'left'); }); return w; }; row(86, '123', '231', 2, C.deep); row(186, '231', '123', 8.5, C.rust); row(286, '312', '213', 13.5, C.rust);
    g.say(on(s, .3), 320, 36, 'What does it cost to reach the next order?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'You stand at $123$. One new digit, $1$, gives $231$. The price is $1$.', {tone: 'green'}], [8.5, 'The way back costs more: from $231$ to $123$ you need $2$ digits.', {tone: 'gold'}], [15, 'The price is the number of **new digits**. The rest is shared.', {tone: 'blue'}]], {x: 522, top: 80, w: 224, gap: 15});
  }],
  /* 3 */ [23, 'Step 1: a map of orders', (g, s) => {
    const P = HEX.map((_, i) => { const a = i * Math.PI / 3 - Math.PI / 2; return [206 + 118 * Math.cos(a), 196 + 100 * Math.sin(a)]; }), at = [3, 4.5, 6, 8, 9.5]; at.forEach((t, i) => { const [a, b] = [P[i], P[i + 1]], d = Math.hypot(b[0] - a[0], b[1] - a[1]), u = [(b[0] - a[0]) / d, (b[1] - a[1]) / d], k = go(s, t, t + .8), c = price(HEX[i], HEX[i + 1]); if (k > 0) { const e = [a[0] + u[0] * (34 + (d - 68) * k), a[1] + u[1] * (30 + (d - 60) * k)]; g.arrow([a[0] + u[0] * 32, a[1] + u[1] * 26], e, c > 1 ? C.rust : C.teal, 4); const m = [(a[0] + b[0]) / 2 - 206, (a[1] + b[1]) / 2 - 196], f = 1.24; g.fade(k, () => g.text(206 + m[0] * f, 196 + m[1] * f, c, 21, c > 1 ? C.rust : C.deep)); } }); HEX.forEach((o, i) => label(g, ...P[i], o, s > (i ? at[i - 1] + .8 : 1.6) ? C.mint : C.paper, C.teal)); g.fade(go(s, 13, 13.6), () => { g.text(206, 340, '3 + 1 + 1 + 2 + 1 + 1 = 9', 24, C.ink); });
    g.say(on(s, .3), 320, 32, 'Every word is a route through all the orders.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'The six orders of $1,2,3$ are six towns. The numbers are the prices.', {tone: 'blue'}], [7, 'Green steps cost $1$, orange steps cost $2$.', {tone: 'gold'}], [13, 'The first order needs $3$ digits. Then add all prices: $9$ digits.', {tone: 'green'}], [18, 'Short word means **cheap route**.']], {x: 524, top: 72, w: 220, gap: 13});
  }],
  /* 4 */ [23, 'Step 2: why not shorter', (g, s) => {
    const k = Math.min(3, Math.floor(Math.max(0, s - 3) / 1.6)); rings(g, {show: r => r ? go(s, 9.5 + r * .3, 10 + r * .3) : go(s, 1.6, 2.1), done: i => i <= k}); if (s > 3 && s < 9.5) g.halo(1, ...seat(0, k), 30, s);
    g.say(on(s, .3), 320, 36, 'Now four digits. Steps of price 1 run in rings.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'A step of price $1$ moves the first digit to the end: $1234$, $2341$, $3412$, $4123$.', {tone: 'blue'}], [7.5, 'After four steps you are back. So these orders form a **ring**.', {tone: 'blue'}], [11.5, 'The $24$ orders make $6$ rings of $4$.', {tone: 'gold'}], [15.5, 'When a ring is full, a cheap step only leads to an old order. That digit is **wasted**.', {tone: 'red'}]], {x: 528, top: 70, w: 214, gap: 12});
  }],
  /* 5 */ [24, 'Step 2: why not shorter', (g, s) => {
    rings(g, {done: i => i < 12 ? s > 2 + i * .55 : s > 13}); if (s > 1.6 && s < 9) { const i = Math.min(11, Math.floor(Math.max(0, s - 2) / .55)); g.halo(1, ...seat(i >> 2, i % 4), 29, s); } [0, 1].forEach(i => g.fade(go(s, 9 + i * .4, 9.5 + i * .4), () => g.hop([104 + i * 128, 116], [176 + i * 128, 116], 15, 1, C.rust, 3.5))); g.fade(go(s, 9.8, 10.3), () => g.hop([316, 192], [92, 192], 18, 1, C.rust, 3.5));
    g.say(on(s, .3), 320, 36, 'Leaving a full ring costs 2.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'From $4123$ the cheapest way out costs $2$. It leads to $2314$, in a new ring.', {tone: 'blue'}], [9, 'But three such exits bring you back to the first ring. These three rings form a **tour**.', {tone: 'gold'}], [16, 'To see all $6$ rings you need a second tour. The change wastes one more digit.', {tone: 'red'}]], {x: 528, top: 72, w: 214, gap: 14});
  }],
  /* 6 */ [25, 'Step 2: why not shorter', (g, s) => {
    const T = ['for the first order', 'for the other orders', 'for leaving full rings', 'for a second tour'], F = [[C.sky, C.blue], [C.mint, C.teal], [C.gold, C.brown], [C.blush, C.red]]; JOBS.forEach((v, i) => g.fade(go(s, 2 + i * 3, 2.6 + i * 3), () => { const y = 100 + i * 52; g.box(40, y - 21, 66, 42, ...F[i], 7, 2.5); g.text(73, y, v, 23, C.ink); g.text(124, y, T[i], 18.5, C.ink, 'left'); })); g.fade(go(s, 14.5, 15), () => { g.line([[40, 292], [370, 292]], C.ink, 3); g.text(73, 322, sum(JOBS), 29, C.deep); g.text(124, 322, 'digits at least', 19, C.ink, 'left'); });
    g.say(on(s, .3), 320, 36, 'Count the digits, by their job.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'Each new digit can do only **one** of these jobs.', {tone: 'blue'}], [5, 'There are $23$ more orders. And $5$ full rings must be left. The last one can stay.', {tone: 'gold'}], [14.5, 'So every word for four digits has at least $33$ digits.', {tone: 'green'}], [19, 'The recipe reaches $33$. So $S(4)=33$, **proved**.', {tone: 'green'}]], {x: 520, top: 74, w: 230, gap: 13});
  }],
  /* 7 */ [23, 'Step 2: why not shorter', (g, s) => {
    g.say(on(s, .3), 320, 36, 'The same count works for every number $n$.', {w: 610, size: 20.5, tone: 'bare'});
    g.say(on(s, 1.6), 320, 94, '$S(n)\\ \\ge\\ n!+(n-1)!+(n-2)!+n-3$', {w: 560, size: 24, tone: 'green'});
    [[4, 33, '33'], [5, 152, '153'], [6, 867, '872'], [7, 5884, '?']].forEach(([n, a, b], i) => g.fade(go(s, 5 + i * .8, 5.5 + i * .8), () => { const y = 184 + i * 40; g.text(60, y, 'n = ' + n, 18, C.blue); g.text(190, y, thin(a), 21, C.ink); g.text(320, y, b, 21, b === '?' ? C.red : C.deep); })); g.fade(go(s, 4.4, 5), () => { g.text(190, 150, 'this limit', 17, C.soft); g.text(320, 150, 'true S(n)', 17, C.soft); });
    g.stack(s, [[5, 'For $n=4$ it is exact. Later a small gap opens.', {tone: 'blue'}], [10.5, 'The proof was posted in 2011 on an internet forum, by somebody without a name!', {tone: 'gold'}], [16.5, 'In 2018 Robin Houston, Jay Pantone and Vince Vatter wrote it down carefully.', {tone: 'green'}]], {x: 516, top: 142, w: 236, gap: 12});
  }],
  /* 8 */ [23, 'Step 3: shorter words', (g, s) => {
    SEVEN.forEach(([v, t], i) => { const a = [1.6, 5, 11, 13.5, 16][i]; g.fade(go(s, a, a + .5), () => { const y = 96 + i * 50, w = 30 + (v - 5900) * 11; g.box(24, y - 18, w, 36, i ? C.mint : C.blush, i ? C.teal : C.red, 5, 2); g.text(24 + w + 10, y, thin(v), 19, C.ink, 'left'); g.text(24 + w + 72, y, t, 16.5, C.soft, 'left'); }); }); g.fade(go(s, 2, 2.5), () => g.text(190, 350, 'length for n = 7 (bars start at 5 900)', 16.5, C.soft));
    g.say(on(s, .3), 320, 36, 'The other side: build short words for 7 digits.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'The old recipe gives $5913$.', {tone: 'red'}], [5, '**Greg Egan** linked the tours in a smarter way, using an idea of Aaron Williams.', {tone: 'green'}], [11, 'Then people and computers removed one digit at a time.', {tone: 'blue'}], [17, 'Since August 2026 the record is $5905$.', {tone: 'gold'}]], {x: 526, top: 76, w: 216, gap: 13});
  }],
  /* 9 */ [22, 'Step 3: shorter words', (g, s) => {
    g.say(on(s, .3), 320, 36, 'Egan’s words are short for every $n$ from 7 on.', {w: 610, size: 20.5, tone: 'bare'});
    g.say(on(s, 1.6), 320, 94, '$S(n)\\ \\le\\ n!+(n-1)!+(n-2)!+(n-3)!+n-3$', {w: 600, size: 22, tone: 'green'});
    g.fade(go(s, 6, 6.6), () => { const X = v => 60 + (v - 5880) * 15; g.line([[X(5880), 218], [X(5915), 218]], C.line, 3); [[5884, 'limit', C.red], [5908, 'Egan', C.deep]].forEach(([v, t, c]) => { g.disc(X(v), 218, 9, c, '#fff', 2); g.text(X(v), 188, thin(v), 19, c); g.text(X(v), 248, t, 17, c); }); g.span(go(s, 8, 9), [X(5884), 272], [X(5908), 272]); });
    g.say(on(s, 9), 300, 318, 'The two sides differ by just $(n-3)!$. For $n=7$ that is $24$.', {w: 440, tone: 'gold'}); g.say(on(s, 14), 320, 389, 'Compared with $7!=5040$ this is tiny. But the exact value stays hidden.', {w: 560, tone: 'blue'});
  }],
  /* 10 */ [23, 'Step 4: six digits', (g, s) => {
    const cell = 7.9, cols = 44, n = Math.floor(872 * go(s, 2, 12)); span(n).forEach(i => { const d = +SIX[i]; g.box(24 + (i % cols) * cell, 82 + Math.floor(i / cols) * 13, cell - 1, 11.5, HUE[d][1], null, 1); }); g.text(198, 366, n + ' digits', 22, C.ink);
    g.say(on(s, .3), 320, 36, 'Here is Houston’s word. Each colour is a digit.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'It has $872$ digits, one less than the recipe.', {tone: 'green'}], [7, 'Houston gave the $720$ towns to a program for travel routes.', {tone: 'blue'}], [12.5, 'It starts from random routes and improves them. It hit $872$ in run number $9228$.', {tone: 'gold'}], [18.5, 'A lucky find, but easy to check!']], {x: 524, top: 76, w: 220, gap: 13});
  }],
  /* 11 */ [23, 'Step 4: six digits', (g, s) => {
    const cell = 7.9, cols = 44, n = Math.floor(867 * go(s, 1.6, 9)); let c = 0; span(n).forEach(i => { if (USED[i]) c++; g.box(24 + (i % cols) * cell, 82 + Math.floor(i / cols) * 11, cell - 1, 9.8, USED[i] ? C.teal : C.gold, null, 1); }); g.text(198, 324, 'found: ' + c + ' of 720', 22, C.deep); g.fade(go(s, 13, 13.6), () => g.text(198, 362, '6 + 575 · 1 + 141 · 2 + 3 · 3 = 872', 19, C.ink));
    g.say(on(s, .3), 320, 36, 'Check it: slide a window of width 6.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Green: this window is one of the $720$ orders. Gold: some digit repeats.', {tone: 'green'}], [8.5, 'All $720$ orders appear, each exactly once.', {tone: 'green'}], [13, 'So count the prices: $575$ steps cost $1$, $141$ cost $2$, and $3$ cost $3$.', {tone: 'blue'}], [18, 'This shows $S(6)\\le872$.', {tone: 'gold'}]], {x: 524, top: 76, w: 220, gap: 13});
  }],
  /* 12 */ [23, 'Step 4: six digits', (g, s) => {
    const X = v => 58 + (v - 866) * 46; g.line([[30, 176], [390, 176]], C.line, 3); span(7).forEach(i => { const v = 867 + i, lost = v < 872; g.fade(go(s, 1 + i * .15, 1.4 + i * .15), () => { g.disc(X(v), 176, 17, v === 872 ? C.mint : C.paper, v === 872 ? C.teal : C.line, 2.5); g.text(X(v), 212, v, 17.5, C.ink); if (lost) g.fade(go(s, 7 + i * .5, 7.4 + i * .5), () => g.cross(X(v), 176, 9)); if (v === 872) g.fade(go(s, 11, 11.5), () => g.tick(X(v), 176, 10)); }); }); g.fade(go(s, 11.5, 12), () => g.text(206, 286, 'S(6) = 872', 33, C.deep));
    g.say(on(s, .3), 320, 36, 'Could $871$ digits be enough?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'The counting limit only excludes words below $867$.', {tone: 'blue'}], [7, 'Large computer searches close the gap. They split the routes into many cases and exclude all.', {tone: 'red'}], [12.5, 'In November 2026 a proof by **Jakub Halfar** was checked completely by the proof program Lean.', {tone: 'green'}]], {x: 522, top: 74, w: 226, gap: 13});
  }],
  /* 13 */ [22, 'What is still open', (g, s) => {
    const X = i => 58 + i * 60; span(6).forEach(i => g.fade(go(s, 1.6 + i * .2, 2 + i * .2), () => { g.disc(X(i), 128, 21, C.gold, C.brown, 2.5); g.text(X(i), 128, '?', 22, C.brown); g.text(X(i), 168, thin(5900 + i), 17, C.ink); })); [[8, '46 134', '46 173'], [9, '408 470', '408 689']].forEach(([n, a, b], i) => g.fade(go(s, 11 + i, 11.5 + i), () => { const y = 262 + i * 44; g.text(40, y, 'n = ' + n, 18, C.blue, 'left'); g.text(222, y, a, 20, C.ink, 'right'); g.text(246, y, 'to', 17, C.soft); g.text(276, y, b, 20, C.ink, 'left'); }));
    g.say(on(s, .3), 320, 36, 'Seven digits: one of these six numbers.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Halfar’s searches also show $S(7)\\ge5900$. This check needed thousands of hours of computing.', {tone: 'blue'}], [7, 'Nobody has found $5904$.', {tone: 'gold'}], [11, 'For larger $n$ the gap grows. These numbers are from December 2026.', {tone: 'red'}], [16.5, 'They may improve at any time.']], {x: 524, top: 74, w: 220, gap: 13});
  }],
  /* 14 */ [19, 'What is still open', (g, s) => {
    g.say(on(s, .2), 320, 36, 'The idea and the gap', {tone: 'big', size: 23, w: 500});
    K.list(g, s, [[['count the digits', 'by their job'], true], [['short words from', 'clever routes'], true], [['the exact rule', 'for every n'], false]], {x: 56, y: 112, gap: 98, from: 1.2, each: 3, size: 20});
    g.say(on(s, 1.6), 480, 112, 'It gives a limit from below for every $n$.', {w: 270, tone: 'blue'}); g.say(on(s, 4.6), 480, 210, 'They give a limit from above for every $n$.', {w: 270, tone: 'green'}); g.say(on(s, 7.6), 480, 308, 'Unknown. Already $S(7)$ is open.', {w: 270, tone: 'red'});
    g.say(on(s, 11.5), 320, 388, 'A single digit fewer would already be big news.', {w: 580, tone: 'gold'});
  }]
]};
});
