longFilms.add('other-05-problem', K => {
const {span, sum, C, go, mix, on, years} = K;
/* ---- rules are pairs [first, later]; an order is a word that obeys every rule ---- */
const orders = (names, rules) => { const out = [], free = (w, x) => rules.every(([a, b]) => b !== x || w.includes(a)); (function next(w) { if (w.length === names.length) { out.push(w); return; } [...names].forEach(x => { if (!w.includes(x) && free(w, x)) next(w + x); }); })(''); return out; };
const before = (L, x, y) => L.filter(w => w.indexOf(x) < w.indexOf(y)).length, pairs = names => [...names].flatMap((x, i) => [...names].slice(i + 1).map(y => [x, y])), best = (L, names) => Math.max(...pairs(names).map(([x, y]) => { const n = before(L, x, y); return Math.min(n, L.length - n) / L.length; })), place = (L, x) => sum(L.map(w => w.indexOf(x) + 1)) / L.length;
const V = [['a', 'b']], THREE = orders('abc', V), N = [['a', 'c'], ['b', 'c'], ['b', 'd']], FIVE = orders('abcd', N), ASK = pairs('abcd').map(([x, y]) => [x, y, before(FIVE, x, y)]), MEAN = [...'abcd'].map(x => [x, place(FIVE, x)]);
// A guessing game on 10 orders: a before b before c, and d before e. Each question and the orders that are left.
const GAME = [['a', 'b'], ['b', 'c'], ['d', 'e']], TEN = orders('abcde', GAME), SECRET = 'adbec', PLAY = (() => { const steps = [[TEN, null]]; let L = TEN; while (L.length > 1) { const q = pairs('abcde').map(([x, y]) => [x, y, before(L, x, y)]).filter(p => p[2] && p[2] < L.length).sort((p, r) => Math.abs(p[2] * 2 - L.length) - Math.abs(r[2] * 2 - L.length))[0], yes = SECRET.indexOf(q[0]) < SECRET.indexOf(q[1]); L = L.filter(w => (w.indexOf(q[0]) < w.indexOf(q[1])) === yes); steps.push([L, [q[0], q[1], yes]]); } return steps; })();
// Smallest best share for all different rule books on 2, 3, 4 and 5 things (without the fixed orders), and how many of them have exactly one third.
const SMALL = [[2, 1, 0], [3, 4, 1], [4, 15, 2], [5, 62, 3]], CUBE = [['2', '2'], ['3', '48'], ['4', '1 680 384'], ['5', '14 807 804 035 657 359 360']], BOUNDS = [['1984: Kahn and Saks', 3 / 11], ['1995: Brightwell, Felsner, Trotter', (5 - Math.sqrt(5)) / 10], ['the goal', 1 / 3]];
/* ---- drawing ---- */
const HUE = {a: [C.sky, C.blue], b: [C.sand, C.rust], c: [C.mint, C.teal], d: [C.lilac, C.plum], e: [C.blush, C.red]};
const job = (g, x, y, n, z = 46, k = 1, lit = 0) => g.fade(k, () => { g.box(x - z / 2, y - z / 2, z, z, ...HUE[n], 6, lit ? 5 : 2.5); g.text(x, y + 1, n, Math.max(16.5, z * .5), C.ink); }), row = (g, w, x, y, z, gap, k = 1, lit = '') => [...w].forEach((n, i) => job(g, x + i * gap, y, n, z, k, lit.includes(n)));
const rule = (g, a, b, k = 1, r = 27, c = C.soft) => { if (k <= 0) return; const d = Math.hypot(b[0] - a[0], b[1] - a[1]), u = [(b[0] - a[0]) / d, (b[1] - a[1]) / d]; g.arrow([a[0] + u[0] * r, a[1] + u[1] * r], [a[0] + u[0] * mix(r + 2, d - r, k), a[1] + u[1] * mix(r + 2, d - r, k)], c, 4); };
// The scale from 0 to 1 with the fair zone in gold.
const scale = (g, y, k = 1) => { const X = v => 44 + 330 * v; g.fade(k, () => { g.box(X(0), y, 330, 24, C.paper, C.line, 4); g.box(X(1 / 3), y, 110, 24, C.gold, C.brown, 0, 2); [[0, '0'], [1 / 3, '⅓'], [2 / 3, '⅔'], [1, '1']].forEach(([v, t]) => g.text(X(v), y + 42, t, 19, C.soft)); }); return X; };
return {name: 'The 1/3–2/3 conjecture', poster: 152, logic: {orders, before, pairs, best, place, V, THREE, N, FIVE, ASK, MEAN, GAME, TEN, SECRET, PLAY, SMALL, CUBE, BOUNDS}, scenes: [
  /* 1 */ [22, 'Orders with rules', (g, s) => {
    const T = {a: 'sock', b: 'shoe', c: 'hat'}, at = {a: [80, 130], b: [210, 130], c: [330, 130]}; [...'abc'].forEach((n, i) => { job(g, ...at[n], n, 54, go(s, 1.2 + i * .5, 1.7 + i * .5)); g.fade(go(s, 1.2 + i * .5, 1.7 + i * .5), () => g.text(at[n][0], 178, T[n], 19, C.soft)); }); rule(g, at.a, at.b, go(s, 3, 3.8), 32); THREE.forEach((w, i) => { const k = go(s, 7.5 + i * .9, 8 + i * .9); row(g, w, 150, 232 + i * 58, 44, 56, k); g.fade(k, () => g.text(100, 232 + i * 58, i + 1, 20, C.soft)); });
    g.say(on(s, .3), 320, 36, 'In which order do you get dressed?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'One rule: the sock $a$ comes before the shoe $b$. The arrow shows it.', {tone: 'blue'}], [7.5, 'The hat $c$ can go anywhere. So there are three orders.', {tone: 'gold'}], [14, 'Rules like this are called a **partial order**. We write $a\\lt b$.', {tone: 'green'}]], {x: 520, top: 84, w: 226, gap: 15});
  }],
  /* 2 */ [23, 'Orders with rules', (g, s) => {
    const at = {a: [58, 120], b: [58, 250], c: [160, 120], d: [160, 250]}; [...'abcd'].forEach((n, i) => job(g, ...at[n], n, 50, go(s, 1 + i * .4, 1.4 + i * .4))); N.forEach(([a, b], i) => rule(g, at[a], at[b], go(s, 3 + i * .7, 3.7 + i * .7), 31)); FIVE.forEach((w, i) => row(g, w, 236, 104 + i * 58, 38, 43, go(s, 7.5 + i * 1.1, 8 + i * 1.1)));
    g.say(on(s, .3), 320, 36, 'Four things and three rules', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'The rules are $a\\lt c$, $b\\lt c$ and $b\\lt d$.', {tone: 'blue'}], [7.5, 'An order that obeys every rule is a **linear extension**. Here there are $5$.', {tone: 'gold'}], [15, 'Some pairs have no rule, like $a$ and $b$. They can stand either way.', {tone: 'green'}]], {x: 526, top: 86, w: 214, gap: 15});
  }],
  /* 3 */ [24, 'The best question', (g, s) => {
    const cur = PLAY.findLastIndex((_, i) => s >= 5 + i * 3.6 - 3.6) , i = Math.max(0, cur), [L, q] = PLAY[i]; TEN.forEach((w, j) => { const x = 40 + Math.floor(j / 5) * 186, y = 118 + (j % 5) * 50, inn = L.includes(w); g.fade(go(s, .8 + j * .12, 1.1 + j * .12) * (inn ? 1 : .18), () => row(g, w, x, y, 30, 34)); if (inn && L.length === 1) g.box(x - 21, y - 21, 178, 42, null, C.deep, 6, 3.5); }); if (q) g.fade(go(s, 5 + i * 3.6 - 3.6, 5.4 + i * 3.6 - 3.6), () => g.text(200, 376, q[0] + ' before ' + q[1] + '?  ' + (q[2] ? 'yes' : 'no'), 21, C.rust)); g.text(200, 78, L.length === 1 ? 'found!' : L.length + ' orders left', 19, C.deep);
    g.say(on(s, .3), 320, 36, 'I think of one order. You ask questions.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'The rules are $a\\lt b\\lt c$ and $d\\lt e$. That leaves $10$ orders.', {tone: 'blue'}], [5, 'You may ask: does $x$ come before $y$? Each answer removes some orders.', {tone: 'gold'}], [14.5, 'This is what a computer does when it **sorts** things.', {tone: 'green'}], [19.5, 'So good questions save time!', {tone: 'blue'}]], {x: 522, top: 74, w: 224, gap: 12});
  }],
  /* 4 */ [24, 'The best question', (g, s) => {
    const show = s < 8 ? [['a', 'd'], 8] : [['a', 'b'], 24], [x, y] = show[0], n = before(FIVE, x, y), k = s < 8 ? go(s, 1.4, 2) : go(s, 8, 8.6); FIVE.forEach((w, i) => { const yes = w.indexOf(x) < w.indexOf(y); row(g, w, 90, 112 + i * 52, 38, 44, 1, x + y); g.fade(k, () => g.text(300, 112 + i * 52, yes ? x + ' before ' + y : y + ' before ' + x, 19, yes ? C.deep : C.rust)); }); g.fade(k, () => g.text(200, 372, n + ' against ' + (5 - n), 23, C.ink));
    g.say(on(s, .3), 320, 36, 'Which question is fair?', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'Ask about $a$ and $d$: the answers split $4$ against $1$. You can almost guess it.', {tone: 'red'}], [8, 'Ask about $a$ and $b$: $2$ against $3$. That is much better.', {tone: 'green'}], [14, 'The best question splits the orders into two halves. But often no question does.', {tone: 'gold'}]], {x: 520, top: 84, w: 226, gap: 15});
  }],
  /* 5 */ [24, 'The best question', (g, s) => {
    const X = scale(g, 330, go(s, 7, 7.6)); ASK.forEach(([x, y, n], i) => g.fade(go(s, 1.6 + i * .7, 2.1 + i * .7), () => { const h = 92 + i * 36; g.text(44, h, 'p(' + x + ', ' + y + ')', 19, C.ink, 'left'); g.box(118, h - 12, 180, 24, C.paper, C.line, 4); g.box(118, h - 12, 180 * n / 5, 24, C.sky, C.blue, 4, 2); g.text(312, h, n + '/5', 19, n > 1 && n < 4 ? C.deep : C.soft, 'left'); })); [[2, 2.4], [3, 3.4], [4, 4.4], [5, 5.4]].forEach(([n], i) => g.fade(go(s, 8.5 + i * .3, 9 + i * .3), () => g.disc(X(n / 5), 342, 9, n === 2 || n === 3 ? C.deep : C.red, '#fff', 2.5)));
    g.say(on(s, .3), 320, 36, 'A number for every pair', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, '$p(x,y)$ is the share of the orders where $x$ comes before $y$.', {tone: 'blue'}], [7, 'Close to $0$ or $1$: you nearly know the answer. The question is wasted.', {tone: 'red'}], [13, 'Gold: between $\\frac13$ and $\\frac23$. Such a pair is called **balanced**.', {tone: 'gold'}], [18.5, 'Here $a,b$ is balanced: $\\frac25$.', {tone: 'green'}]], {x: 524, top: 74, w: 222, gap: 12});
  }],
  /* 6 */ [23, 'The best question', (g, s) => {
    THREE.forEach((w, i) => row(g, w, 60, 110 + i * 58, 44, 52, go(s, .8 + i * .3, 1.2 + i * .3))); const X = scale(g, 320, go(s, 3, 3.6)); [['a', 'c', 6], ['b', 'c', 9]].forEach(([x, y, t], i) => g.fade(go(s, t - 4, t - 3.5), () => { const n = before(THREE, x, y); g.text(296, 130 + i * 76, 'p(' + x + ', ' + y + ') = ' + (n === 2 ? '⅔' : '⅓'), 22, i ? C.rust : C.blue); g.disc(X(n / 3), 332, 11, i ? C.rust : C.blue, '#fff', 3); }));
    g.say(on(s, .3), 320, 36, 'Why one third?', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'Sock, shoe and hat again: three orders.', {tone: 'blue'}], [6, 'Three can’t be halved. Every useful question splits them $2$ against $1$.', {tone: 'gold'}], [12, 'So nobody can promise more than $\\frac13$ for the smaller side.', {tone: 'red'}], [17, 'But can we always reach $\\frac13$?', {tone: 'green'}]], {x: 520, top: 80, w: 226, gap: 13});
  }],
  /* 7 */ [24, 'Where it comes from', (g, s) => {
    const w = s < 7.5 ? 0 : s < 13.5 ? 1 : s < 18.5 ? 2 : 3; years(g, on(s, .2), ['1968', '1975', '1984', '2026'], w); const A = 'ecadb', B = 'abcde', t = go(s, 2, 6); [...A].forEach((n, i) => job(g, mix(64 + i * 66, 64 + B.indexOf(n) * 66, t), 190 + (i % 2 ? -1 : 1) * 60 * Math.sin(Math.PI * t), n, 50, go(s, .8, 1.3)));
    g.say(on(s, .3), 320, 36, 'A question about sorting', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, '1968: **Sergey Kislitsyn** asks the question in a short paper.', {tone: 'blue'}], [7.5, 'Around 1975: **Michael Fredman** finds the same question. Later **Nati Linial** does too.', {tone: 'gold'}], [13.5, '1984: **Kahn** and **Saks** prove a weaker version.', {tone: 'green'}], [18.5, '2026: two proofs are announced.', {tone: 'red'}]], {x: 512, top: 70, w: 240, gap: 11, bottom: 374});
  }],
  /* 8 */ [25, 'The question', (g, s) => {
    g.say(on(s, .3), 320, 42, 'What we want to know', {tone: 'big', size: 23, w: 600});
    g.say(on(s, 1.6), 320, 108, 'Take finitely many things and some rules. At least one pair has no rule, not even through others.', {tone: 'blue', size: 19.5, w: 590});
    g.say(on(s, 8), 320, 196, 'All orders that obey the rules have the same chance. $p(x,y)$ is the chance that $x$ comes before $y$.', {tone: '', size: 19.5, w: 590});
    g.say(on(s, 14.5), 320, 288, 'Is there always a pair with $\\;\\frac13\\le p(x,y)\\le\\frac23\\,$?', {tone: 'gold', size: 21, w: 590});
    g.say(on(s, 19.5), 320, 370, 'This is the $\\frac13$–$\\frac23$ conjecture.', {tone: 'green', size: 20, w: 480});
  }],
  /* 9 */ [23, 'What is known', (g, s) => {
    g.fade(go(s, 1.2, 1.6), () => { g.text(70, 86, 'things', 18, C.blue); g.text(190, 86, 'rule books', 18, C.ink); g.text(322, 86, 'exactly ⅓', 18, C.rust); g.line([[28, 104], [386, 104]], C.line, 2); }); SMALL.forEach(([n, m, e], i) => g.fade(go(s, 2 + i * 1.4, 2.5 + i * 1.4), () => { const y = 134 + i * 44; g.text(70, y, n, 22, C.blue); g.text(190, y, m, 22, C.ink); g.text(322, y, e, 22, C.rust); })); g.fade(go(s, 9, 9.5), () => { g.line([[28, 306], [386, 306]], C.line, 2); g.text(206, 334, 'below ⅓:  none', 22, C.deep); });
    g.say(on(s, .3), 320, 36, 'Try all small cases.', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'A computer lists all rule books, up to renaming. For each it finds the best question.', {tone: 'blue'}], [9, 'The smaller side is never below $\\frac13$. And only a few cases have exactly $\\frac13$.', {tone: 'green'}], [15.5, 'Others went up to $13$ things, and a preprint up to $14$. Still no exception!', {tone: 'gold'}]], {x: 522, top: 84, w: 222, gap: 15});
  }],
  /* 10 */ [23, 'What is known', (g, s) => {
    BOUNDS.forEach(([t, v], i) => g.fade(go(s, 1.6 + i * 4.5, 2.1 + i * 4.5), () => { const y = 122 + i * 92, k = go(s, 1.8 + i * 4.5, 3 + i * 4.5); g.text(36, y - 16, t, 18, C.ink, 'left'); g.box(36, y, 345, 34, C.paper, C.line, 5); g.box(36, y, 345 * v * 3 * k, 34, i === 2 ? C.gold : C.mint, i === 2 ? C.brown : C.teal, 5, 2.5); g.text(50, y + 18, i === 2 ? '⅓ = 0.3333…' : v.toFixed(4) + '…', 19, C.ink, 'left'); }));
    g.say(on(s, .3), 320, 36, 'Close, but not quite', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, '1984: some question always leaves at least $\\frac3{11}$ on the smaller side.', {tone: 'green'}], [6.1, '1995: a little more, $\\frac{5-\\sqrt5}{10}$. Then no general progress for $30$ years.', {tone: 'blue'}], [13, 'September 2026: a preprint adds a tiny bit more.', {tone: ''}], [17.5, 'The step to $\\frac13$ looks small, but it is hard.', {tone: 'red'}]], {x: 522, top: 76, w: 226, gap: 12});
  }],
  /* 11 */ [23, 'Why it is hard', (g, s) => {
    const at = i => [[205, 330], [105, 250], [205, 250], [305, 250], [105, 160], [205, 160], [305, 160], [205, 84]][i], T = ['∅', 'a', 'b', 'c', 'ab', 'ac', 'bc', 'abc'], sub = (u, w) => u === '∅' || [...u].every(l => w.includes(l)); T.forEach((u, i) => T.forEach((w, j) => { if ((w === '∅' ? 0 : w.length) === (u === '∅' ? 0 : u.length) + 1 && sub(u, w)) g.fade(go(s, 1, 2) * (1 - go(s, 8.6, 9.2)), () => g.line([at(i), at(j)], C.line, 3)); })); T.forEach((w, i) => g.fade(go(s, .8 + i * .15, 1.2 + i * .15) * (1 - go(s, 8.6, 9.2)), () => { const [x, y] = at(i); g.box(x - 27, y - 17, 54, 34, C.sky, C.blue, 5, 2); g.text(x, y + 1, w, 18, C.ink); })); if (s > 9) CUBE.forEach(([n, v], i) => g.fade(go(s, 9.6 + i * 1.2, 10.1 + i * 1.2), () => { const y = 116 + i * 64; g.text(30, y, n + ' letters:', 18.5, C.blue, 'left');  3 ? 20 : 22, C.ink, 'left')===g.text(122, y, v, i === 3 ? 19 : 22, C.ink, 'left')=== 3 ? 20 : 22, C.ink, 'left'); }));
    g.say(on(s, .3), 320, 36, 'There can be far too many orders.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Example: sets of letters. The rule: smaller sets come before the sets that contain them.', {tone: 'blue'}], [9, 'Count the orders. With $5$ letters the number has $20$ digits!', {tone: 'gold'}], [15.5, 'So you can’t list them. You need an argument that works for all rules at once.', {tone: 'red'}]], {x: 522, top: 78, w: 226, gap: 14});
  }],
  /* 12 */ [25, 'Why it is hard', (g, s) => {
    const X = v => 40 + (v - 1) * 108; g.line([[X(1), 250], [X(4), 250]], C.soft, 3); span(4).forEach(i => { g.line([[X(i + 1), 243], [X(i + 1), 257]], C.soft, 3); g.text(X(i + 1), 280, i + 1, 19, C.soft); }); g.text(X(2.5), 312, 'average place in the order', 17.5, C.soft); MEAN.forEach(([n, v], i) => { const k = go(s, 2.5 + i * 1.2, 3.2 + i * 1.2); if (k <= 0) return; g.line([[X(v), 192], [X(v), 248]], HUE[n][1], 2.5, [5, 5]); job(g, X(v), 170 - (n === 'a' ? 0 : 0), n, 44, k); g.fade(k, () => g.text(X(v), 132, v.toFixed(1), 18, C.ink)); }); g.grow([[X(MEAN[1][1]), 94], [X(MEAN[0][1]), 94]], go(s, 11, 12), C.red, 5); g.fade(go(s, 12, 12.5), () => g.text(X((MEAN[0][1] + MEAN[1][1]) / 2), 74, 'close', 18, C.red));
    g.say(on(s, .3), 320, 36, 'A clever idea: the average place', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'In the $5$ orders of our example, take the average place of each thing.', {tone: 'blue'}], [9.5, 'Two things with close averages often swap. So ask about them!', {tone: 'gold'}], [15, 'Kahn and Saks turned this idea into $\\frac3{11}$.', {tone: 'green'}], [19.5, 'But averages alone lose information. They don’t reach $\\frac13$.', {tone: 'red'}]], {x: 522, top: 74, w: 224, gap: 12});
  }],
  /* 13 */ [26, 'Announced in 2026', (g, s) => {
    [['first text', 'mostly written by an AI', 'unchecked by humans when posted', C.sand, C.rust, 1.6], ['second text', 'Andres Aguilera', 'comes with computer-checked files', C.sky, C.blue, 9]].forEach(([a, b, c, f, e, t], i) => g.fade(go(s, t, t + .6), () => { const y = 96 + i * 132; g.box(34, y, 346, 112, f, e, 8, 2.5); g.text(207, y + 24, a, 18, e); g.text(207, y + 54, b, 20.5, C.ink); g.text(207, y + 84, c, 17.5, C.soft); })); g.fade(go(s, 17, 17.6), () => g.text(207, 376, 'not refereed yet', 22, C.red));
    g.say(on(s, .3), 320, 36, 'December 2026: is it solved?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, '**Steven Heilman** posts a proof made by an AI. The idea for its plan came from **Swee Hong Chan**.', {tone: 'gold'}], [9, '**Andres Aguilera** reports a stronger result: exactly which rules have $\\frac13$ as their best.', {tone: 'blue'}], [17, 'Both are only **announced**. Experts still have to check them.', {tone: 'red'}]], {x: 516, top: 78, w: 238, gap: 13});
  }],
  /* 14 */ [20, 'Announced in 2026', (g, s) => {
    const X = scale(g, 290, go(s, 1, 1.5)), t = (Math.sin(s * .8) + 1) / 2; THREE.forEach((w, i) => row(g, w, 130, 100 + i * 52, 40, 48, go(s, .6 + i * .2, 1 + i * .2))); g.disc(X(1 / 3 + t / 3), 302, 11, C.deep, '#fff', 3);
    g.say(on(s, .3), 320, 36, 'The problem in one picture', {tone: 'big', size: 22, w: 610});
    g.stack(s, [[1.4, 'Things, rules, and all orders that obey them.', {tone: ''}], [5, 'Is there always a question that leaves at least $\\frac13$ on each side?', {tone: 'gold'}], [9.5, 'Up to about $0.276$ it is proved.', {tone: 'green'}], [13, 'The full answer is announced, but not confirmed.', {tone: 'red'}]], {x: 516, top: 82, w: 230, gap: 14});
  }]
]};
});
