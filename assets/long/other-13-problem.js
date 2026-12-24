longFilms.add('other-13-problem', K => {
const {span, sum, C, go, mix, on, card, chip, years, spot, HUES} = K;
/* ---- families of sets ---- */
const meet = (a, b) => a.filter(v => b.includes(v)), same = (a, b) => a.length === b.length && a.every(v => b.includes(v)), sunflower = F => { const c = meet(F[0], F[1]); return F.every((a, i) => F.slice(i + 1).every(b => same(meet(a, b), c))); }, triples = F => F.flatMap((a, i) => F.slice(i + 1).flatMap((b, j) => F.slice(i + j + 2).map(c => [a, b, c]))), avoids = F => !triples(F).some(sunflower);
const FLOWER = [[1, 2, 3], [1, 4, 5], [1, 6, 7]], APART = [[1, 2], [3, 4], [5, 6]], BROKEN = [[1, 2, 3], [1, 2, 4], [1, 5, 6]], SIX = [[0, 1], [1, 2], [0, 2], [3, 4], [4, 5], [3, 5]], TEN = ['123', '124', '135', '146', '156', '236', '245', '256', '345', '346'].map(s => [...s].map(Number)), limit = (k, r = 3) => k ? k * (r - 1) * limit(k - 1, r) : 1;
const GREEDY = [[1, 2, 3], [4, 5, 6], [1, 4, 7], [2, 5, 8], [3, 6, 7], [1, 5, 9], [2, 6, 9]], HIT = [1, 2, 3, 4, 5, 6], BLOCKS = [0, 1, 2, 3, 4, 5, 6, 7].map(m => [m & 1, m >> 1 & 1, m >> 2]), cross = (B => { let k = 1, a = 1, b = 1; while (a <= b) { k++; a = limit(k); b = B ** k; } return k; });
const OLD = [10, 100, 1000, 1e6], pace = OLD.map(k => [k, 2 * k, Math.log2(k)]);
/* ---- drawing ---- */
const HUE = [C.rust, C.blue, C.plum], flower = (g, F, cx, cy, u, k, core = 1, size = 22) => { F.forEach((q, i) => { const a = -Math.PI / 2 + i * 2 * Math.PI / F.length, b = k(i), c = g.c; if (b <= 0) return; c.save(); c.translate(cx, cy); c.rotate(a); c.beginPath(); c.ellipse((core ? .78 : 1.02) * u * b, 0, .88 * u * b * (core ? 1 : .62), .5 * u * b, 0, 0, 7); c.fillStyle = 'rgba(234,180,95,.42)'; c.fill(); c.strokeStyle = C.brown; c.lineWidth = 2.5; c.stroke(); c.restore(); g.fade(b, () => q.forEach((v, j) => { const d = a + (j ? .24 : -.24), R = (core ? 1.18 : 1.08) * u; g.text(cx + R * Math.cos(d), cy + R * Math.sin(d), v, size, HUE[i]); })); }); };
const braces = q => '{' + q.join(', ') + '}', thin = n => String(n).replace(/\B(?=(\d{3})+$)/g, ' '), YEARS = ['1960', '2019', '2026'];
const ring = (cx, cy, r) => span(3).map(i => spot(cx, cy, r, i, 3)), edgesAt = [...ring(108, 190, 62), ...ring(256, 190, 62)];
return {name: 'The sunflower conjecture: the problem', poster: 15, logic: {sunflower, avoids, FLOWER, APART, BROKEN, SIX, TEN, limit, GREEDY, HIT, BLOCKS, cross, pace}, scenes: [
  /* 1 */ [20, 'What is a sunflower?', (g, s) => {
    const cx = 166, cy = 236, u = 100; flower(g, FLOWER.map(q => q.slice(1)), cx, cy, u, i => go(s, 1.6 + i * 1.2, 2.4 + i * 1.2), 1, 26); g.fade(go(s, .6, 1.2), () => { g.disc(cx, cy, 27, C.brown); g.text(cx, cy, '1', 27, '#fff'); });
    g.say(on(s, .3), 320, 36, 'Three sets of numbers can form a flower.', {w: 600, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, '$\\{1,2,3\\},\\ \\{1,4,5\\},\\ \\{1,6,7\\}$', {size: 18}], [6, 'Any two of these sets share the number $1$, and nothing else.'], [10.4, 'The shared part is the **core**. The rest of each set is a **petal**.', {tone: 'gold'}], [15, 'Such a family is called a **sunflower**.', {tone: 'green'}]], {x: 492, top: 76, w: 272, gap: 14});
  }],
  /* 2 */ [23, 'What is a sunflower?', (g, s) => {
    const col = [[APART, 'core: empty', true], [BROKEN, 'not a sunflower', false]]; col.forEach(([F, t, yes], q) => { const x = 164 + q * 312, a = 5 + q * 5.4; F.forEach((A, i) => g.fade(go(s, a + i * .4, a + .4 + i * .4), () => { A.forEach((v, j) => chip(g, x - (A.length - 1) * 23 + j * 46, 172 + i * 46, 19, v, ...(q && v < 3 ? [C.blush, C.red] : [C.mint, C.teal]), C.ink)); })); g.fade(go(s, a + 1.6, a + 2), () => { g.text(x + 14, 306, t, 20, yes ? C.deep : C.red); yes ? g.tick(x - 62, 306, 10) : g.cross(x - 84, 306, 9); }); });
    g.say(on(s, .3), 320, 36, 'The exact rule: every pair has the **same** intersection $C$.', {w: 620, size: 20, tone: 'bare'});
    g.say(on(s, 1.6), 320, 92, '$A_i\\cap A_j=C\\quad$ for all $\\ i\\ne j$', {w: 400, size: 21, tone: 'green'});
    g.say(on(s, 7.4), 164, 372, 'Sets with nothing in common count too.', {w: 280}); g.say(on(s, 13), 476, 372, 'Two of them share $1$ and $2$, but the others share only $1$.', {w: 290, tone: 'red'});
  }],
  /* 3 */ [18, 'What is a sunflower?', (g, s) => {
    const n = 5, u = 88; flower(g, span(n).map(i => ['•', '•']), 160, 230, u, i => go(s, 1 + i * .5, 1.6 + i * .5), 1, 26); g.disc(160, 230, 24, C.brown);
    g.say(on(s, .3), 320, 36, 'Two numbers describe the game.', {w: 600, size: 20.5, tone: 'bare'});
    g.stack(s, [[2.4, '$r$ is the number of **petals**. Here $r=5$.', {tone: 'gold'}], [6.4, '$k$ is the **size** of each set. Here $k=3$: one point in the core and two in the petal.', {tone: 'blue'}], [11.6, 'How many sets can you collect before you are **forced** to have a sunflower?', {tone: 'green', size: 19}]], {x: 482, top: 84, w: 286, gap: 18});
  }],
  /* 4 */ [23, 'Try to avoid it', (g, s) => {
    SIX.forEach(([a, b], i) => g.grow([edgesAt[a], edgesAt[b]], go(s, 2 + i * .7, 2.6 + i * .7), C.rust, 5)); edgesAt.forEach((p, i) => chip(g, ...p, 17, i + 1, C.mint, C.teal, C.ink)); g.fade(go(s, 6.6, 7.2), () => g.text(182, 296, '6 sets', 25, C.deep));
    g.say(on(s, .3), 320, 36, 'Start small: sets of size 2, and no sunflower with 3 petals.', {w: 620, size: 20, tone: 'bare'});
    g.stack(s, [[2, 'Draw each set as a line between its two numbers.'], [7, 'These 6 sets avoid the sunflower.', {tone: 'green'}], [10.4, 'A sunflower would be three lines from **one point**, or three lines that never touch.', {tone: 'blue'}], [16, 'A 7th line always makes one of the two. So **6 is the most**.', {tone: 'gold'}]], {x: 496, top: 72, w: 264, gap: 13});
  }],
  /* 5 */ [21, 'Try to avoid it', (g, s) => {
    TEN.forEach((A, i) => g.fade(go(s, 1.6 + i * .3, 2 + i * .3), () => { const x = 62 + i % 5 * 74, y = 92 + Math.floor(i / 5) * 46; g.box(x - 33, y - 19, 66, 38, C.mint, C.teal, 8, 1.8); g.text(x, y, A.join(' '), 18.5); })); TEN.forEach((A, i) => g.fade(go(s, 8 + i * .15, 8.4 + i * .15), () => { const x = 62 + i % 5 * 74, y = 204 + Math.floor(i / 5) * 46; g.box(x - 33, y - 19, 66, 38, C.sky, C.blue, 8, 1.8); g.text(x, y, A.map(v => 'abcdef'[v - 1]).join(' '), 18.5); }));
    g.say(on(s, .3), 320, 36, 'With sets of size 3 you can collect at least 20.', {w: 600, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.8, 'Ten sets made of $1,\\dots,6$. Any two of them meet.', {tone: 'green'}], [8, 'Then ten more, with six **new** elements.', {tone: 'blue'}], [12, 'Among any three sets, two lie in the same half. So they are never all apart.']], {x: 524, top: 72, w: 214, gap: 13});
    g.say(on(s, 16.6), 214, 340, 'Already at size 3 it takes work to find the best family.', {w: 370, tone: 'gold'});
  }],
  /* 6 */ [23, 'Where it comes from', (g, s) => {
    years(g, on(s, .2), YEARS, 0); g.say(on(s, .3), 320, 36, 'In 1960 **Paul Erdős** and **Richard Rado** gave a first limit.', {w: 620, size: 20, tone: 'bare'});
    GREEDY.forEach((A, i) => g.fade(go(s, 1.4 + i * .25, 1.8 + i * .25), () => { const big = i < 2 && s > 4, x = i < 2 ? 78 + i * 136 : 52 + (i - 2) * 48, y = i < 2 ? 112 : 226; if (i < 2) { g.box(x - 58, y - 24, 116, 48, big ? C.sand : C.mint, big ? C.rust : C.teal, 24, big ? 3 : 2); A.forEach((v, j) => g.text(x + (j - 1) * 34, y, v, 22)); } else { g.box(x - 20, y - 48, 40, 96, C.mint, C.teal, 18, 2); A.forEach((v, j) => { const h = HIT.includes(v) && s > 9; if (h) g.disc(x, y + (j - 1) * 30, 13, C.gold, C.brown, 2); g.text(x, y + (j - 1) * 30, v, 19); }); } }));
    g.stack(s, [[2, 'Take sets that are pairwise apart, as many as you can.', {tone: 'gold'}], [5.4, 'No sunflower: so at most $r-1$ of them, with at most $k(r-1)$ elements.'], [10, 'Every other set must touch one of these elements.', {tone: 'blue'}], [14, 'Remove that element. The sets that held it now have size $k-1$.', {tone: 'green'}]], {x: 492, top: 66, w: 284, gap: 10, bottom: 374});
    g.say(on(s, 17.6), 146, 330, 'Then start again with size $k-1$.', {w: 280});
  }],
  /* 7 */ [21, 'Where it comes from', (g, s) => {
    span(5).forEach(i => { const k = i + 1, v = limit(k), t = 6 + i * .8, h = Math.min(170, v * .42) * go(s, t, t + .7), x = 60 + i * 72; g.box(x - 26, 330 - h, 52, h, v * .42 > 170 ? C.blush : C.gold, v * .42 > 170 ? C.red : C.brown, 4, 2); g.fade(go(s, t + .3, t + .8), () => { g.text(x, 330 - h - 16, thin(v), 18, C.ink); g.text(x, 350, k, 18, C.soft); if (v * .42 > 170) g.area([[x, 118], [x + 14, 136], [x - 14, 136]], C.red); }); }); g.line([[30, 330], [380, 330]], C.line, 3); g.text(205, 374, 'the size k (for r = 3 petals)', 17, C.soft, 'center', 500);
    g.say(on(s, .3), 320, 36, 'The rounds cost factors $k(r-1)$, then $(k-1)(r-1)$, and so on.', {w: 620, size: 18.5, tone: 'bare'});
    g.stack(s, [[2, 'So without a sunflower there are at most $\\ k!\\,(r-1)^k\\ $ sets.', {tone: 'green', size: 19}], [6, 'For $r=3$ this gives $2, 8, 48, 384, \\dots$'], [10.6, 'The limit always exists. But $k!=1\\cdot2\\cdots k$ grows faster and faster.', {tone: 'red'}], [16, 'Is so much really needed?', {tone: 'gold'}]], {x: 514, top: 72, w: 234, gap: 13});
  }],
  /* 8 */ [22, 'Where it comes from', (g, s) => {
    const x = j => 70 + j * 104, pick = Math.min(7, Math.floor(Math.max(0, s - 4) * .8)) % 8, B = BLOCKS[pick]; span(3).forEach(j => { g.box(x(j) - 38, 88, 76, 148, C.paper, C.line, 14, 2); [0, 1].forEach(v => { const lit = s > 4 && B[j] === v; chip(g, x(j), 126 + v * 72, 25, 'abc'[j] + (v + 1), ...(lit ? [C.gold, C.brown] : [C.mint, C.teal]), C.ink); }); }); if (s > 4) g.line(B.map((v, j) => [x(j), 126 + v * 72]).slice(0, 3).map((p, j) => [p[0], p[1] + 30]), C.rust, 3);
    g.fade(go(s, 5, 5.6), () => g.text(174, 270, pick + 1 + ' of 8 sets', 21, C.brown));
    g.say(on(s, .3), 320, 36, 'How many sets can surely avoid a sunflower?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.8, 'Take $k$ boxes with $r-1$ elements each. Here $k=3$ and $r=3$.'], [4.6, 'Pick one element from every box. That gives $(r-1)^k=8$ sets.', {tone: 'gold'}], [9.4, 'Take any 3 of these sets. In each box, two of them agree.', {tone: 'blue'}], [13.6, 'In a sunflower then **all** agree, in every box. So the 3 sets would be equal!', {tone: 'green'}]], {x: 496, top: 66, w: 270, gap: 11});
    g.say(on(s, 17.8), 174, 344, 'So at least $2^k$ sets are possible for $r=3$.', {w: 310});
  }],
  /* 9 */ [22, 'The question', (g, s) => {
    g.say(on(s, .3), 320, 40, 'The **sunflower conjecture**', {tone: 'big', size: 24, w: 560});
    g.say(on(s, 1.4), 320, 92, 'For every number of petals $r\\ge3$ there is one fixed number $B_r$:', {w: 610, size: 19, tone: 'bare'});
    g.say(on(s, 4), 320, 154, 'more than $\\ B_r^{\\,k}\\ $ sets of size $k\\ \\Rightarrow\\ $ a sunflower with $r$ petals', {w: 580, size: 21, tone: 'green'});
    g.say(on(s, 7.6), 158, 256, '$B_r^{\\,k}$ means $B_r\\cdot B_r\\cdots B_r$, with $k$ factors.', {w: 270, to: [212, 180], bend: 8, tone: 'blue'}); g.say(on(s, 11), 484, 256, 'The base $B_r$ may depend on $r$, but **not** on $k$.', {w: 270, tone: 'gold'});
    g.say(on(s, 15), 320, 344, 'It must work for every size $k$, and for sets made from any elements at all.', {w: 570}); g.say(on(s, 18.6), 320, 402, 'So the factor $k!$ should disappear.', {w: 500, size: 19.5, tone: 'bare'});
  }],
  /* 10 */ [22, 'The question', (g, s) => {
    const X = k => 54 + k * 11.6, Y = v => 346 - v * 3.05, lg = k => sum(span(k).map(i => Math.log10(2 * (i + 1)))), n = 27; g.arrow([54, 352], [54, 84], C.line, 3); g.arrow([48, 346], [386, 346], C.line, 3); g.text(214, 368, 'the size k', 17, C.soft, 'center', 500); g.text(64, 74, 'number of digits', 17, C.soft, 'left', 500);
    g.grow(span(n + 1).map(k => [X(k), Y(2 * lg(k))]), go(s, 1.6, 4.6), C.red, 5); g.grow(span(n + 1).map(k => [X(k), Y(2 * k)]), go(s, 7, 9.6), C.deep, 5); g.fade(go(s, 4, 4.6), () => g.text(X(17.4), Y(56), 'k! · 2ᵏ', 21, C.red)); g.fade(go(s, 9.4, 10), () => g.text(X(23.4), Y(30), '10ᵏ', 21, C.deep));
    g.say(on(s, .3), 320, 36, 'What is the difference between the two kinds of growth?', {w: 620, size: 20, tone: 'bare'});
    g.stack(s, [[2, 'The 1960 limit: each step multiplies by a **bigger** number, $2k$.', {tone: 'red'}], [7, 'A fixed base, here $10$: each step multiplies by the **same** number.', {tone: 'green'}], [11.6, 'At first the red curve is lower. But from $k=' + cross(10) + '$ on it stays above.', {tone: 'gold'}], [16.6, 'However big you choose the fixed base, $k!$ wins in the end.']], {x: 516, top: 70, w: 232, gap: 12});
  }],
  /* 11 */ [20, 'Why it is hard', (g, s) => {
    const seed = i => (Math.sin(i * 127.1) * 43758.5) % 1, dots = span(150).map(i => [30 + Math.abs(seed(i)) * 350, 84 + Math.abs(seed(i + 500)) * 210]); dots.forEach((p, i) => g.fade(go(s, .6 + i * .02, 1 + i * .02), () => g.disc(...p, 3.6, C.teal))); [[3, 57, 91], [12, 40, 77], [22, 63, 104]].forEach((T, i) => g.fade(go(s, 4 + i * .8, 4.6 + i * .8), () => { g.area(T.map(j => dots[j]), ['rgba(234,180,95,.4)', 'rgba(59,111,181,.25)', 'rgba(125,90,158,.25)'][i], HUE[i], 3); T.forEach(j => g.disc(...dots[j], 6, HUE[i])); }));
    g.say(on(s, .3), 320, 36, 'The elements can come from a pool of **any** size.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'The sets are small, but the pool may hold millions of elements.'], [6.6, 'So the answer may depend on $k$ and $r$, but never on the pool.', {tone: 'blue'}], [11, 'No computer can go through all families.', {tone: 'red'}]], {x: 512, top: 80, w: 236, gap: 14});
    g.say(on(s, 14.6), 320, 384, 'Even for 3 petals nobody found a fixed base for more than 60 years.', {w: 580, size: 19, tone: 'gold'});
  }],
  /* 12 */ [24, 'Why it is hard', (g, s) => {
    years(g, on(s, .2), YEARS, 1); g.say(on(s, .3), 320, 36, 'In 2019 there was a big jump forward.', {w: 600, size: 20.5, tone: 'bare'});
    const col = [C.red, C.blue]; pace.forEach(([k, a, b], i) => { const x = 74 + i * 82; g.fade(go(s, 2 + i * .5, 2.5 + i * .5), () => { g.text(x, 104, 'k = ' + (k === 1e6 ? '10⁶' : thin(k)), 17, C.soft); g.text(x, 146, a === 2e6 ? '2·10⁶' : thin(a), 21, col[0], 'center', 700); }); g.fade(go(s, 8 + i * .5, 8.5 + i * .5), () => g.text(x, 214, 'about ' + Math.round(b), 19, col[1], 'center', 700)); }); g.line([[30, 180], [370, 180]], C.line, 2); g.fade(go(s, 2, 2.5), () => g.text(200, 72, 'factor for one more step', 17, C.ink)); g.fade(go(s, 8, 8.5), () => g.text(200, 246, 'the size of log₂ k', 16.5, C.soft, 'center', 500));
    g.stack(s, [[2, 'With $k!$ the factor grows like $k$ itself.', {tone: 'red'}], [6, '**Ryan Alweiss, Shachar Lovett, Kewen Wu** and **Jiapeng Zhang** shrank it: it grows only like $\\log k$.', {tone: 'blue'}], [14, 'Later papers made this sharper and simpler.']], {x: 512, top: 66, w: 240, gap: 12, bottom: 372});
    g.say(on(s, 18), 202, 324, 'Very slow growth. But it still isn’t **fixed**.', {w: 330, tone: 'gold'});
  }],
  /* 13 */ [19, 'Why it is hard', (g, s) => {
    g.say(on(s, .3), 320, 36, 'Why do people care about sunflowers?', {w: 600, size: 20.5, tone: 'bare'});
    flower(g, FLOWER.map(q => q.slice(1)), 116, 212, 76, i => 1, 1, 20); g.disc(116, 212, 21, C.brown); g.text(116, 212, '1', 21, '#fff'); 
    g.stack(s, [[2, 'They are a tool: a big pile of sets always hides some **order**.', {tone: 'green'}], [6.6, 'Computer science uses them to show that some tasks need many steps.', {tone: 'blue'}], [11.4, 'If you must hit every set in a pile, a sunflower with many petals tells you where: **in the core**.', {tone: 'gold'}]], {x: 430, top: 80, w: 390, gap: 18});
    g.halo(on(s, 12), 116, 212, 24, s);
  }],
  /* 14 */ [18, 'Why it is hard', (g, s) => {
    g.say(on(s, .2), 320, 36, 'The problem in one picture', {tone: 'big', size: 23, w: 500});
    flower(g, FLOWER.map(q => q.slice(1)), 150, 220, 92, i => go(s, .5 + i * .3, 1 + i * .3), 1, 24); g.disc(150, 220, 24, C.brown); g.text(150, 220, '1', 24, '#fff');
    g.stack(s, [[1.8, 'Many sets of size $k$ force a sunflower.'], [4.4, 'Known: $k!\\,(r-1)^k$ sets are enough.', {tone: 'red'}], [7.4, 'Are $B_r^{\\,k}$ sets enough, with **one** base for all $k$?', {tone: 'gold', size: 19.5}], [11.6, 'In November 2026 a proof appeared. **The next film shows the idea.**', {tone: 'green'}]], {x: 476, top: 76, w: 300, gap: 15});
  }]
]};
});
