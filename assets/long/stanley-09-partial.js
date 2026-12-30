longFilms.add('stanley-09-partial', K => {
const {span, sum, go, mix, between, HUES, C, on, shape} = K;
const title = (g, s, w) => g.say(on(s, .2), 320, 28, w, {tone: 'big', size: 21, w: 610}), lap = (s, a, d) => s < a ? 0 : (s - a) / d % 1, ball = (g, p, r = 9, h = HUES[1]) => g.disc(p[0], p[1], r, ...h, 2.6), run = (g, a, b, k, r, h) => ball(g, [mix(a[0], b[0], k), mix(a[1], b[1], k)], r, h), bob = (s, d = 3) => .5 - .5 * Math.cos(s * 2 * Math.PI / d);
const pi = Math.PI, times2 = (a, b) => { const r = Array(a.length + b.length - 1).fill(0); a.forEach((x, i) => b.forEach((y, j) => { r[i + j] += x * y; })); return r; }, strip2 = a => Array(a + 1).fill(1);
// Heaps of r boxes in a frame of 3 rows with 6 places, and the four hills their numbers are made of. A hill is a product of strips of ones.
const heaps = (r, k, m) => k ? span(Math.min(r, m) + 1).map(i => Math.min(r, m) - i).flatMap(v => heaps(r - v, k - 1, v).map(h => [v, ...h])) : r ? [] : [[]], HEAPS = [5, 6].map(r => heaps(r, 3, 6).map(h => h.filter(v => v))), P = span(19).map(r => heaps(r, 3, 6).length), LEAVES = [[18], [4, 10], [6], [0, 2]], HILLS = LEAVES.map(L => { const h = L.map(strip2).reduce(times2), a = (19 - h.length) / 2; return span(19).map(r => h[r - a] || 0); }), HH = [HUES[0], HUES[1], HUES[2], HUES[4]];
const RISE = span(10).map(r => P[r] - (P[r - 1] || 0)), WAYS = [280, 2627625, 5194672859376, 3708580189773818399040n], EVEN = {two: [[8], [6, 2], [4, 4]], four: [[8], [6, 2], [4, 4], [4, 2, 2], [2, 2, 2, 2]]};
const heap = (g, rows, x, y, z, hue = HUES[0], gap = 2) => rows.forEach((v, i) => span(v).forEach(j => g.box(x + j * z, y + i * z, z - gap, z - gap, ...hue, 3, 2))), frame = (g, x, y, z, w = 6, h = 3) => g.box(x - 3, y - 3, w * z + 4, h * z + 4, null, C.ink, 3, 2.6);
const node = (g, x, y, rows, t, k = 1, z = 9) => g.fade(k, () => { const w = rows ? rows[0] * z : 0, W = Math.max(46, w + 14); g.box(x - W / 2, y - 22, W, 44, C.paper, C.teal, 8, 2.6); if (rows) heap(g, rows, x - w / 2, y - rows.length * z / 2, z, HUES[1], 1); else g.text(x, y, t, 22, C.ink, 'center', 700); });
const leaf = (g, x, y, t, k, hue) => g.fade(k, () => { g.box(x - 23, y - 18, 46, 36, ...hue, 9, 2.8); g.text(x, y, t, 21, C.ink, 'center', 700); }), big = v => String(v).replace(/\B(?=(\d{3})+$)/g, ' ');
return {name: 'What do these numbers count? The partial solution', poster: 173, logic: {HEAPS, P, LEAVES, HILLS, RISE, WAYS: WAYS.map(String), EVEN}, scenes: [
  /* 1 */ [24, 'What is settled', (g, s) => {
    const X = n => 62 + (n - 1) * 18.6, Y = m => 78 + (m - 1) * 21, kind = (m, n) => m <= 5 ? 0 : n >= (m - 1) ** 2 ? 1 : 2; span(9).forEach(a => { const m = a + 1; g.text(40, Y(m) + 8, m, 17, C.soft); span(30 - a).forEach(b => { const n = m + b, k = go(s, .8 + n * .12, 1.2 + n * .12), t = kind(m, n); if (k > 0) g.box(X(n) + 8 * (1 - k), Y(m) + 9 * (1 - k), 16 * k, 18 * k, ...HUES[[0, 1, 4][t]], 3, 1.8); }); }); { const n = 6 + Math.floor(s * 3) % 25, m = Math.min(n, s < 9 ? 1 + Math.floor(s / 1.5) % 5 : 6 + Math.floor(s / 2) % 4); if (n >= m) g.halo(1, X(n) + 8, Y(m) + 9, 13, s); }
    g.say(on(s, .2), 320, 28, 'Where is Foulkes’ guess proved?', {w: 600, tone: 'big', size: 21});
    g.say(on(s, 2), 320, 62, '$m$ groups of $n$ friends or $n$ groups of $m$: down $m$, across $n$ to $30$', {w: 600, tone: 'bare', size: 16.5});
    g.say(on(s, 7), 280, 289, '**Proved** if the smaller number is at most $5$', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 12), 320, 331, 'gold: $n\\ge(m-1)^2$, from a preprint that nobody has confirmed yet', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 17), 320, 385, 'And the other question: what do the numbers count? That’s settled for shapes with two rows.', {w: 600, tone: 'blue', size: 17.5});
  }],
  /* 2 */ [25, 'Two rows: count heaps', (g, s) => {
    const z = 15, n = Math.floor(s / 1.2) % 7, cnt = i => go(s, 1 + i * .45, 1.4 + i * .45); [[1, 88, HUES[0]], [0, 208, HUES[2]]].forEach(([q, y, hue], a) => { HEAPS[q].forEach((h, i) => { const x = 28 + i * 84 * (a ? 1 : 1), k = go(s, (a ? 7 : 1) + i * .4, (a ? 7.4 : 1.4) + i * .4); g.fade(k, () => { frame(g, x, y, 12.4); heap(g, h, x, y, 12.4, hue, 1.4); }); if (i === n && (a ? s > 9.4 : s < 7 || s > 9.4) && i < HEAPS[q].length) g.glow(1, x - 6, y - 6, 85, 48, s); }); });
    g.say(on(s, .2), 320, 28, '$18$ friends and a shape with two rows: $12$ and $6$ boxes', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.6), 320, 62, 'Heaps of $6$ boxes in a frame with $3$ rows and $6$ places: **seven**', {w: 600, tone: 'bare', size: 17});
    g.say(on(s, 7), 320, 180, 'Heaps of $5$ boxes: **five**', {w: 600, tone: 'bare', size: 17});
    g.say(on(s, 12), 320, 290, 'How often does the shape occur? $\\;7-5=2$ times.', {w: 600, tone: 'gold', size: 18.5});
    g.say(on(s, 16), 320, 346, 'It’s always like that: second row with $r$ boxes, so take $r$ boxes minus $r-1$ boxes.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 21), 320, 402, 'But a difference isn’t a rule for counting. **Which** two things are there?', {w: 600, tone: 'red', size: 17.5});
  }],
  /* 3 */ [23, 'Two rows: count heaps', (g, s) => {
    const X = r => 34 + r * 30.4, Y = v => 252 - v * 19, k = r => go(s, .8 + r * .22, 1.4 + r * .22); P.forEach((v, r) => { g.box(X(r), Y(v * k(r)), 27, 252 - Y(v * k(r)) || .1, ...HUES[0], 3, 2.2); g.fade(k(r), () => g.text(X(r) + 13.5, Y(v) - 12, v, 17, C.ink, 'center', 700)); g.text(X(r) + 13.5, 266, r, 15, C.soft); }); if (s > 6) span(9).forEach(r => { const q = r + 1, up = RISE[q]; if (up > 0 && q < 10 && s > 6 + r * .5) g.box(X(q), Y(P[q]), 27, up * 19, ...HUES[4], 3, 2.6); }); { const r = Math.floor(s / .7) % 10; g.halo(1, X(r) + 13.5, 266, 12, s); }
    g.say(on(s, .2), 320, 28, 'The numbers of heaps make a mountain.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 2), 142, 76, 'below: boxes in the heap', {w: 250, tone: 'blue', size: 17});
    g.say(on(s, 7), 320, 290, 'red: how much it rises. These are the numbers we want.', {w: 600, tone: 'red', size: 17.5});
    g.say(on(s, 12), 320, 344, 'It never goes down before the middle. **James Joseph Sylvester** proved that in $1878$.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 17), 320, 402, 'To **count** the red boxes, you must see why it rises.', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 4 */ [26, 'Cut the mountain', (g, s) => {
    const X = r => 34 + r * 30.4, open = go(s, 3, 6) * (1 - go(s, 21, 23)), B0 = 238; let tot = Array(19).fill(0); HILLS.forEach((h, i) => { const k = go(s, .8 + i * .5, 1.6 + i * .5), lift = open * (i * 14); h.forEach((v, r) => { if (v) { const b = B0 - tot[r] * 15 - lift; g.box(X(r), b - v * 15 * k, 27, v * 15 * k || .1, ...HH[i], 3, 2); } tot[r] += v; }); }); { const i = Math.floor(s / 1.6) % 4, L = HILLS[i], a = L.findIndex(v => v), b = 18 - a, r = Math.round(mix(a, b, bob(s, 3.2))), low = sum(HILLS.slice(0, i).map(h => h[r])); g.halo(1, X(r) + 13.5, B0 - (low + L[r]) * 15 - open * i * 14 + 7, 11, s); }
    g.say(on(s, .2), 320, 28, 'A discovery: the mountain is a stack of simple hills.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 2), 114, 80, 'all with the same middle', {w: 210, tone: 'blue', size: 17});
    g.say(on(s, 7), 320, 276, 'Each hill goes up, stays level and goes down. So the whole mountain does, too.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 13), 320, 342, '**Kathleen O’Hara** found it in $1990$, **Doron Zeilberger** turned it into a formula.', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 18.6), 320, 398, 'But where do these four hills come from?', {w: 600, tone: 'red', size: 17.5});
  }],
  /* 5 */ [27, 'A tree for every hill', (g, s) => {
    const f = go(s, 4, 5), a = go(s, 8, 9), b = go(s, 13, 14); g.line([[170, 94], [90, 182]], C.line, 4); g.line([[170, 94], [250, 182]], C.line, 4); node(g, 170, 86, [2, 1], '', 1, 14); leaf(g, 90, 200, 4, a, HUES[1]); leaf(g, 250, 200, 10, b, HUES[1]); if (s > 5 && s < 9) g.glow(1, 154, 64, 18, 46, s); if (s > 10) g.glow(1, 154, 64, 34, 46, s); { const q = Math.floor(s / 1.5) % 2, e = q ? [250, 182] : [90, 182]; ball(g, between([170, 108], e, lap(s, 0, 1.5)), 7, HUES[4]); g.halo(1, e[0], 200, 26, s); }
    g.say(on(s, .2), 320, 28, 'Each hill has a tree.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.4), 470, 80, 'Take a shape with $3$ boxes, one for each row of the frame.', {w: 310, tone: 'blue', size: 17.5});
    g.say(on(s, 5), 470, 150, 'First column: $8\\cdot1-2\\cdot2=4$', {w: 310, tone: 'gold', size: 17.5});
    g.say(on(s, 10), 470, 206, 'Both columns: $8\\cdot2-2\\cdot3=10$', {w: 310, tone: 'gold', size: 17.5});
    g.say(on(s, 15.4), 320, 264, 'The $8$ is the width $6$ plus $2$. You subtract twice the boxes in these columns.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 19), 320, 320, 'So this tree has the leaves $4$ and $10$. They belong to the gold hill.', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 23), 320, 378, 'There’s one branch for each length of a row.', {w: 600, tone: 'blue', size: 17.5});
  }],
  /* 6 */ [25, 'A tree for every hill', (g, s) => {
    const T = [[80, [3], [18]], [225, [2, 1], [4, 10]], [370, [1, 1, 1], [6]], [530, [1, 1, 1], [0, 2]]], n = Math.floor(s / 1.6) % 4; T.forEach(([x, r, L], i) => { const k = go(s, .8 + i * 2, 1.8 + i * 2), inner = i > 1, y1 = inner ? 206 : 158; g.fade(k, () => { if (inner) g.line([[x, 82], [x, 124]], C.line, 3.4); L.forEach((v, q) => g.line([[x, inner ? 144 : 82], [x + (q - (L.length - 1) / 2) * 62, y1]], C.line, 3.4)); }); node(g, x, 86, r, '', k, 11); if (inner) node(g, x, 142, i === 2 ? [3] : [2, 1], '', k, 11); L.forEach((v, q) => leaf(g, x + (q - (L.length - 1) / 2) * 62, y1, v, k, HH[i])); if (i === n) g.halo(1, x + (Math.floor(s * 2) % L.length - (L.length - 1) / 2) * 62, y1, 25, s); });
    g.say(on(s, .2), 320, 28, 'All trees for our frame: exactly **four**', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 5), 320, 276, 'Three equal rows: then the number $2$ belongs to a new, smaller frame. You start again there.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 11), 320, 330, 'That gives two trees. A tree with a negative leaf doesn’t count.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 16), 320, 376, 'Every leaf $a$ stands for a strip of $a+1$ ones. The hill is their product.', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 7 */ [26, 'Put marks on the leaves', (g, s) => {
    const z = 21, x0 = 60, y0 = 72, d = Math.floor(s / 1.3) % 8; span(5).forEach(i => span(11).forEach(j => { const q = i + j, k = go(s, .6 + q * .12, 1 + q * .12); g.box(x0 + j * z, y0 + i * z, z - 3, z - 3, ...(q === d ? HUES[4] : k ? HUES[1] : [C.paper, C.line]), 3, 2); })); { const i = Math.min(4, d), e = d - i; g.halo(1, x0 + e * z + 9, y0 + i * z + 9, 13, s); } span(8).forEach(q => { const v = Math.min(5, q + 1); g.box(340 + q * 34, 214 - v * 20, 28, v * 20, ...(q === d ? HUES[4] : HUES[1]), 3, 2.4); g.text(354 + q * 34, 204 - v * 20, v, 17, C.ink, 'center', 700); g.text(354 + q * 34, 230, q, 16, C.soft); });
    g.say(on(s, .2), 320, 28, 'The hill with the leaves $4$ and $10$: strips of $5$ and $11$ ones', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.6), 168, 206, 'Count along the slanted lines.', {w: 300, tone: 'blue', size: 17.5});
    g.say(on(s, 5), 320, 268, '$1,2,3,4,5$, then it stays at $5$: it rises only at the steps $0$ to $4$.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 11), 320, 310, 'The **mark** says at which step you are. Here it can be $0,1,2,3$ or $4$.', {w: 600, tone: 'red', size: 17.5});
    g.say(on(s, 17), 320, 367, 'So every allowed mark stands for one rise. With more leaves, each leaf gets a mark, with a small rule for neighbours.', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 8 */ [26, 'Put marks on the leaves', (g, s) => {
    const T = [[200, [2, 1], [4, 10], [0, 4], 1], [440, [1, 1, 1], [6], [0], 2]]; T.forEach(([x, r, L, M, h], i) => { const k = go(s, 3 + i * 3, 4 + i * 3), inner = i > 0, y1 = inner ? 198 : 158; g.fade(k, () => { if (inner) g.line([[x, 82], [x, 130]], C.line, 3.4); L.forEach((v, q) => g.line([[x, inner ? 140 : 84], [x + (q - (L.length - 1) / 2) * 90, y1 - 18]], C.line, 3.4)); }); node(g, x, 86, r, '', k, 12); if (inner) node(g, x, 142, [3], '', k, 12); L.forEach((v, q) => { const lx = x + (q - (L.length - 1) / 2) * 90; leaf(g, lx, y1, v, k, HH[h]); g.fade(k, () => { g.disc(lx, y1 + 40, 17, C.blush, C.red, 3.4); g.text(lx, y1 + 41, M[q], 20, C.ink, 'center', 700); }); }); }); { const i = Math.floor(s / 1.6) % 3, [x, y] = [[155, 198], [245, 198], [440, 238]][i]; if (s > 6.8) g.halo(1, x, y, 22, s, C.red); else g.halo(1, 200, 86, 30, s); }
    g.say(on(s, .2), 320, 28, 'The two things for the shape with rows $12$ and $6$', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 9), 320, 288, 'The gold hill starts at step $2$. For $r=6$ its mark is $6-2=4$. Allowed!', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 13), 320, 330, 'The blue hill starts at step $6$. Its mark is $0$.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 16.6), 320, 384, 'So the number $2$ counts two marked trees: **Igor Pak**, **Greta Panova** and **Joshua Swanson**, a preprint of $2025$', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 9 */ [24, 'Foulkes for two rows', (g, s) => {
    const z = 34, h = HEAPS[1][Math.floor(s / 3.4) % 7], k = go(s % 3.4, .7, 2.2); [[60, 82, 6, 3], [404, 66, 3, 6]].forEach(([x, y, w, hh], i) => { frame(g, x, y, i ? 27 : z, w, hh); }); heap(g, h, 60, 82, z, HUES[0]); h.forEach((v, i) => span(v).forEach(j => { const a = [60 + j * z, 82 + i * z, z], b = [404 + i * 27, 66 + j * 27, 27], q = Math.min(1, Math.max(0, k * 1.6 - (i + j) * .1)); g.box(mix(a[0], b[0], q), mix(a[1], b[1], q), mix(a[2], b[2], q) - 2, mix(a[2], b[2], q) - 2, ...HUES[1], 3, 2); })); g.arrow([286, 134], [380, 134], C.rust, 4); g.halo(1, 338, 134, 12, s);
    g.say(on(s, .2), 320, 28, 'Tip the frame over: rows become columns.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 2), 160, 214, '$3$ groups of $6$', {w: 280, tone: 'blue', size: 17.5});
    g.say(on(s, 3), 562, 150, '$6$ groups of $3$', {w: 140, tone: 'blue', size: 17.5});
    g.say(on(s, 6), 320, 281, 'Every heap in one frame gives a heap in the other. So both numbers are equal.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 12), 320, 337, 'For shapes with two rows, Foulkes’ guess holds with an equals sign.', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 17), 320, 393, '**Charles Hermite** knew this rule in $1854$. Three rows are the first hard case.', {w: 600, tone: 'blue', size: 17.5});
  }],
  /* 10 */ [24, 'Foulkes for small numbers', (g, s) => {
    const z = 17, X = [36, 186, 336, 452, 548]; EVEN.four.forEach((r, i) => g.fade(go(s, .8 + i * .6, 1.4 + i * .6), () => heap(g, r, X[i], 80, z, HUES[0]))); EVEN.two.forEach((r, i) => { const k = go(s, 5 + i * .6, 5.6 + i * .6); g.fade(k, () => heap(g, r, X[i], 196, z, HUES[1])); if (k === 1) { const f = lap(s, i * .3, 1.8); g.line([[X[i] + r[0] * z / 2, 188], [X[i] + r[0] * z / 2, 122]], C.rust, 2.6, [6, 6]); ball(g, [X[i] + r[0] * z / 2, mix(188, 122, f)], 7, HUES[4]); } }); g.halo(1, X[Math.floor(s / 1.2) % 5] + 16, 88, 15, s);
    g.say(on(s, .2), 320, 28, 'The smaller number is $2$: look at $8$ friends.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.4), 320, 63, '$4$ groups of $2$: all shapes whose rows are **even**', {w: 600, tone: 'bare', size: 17});
    g.say(on(s, 6), 512, 208, '$2$ groups of $4$: at most two rows, both even', {w: 200, size: 17.5, tone: 'gold'});
    g.say(on(s, 10), 320, 280, 'So the lower list is part of the upper one. This works for all $n$.', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 14.6), 320, 323, '**Robert Thrall** worked out these lists in $1942$.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 18.6), 320, 379, 'The case $3$ was settled by **Suzie Dent** and **Johannes Siemons** in $2000$.', {w: 600, tone: 'gold', size: 17.5});
  }],
  /* 11 */ [27, 'Foulkes for small numbers', (g, s) => {
    const D = (y, n0, hue, t0, bad) => span(7).forEach(i => { const k = s < t0 ? 0 : go(s, t0 + i * .55, t0 + .7 + i * .55), x = 66 + i * 78, a = k * (i === 6 ? 1 : .92) * 1.05, stand = bad && i === 0; const P2 = (u, v) => [x + u * Math.cos(a) + v * Math.sin(a), y - v * Math.cos(a) + u * Math.sin(a)]; const real = stand ? 0 : a; const Q = [[0, 0], [15, 0], [15, 62], [0, 62]].map(([u, v]) => stand ? [x + u, y - v] : [x + 15 + (u - 15) * Math.cos(real) + v * Math.sin(real), y + (u - 15) * Math.sin(real) - v * Math.cos(real)]); g.area(Q, ...(stand ? HUES[4] : hue), 3); g.text(x + 8, y + 17, n0 + i, 17, stand ? C.red : C.soft, 'center', 700); }); D(116, 4, HUES[0], 4, false); D(204, 5, HUES[1], 12, true); g.text(30, 88, 'm = 4', 17, C.deep, 'center', 700); g.text(30, 176, 'm = 5', 17, C.brown, 'center', 700); { const u = s < 12 ? [66 + 78 * (Math.floor(s) % 7) + 8, 133] : [144 + 78 * (Math.floor(s) % 6) + 8, 221]; g.halo(1, ...u, 13, s); }
    g.say(on(s, .2), 320, 28, 'Four and five: a row of dominoes', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 3), 320, 269, 'There’s a natural bridge between the two sides. **Tom McKay**, $2008$: if it loses nothing for one $n$, then never again.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 11), 320, 327, 'At $m=5$, $n=5$ the bridge breaks. But both sides are equal there.', {w: 600, tone: 'red', size: 17.5});
    g.say(on(s, 17), 320, 385, '**Man-Wai Cheung**, **Christian Ikenmeyer** and **Sevak Mkrtchyan**, $2015$: a computer shows it holds at $n=6$. The rest falls.', {w: 600, tone: 'gold', size: 17.5});
  }],
  /* 12 */ [24, 'What is left', (g, s) => {
    const B = [[2, 2], [3, 6], [4, 24], [5, 120]], sc = 1.48; g.line([[50, 262], [600, 262]], C.ink, 2.4); B.forEach(([l, f], i) => { const x = 60 + i * 136, k = go(s, 1 + i * 1.6, 2.4 + i * 1.6), cols = 10, w = 11; span(f).forEach(q => { if (q < k * f) g.box(x + q % cols * w, 246 - Math.floor(q / cols) * 15, w - 2, 13, ...(q % 2 ? HUES[4] : HUES[0]), 2, 1.4); }); g.fade(k, () => g.text(x + 54, 246 - Math.ceil(f / cols) * 15 - 4, f, 22, C.ink, 'center', 700)); g.text(x + 54, 278, l + ' rows', 17, C.soft); }); { const i = Math.floor(s / 1.4) % 4; g.glow(1, 56 + i * 136, 264, 118, 28, s); }
    g.say(on(s, .2), 320, 28, 'Why does the counting rule stop at two rows?', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 2), 180, 74, 'green: plus · red: minus', {w: 300, tone: 'green', size: 17.5});
    g.say(on(s, 5), 320, 326, 'With two rows, you subtract one number from another. With three, there are $6$ parts, half of them with a minus.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 13), 320, 392, 'O’Hara’s hills explain **one** difference. For more rows, nobody has found such a picture.', {w: 600, tone: 'red', size: 17.5});
  }],
  /* 13 */ [24, 'What is left', (g, s) => {
    const W = WAYS.map(big); W.forEach((w, i) => { const y = 84 + i * 48, len = [3, 7, 13, 22][i], k = go(s, .8 + i * 1.8, 2.4 + i * 1.8); g.text(76, y, (i + 3) + ' groups of ' + (i + 3), 17, C.soft); g.box(150, y - 15, len * 20.5 * k || .1, 30, ...(i === 3 ? HUES[4] : HUES[0]), 5, 2.6); g.fade(k, () => i === 0 ? g.text(222, y, w, 20, C.ink, 'left', 700) : g.text(160, y, w, i === 3 ? 21 : i === 2 ? 19 : 18, C.ink, 'left', 700)); if (k === 1) ball(g, [150 + len * 20.5 * bob(s + i, 4), y + 19], 5, HUES[1]); }); { const i = Math.floor(s / 1.7) % 4; g.glow(1, 16, 70 + i * 48, 120, 28, s, i === 3 ? C.red : C.rust); }
    g.say(on(s, .2), 320, 28, 'How many pictures of groups are there?', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 9), 320, 282, 'The computer compares huge lists. The last number has $22$ digits.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 14), 320, 324, 'It can only settle one $m$ after another, never all of them.', {w: 600, tone: 'red', size: 17.5});
    g.say(on(s, 18.6), 320, 380, 'For all pairs from $6$ on, you need an idea, not only a machine. **Suvrit Sra’s** preprint tries one.', {w: 600, tone: 'gold', size: 17.5});
  }],
  /* 14 */ [20, 'What is left', (g, s) => {
    const n = Math.floor(s / 1.7) % 4; g.line([[100, 98], [70, 168]], C.line, 3.4); g.line([[100, 98], [130, 168]], C.line, 3.4); node(g, 100, 94, [2, 1], '', 1, 12); leaf(g, 68, 180, 4, 1, HUES[1]); leaf(g, 132, 180, 10, 1, HUES[1]); span(5).forEach(m => span(6 - 0).forEach(q => { if (q >= m) g.box(200 + q * 21, 86 + m * 21, 18, 18, ...HUES[0], 3, 2); })); [[400, [4, 2, 1]], [546, null]].forEach(([x, r], i) => { if (r) heap(g, [4, 3, 2], x - 44, 104, 22, HUES[4]); else span(6).forEach(m => span(6 - m).forEach(q => g.box(x - 62 + (q + m) * 21, 78 + m * 21, 18, 18, ...HUES[4], 3, 2))); }); ['trees, two rows', 'm up to 5', 'three rows', 'm from 6 on'].forEach((t, i) => g.text([100, 262, 400, 546][i], 232, t, 17, i > 1 ? C.red : C.deep)); g.halo(1, [100, 262, 400, 546][n], n ? 140 : 94, 20, s, n > 1 ? C.red : C.rust);
    g.say(on(s, .2), 320, 34, 'Where it stands', {w: 560, tone: 'big', size: 21});
    g.say(on(s, 2.4), 180, 284, '**Solved**', {w: 290, tone: 'green', size: 17.5});
    g.say(on(s, 5), 473, 284, '**Open**', {w: 290, tone: 'red', size: 17.5});
    g.say(on(s, 8), 320, 338, 'A counting rule for shapes with three or more rows, and Foulkes’ guess for all pairs of numbers.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 13), 320, 398, 'If the $2026$ preprint is right, each $m$ has only finitely many open $n$.', {w: 600, tone: 'blue', size: 17.5});
  }],
]};
});
