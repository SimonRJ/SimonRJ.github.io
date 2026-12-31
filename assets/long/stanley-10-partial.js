longFilms.add('stanley-10-partial', K => {
const {span, sum, go, mix, between, HUES, C, on} = K;
const title = (g, s, w) => g.say(on(s, .2), 320, 28, w, {tone: 'big', size: 21, w: 610}), lap = (s, a, d) => s < a ? 0 : (s - a) / d % 1, ball = (g, p, r = 9, h = HUES[1]) => g.disc(p[0], p[1], r, ...h, 2.6), run = (g, a, b, k, r, h) => ball(g, [mix(a[0], b[0], k), mix(a[1], b[1], k)], r, h), bob = (s, d = 3) => .5 - .5 * Math.cos(s * 2 * Math.PI / d);
const shapes = (n, m = n) => n ? span(Math.min(n, m)).map(i => Math.min(n, m) - i).flatMap(v => shapes(n - v, v).map(r => [v, ...r])) : [[]], SIX = shapes(6), group = l => l.length < 3 ? 0 : l[1] < 2 ? 2 : l[0] < 3 ? 1 : 4, flip = l => span(l[0]).map(j => l.filter(v => v > j).length), under = (l, j) => sum(l.map(v => Math.min(v, j)));
// Two staircases with rows 3, 2, 1: in how many ways can the same small piece of k boxes be cut off both? The strips have the same middle.
const CUTS = [1, 3, 6, 8, 6, 3, 1], STRIPS = [0, 1, 1, 2, 2, 2, 3, 3], HOOKS = [1, 2, 4, 4, 2, 1];
// The towers: 1, 3, 6, 3 and 1 boxes. A tower counts if none of its numbers is negative.
const TOWERS = shapes(3).flatMap(a => SIX.flatMap(b => shapes(3).map(c => [[1], a, b, c, [1]]))), numbers = t => t.flatMap((l, i) => [...new Set(l)].sort().map(j => [i, j, under(t[i - 1] || [], j) - 2 * under(l, j) + under(t[i + 1] || [], j) + (i === 2 ? 3 * j : 0)])), GOOD = TOWERS.map((t, i) => i).filter(i => numbers(TOWERS[i]).every(v => v[2] >= 0));
// The walks: for each leaf d go down z steps, then up d - z steps, and never below the ground.
const walks = L => L.reduce((W, d) => W.flatMap(w => { const h = w[w.length - 1]; return span(Math.min(d, h) + 1).map(z => { const r = [...w]; span(d).forEach(i => r.push(r[r.length - 1] + (i < z ? -1 : 1))); return r; }); }), [[0]]), WALKS = [[1, 2, 3], [1, 1]].map(walks), ENDS = [6, 4, 2, 0].map(h => WALKS.flatMap((W, i) => W.filter(w => w[w.length - 1] === h).map(w => [i, w])));
const LEFT = [6, 7, 8, 10, 12, 16, 20].map(n => { const l = shapes(n); return [n, l.filter(v => group(v) === 4).length, l.length]; }), PARTS = [4096, 144, -320, -320], SEVEN = [[4, 2, 1], [3, 3, 1], [3, 2, 2], [3, 2, 1, 1]], TIMES7 = [[[9, 5, 5, 8], [5, 3, 3, 5], [5, 3, 3, 5], [8, 5, 5, 9]], [[5, 3, 3, 5], [3, 1, 2, 3], [3, 2, 1, 3], [5, 3, 3, 5]], [[5, 3, 3, 5], [3, 2, 1, 3], [3, 1, 2, 3], [5, 3, 3, 5]], [[8, 5, 5, 9], [5, 3, 3, 5], [5, 3, 3, 5], [9, 5, 5, 8]]];
// Random shapes with 60 boxes, each as likely as any other.
const many = (() => { const T = span(61).map(() => span(61).map(() => 0)); span(61).forEach(m => { T[0][m] = 1; }); for (let n = 1; n < 61; n++) for (let m = 1; m < 61; m++) T[n][m] = T[n][m - 1] + (n >= m ? T[n - m][m] : 0); return T; })(), TYPICAL = (() => { let q = 2026; const rnd = () => (q = q * 48271 % 2147483647) / 2147483647; return span(12).map(() => { const l = []; let n = 60, m = 60; while (n) { let x = rnd() * many[n][m]; while (x < many[n][m - 1]) m--; l.push(m); n -= m; m = Math.min(m, n); } return l; }); })();
const shape = (g, l, x, y, z, hue = HUES[0], hot = () => 0) => l.forEach((v, i) => span(v).forEach(j => g.box(x + j * z, y + i * z, z - (z > 9 ? 2 : 1), z - (z > 9 ? 2 : 1), ...(hot(i, j) || hue), z > 9 ? 3 : 1, z > 9 ? 2 : 1))), mid = (g, l, x, y, z, hue, hot) => shape(g, l, x - l[0] * z / 2, y - l.length * z / 2, z, hue, hot);
const path = (g, w, x, y, u, v, hue, k = 1) => { const p = w.map((h, i) => [x + i * u, y - h * v]), n = Math.max(1, Math.ceil(k * (p.length - 1))); if (k > 0) g.line(p.slice(0, n + 1), hue, 3.6); }, onWalk = (w, f) => { const a = f * (w.length - 1), i = Math.min(w.length - 2, Math.floor(a)); return [a, mix(w[i], w[i + 1], a - i)]; };
return {name: 'How often is one shape in a product? The partial solution', poster: 171, logic: {SIX, CUTS, STRIPS, HOOKS, TOWERS, GOOD, NUMBERS: GOOD.map(i => numbers(TOWERS[i])), WALKS, ENDS, LEFT, PARTS, SEVEN, TIMES7, TYPICAL}, scenes: [
  /* 1 */ [24, 'What is settled', (g, s) => {
    const P = SIX.map((l, i) => i < 6 ? [58 + i * 105, 90] : [80 + (i - 6) * 120, 178]); SIX.forEach((l, i) => { const k = go(s, .5 + i * .25, 1 + i * .25), t = group(l), show = s > [6, 14, 10, 0, 18][t]; g.fade(k, () => mid(g, l, ...P[i], 13, show ? HUES[t] : [C.paper, C.line])); }); { const i = Math.floor(s / .9) % 11; g.halo(1, ...P[i], 30, s); }
    g.say(on(s, .2), 320, 28, 'Shapes with $6$ boxes: there are $11$.', {w: 600, tone: 'big', size: 21});
    g.say(on(s, 2), 320, 254, 'Three shapes give a number: how often is the third in the product of the first two?', {w: 600, tone: 'bare', size: 17});
    g.say(on(s, 6), 107, 303, 'one or two rows', {w: 190, tone: 'green', size: 17});
    g.say(on(s, 10), 320, 303, 'a hook', {w: 190, tone: 'blue', size: 17});
    g.say(on(s, 14), 533, 303, 'two columns', {w: 190, tone: 'gold', size: 17});
    g.say(on(s, 16), 320, 345, 'A counting rule is known if **one** of the three shapes has a colour.', {w: 600, tone: 'bare', size: 17.5});
    g.say(on(s, 18.6), 320, 392, 'Only one triple is left over: three times the staircase.', {w: 600, tone: 'red', size: 17.5});
  }],
  /* 2 */ [26, 'Cut the shapes', (g, s) => {
    const K1 = [[0, 2], [1, 1], [2, 0]], K2 = [[1, 2], [0, 2], [0, 1]]; K1.forEach((c, q) => { const [i0, j0] = c, k = go(s, 1.6 + q * .6, 2.2 + q * .6); g.fade(k, () => shape(g, [3, 2, 1], 110 + q * 170, 80, 21, HUES[0], (i, j) => i === i0 && j === j0 ? HUES[4] : 0)); }); span(6).forEach(q => { const a = Math.floor(q / 2), k = go(s, 8 + q * .5, 8.6 + q * .5), x = 28 + q * 102; g.fade(k, () => { shape(g, [3, 2, 1], x, 190, 17, HUES[0], (i, j) => K2[a].some(b => K1[b][0] === i && K1[b][1] === j) ? HUES[4] : 0); shape(g, q % 2 ? [1, 1] : [2], x + 52, 212, 14, HUES[1]); }); }); { const q = Math.floor(s / 1.1); if (s < 8) g.halo(1, 110 + (q % 3) * 170 + K1[q % 3][1] * 21 + 10, 80 + K1[q % 3][0] * 21 + 10, 15, s); else g.glow(1, 22 + (q % 6) * 102, 184, 88, 60, s); }
    g.say(on(s, .2), 320, 28, 'Take two staircases. Cut the same piece off both.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.4), 320, 62, 'One box: $3$ ways', {w: 600, tone: 'bare', size: 17});
    g.say(on(s, 7), 320, 166, 'Two boxes: $6$ ways. The small piece can lie or stand.', {w: 600, tone: 'bare', size: 17});
    g.say(on(s, 13), 320, 280, 'For $k$ boxes you get $1,3,6,8,6,3,1$ ways.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 17), 320, 336, 'Third shape with two rows, $6-k$ and $k$: its number is the ways for $k$ minus the ways for $k-1$.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 21.6), 320, 392, 'So rows $4$ and $2$ give $6-3=3$. But which three things are these?', {w: 600, tone: 'red', size: 17.5});
  }],
  /* 3 */ [24, 'Cut the shapes', (g, s) => {
    const X = j => 152 + j * 48, n = Math.floor(s / 1.7) % 4; STRIPS.forEach((a, r) => { const k = go(s, .8 + r * .5, 1.6 + r * .5), y = 54 + r * 22; span(7 - 2 * a).forEach(j => { const c = (j - 3 + a) * k; g.box(X(3 + c) + 2, y, 44, 19, ...(j === 0 && s > 8 ? HUES[4] : HUES[[0, 1, 2, 3][a]]), 4, 2); }); }); CUTS.forEach((v, j) => g.text(X(j) + 24, 245, v, 21, C.ink, 'center', 700)); g.halo(1, X(n) + 24, 245, 17, s); if (s > 8) STRIPS.forEach((a, r) => { if (a === n) g.glow(1, X(a), 52 + r * 22, 48, 23, s); });
    g.say(on(s, .2), 320, 28, 'Put the ways together as strips with one middle.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 8), 320, 290, 'How many strips start at $k$? $\\;1,2,3$ and $2$, as we want.', {w: 600, tone: 'red', size: 17.5});
    g.say(on(s, 14), 320, 332, 'It works for this pair of shapes. Does it always?', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 18), 320, 389, 'Yes: **Aaron Lauda** and **Greta Panova** give a rule, in a preprint from December $2026$.', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 4 */ [25, 'Forests', (g, s) => {
    const t = Math.floor(s * 5) % 99, now = s < 13 ? t : GOOD[Math.floor(s / 2) % 2], X5 = [60, 170, 320, 470, 580]; g.line([[84, 110], [556, 110]], C.line, 3); TOWERS[now].forEach((l, i) => { g.disc(X5[i], 110, 6, C.paper, C.paper, 0); mid(g, l, X5[i], 110, 15, s < 13 ? HUES[2] : HUES[0]); }); ['+1', '+2', '+3', '−3', '−2', '−1'].forEach((v, i) => g.text([20, 115, 236, 404, 526, 618][i], 74, v, 18, i < 3 ? C.deep : C.red, 'center', 700)); TOWERS.forEach((_, i) => { const x = 40 + (i % 33) * 17, y = 192 + Math.floor(i / 33) * 19, seen = s > 13 || i <= t && s * 5 < 99 || s * 5 >= 99, good = GOOD.includes(i); g.box(x, y, 14, 16, ...(seen ? good ? HUES[0] : HUES[4] : [C.paper, C.line]), 3, 1.8); if (i === now) g.halo(1, x + 7, y + 8, 14, s); });
    g.say(on(s, .2), 320, 28, 'Build a tower of shapes.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 2), 320, 281, 'Add $1$, $2$ and $3$ boxes: the rows of the first shape. Then take $3$, $2$ and $1$ away: the rows of the second.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 9), 320, 337, 'There are $99$ such towers. Each one gets some test numbers.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 14), 320, 381, 'If one of them is negative, the tower is out. Only **two** pass.', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 19), 320, 411, 'green: passed · red: out', {w: 600, tone: 'bare', size: 17});
  }],
  /* 5 */ [26, 'Forests', (g, s) => {
    const j = Math.floor(s / 2.6) % 3 + 1, Z = 24; [[130, [2, 1]], [300, [3, 2, 1]], [470, [2, 1]]].forEach(([x, l], q) => { mid(g, l, x, 108, Z, HUES[q === 1 ? 2 : 0], (a, b) => b < j ? HUES[1] : 0); g.text(x, 168, (q === 1 ? '− 2 · ' : q ? '+ ' : '') + under(l, j), 21, q === 1 ? C.red : C.ink, 'center', 700); }); g.text(552, 168, '+ ' + 3 * j, 21, C.ink, 'center', 700); [1, 2, 3].forEach((v, i) => { const x = 220 + i * 100, k = go(s, 2 + i * 2.6, 2.8 + i * 2.6); g.box(x - 24, 206, 48, 40, ...HUES[1], 9, 2.8); g.fade(k, () => g.text(x, 227, v, 23, C.ink, 'center', 700)); if (v === j) g.halo(1, x, 226, 30, s); });
    g.say(on(s, .2), 320, 28, 'The numbers of the first tower', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.4), 572, 100, 'gold: the first $1$, $2$ or $3$ columns', {w: 124, tone: 'gold', size: 17});
    g.say(on(s, 5), 320, 278, 'Gold boxes: left, minus twice the middle, plus right.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 11), 320, 320, 'In the middle of the tower you add $3$ for every column.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 15), 320, 362, 'You get the leaves $1$, $2$ and $3$. The second tower gets $1$ and $1$.', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 20), 320, 404, 'Large numbers can grow into whole trees, so it’s a **forest**.', {w: 600, tone: 'gold', size: 17.5});
  }],
  /* 6 */ [26, 'Forests', (g, s) => {
    const u = 52, v = 29, x0 = 60, y0 = 252, W = WALKS[0], n = Math.floor(s / 2.4) % 6, f = Math.min(1, s % 2.4 / 1.9); g.line([[x0 - 14, y0], [x0 + 6 * u + 14, y0]], C.ink, 2.6); [1, 3, 6].forEach((d, i) => { g.line([[x0 + d * u, y0], [x0 + d * u, 66]], C.line, 2, [5, 6]); g.text(x0 + (d + [0, 1, 3][i]) * u / 2, 270, i + 1, 18, C.brown, 'center', 700); }); W.forEach((w, i) => { if (i !== n && (s > 14.4 || i < n)) path(g, w, x0, y0, u, v, C.line); }); path(g, W[n], x0, y0, u, v, C.red); { const [a, h] = onWalk(W[n], f); ball(g, [x0 + a * u, y0 - h * v], 9, HUES[4]); g.halo(1, x0 + a * u, y0 - h * v, 17, s, C.red); }
    g.say(on(s, .2), 320, 28, 'The leaves make a walk.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.4), 512, 92, 'Leaf $d$ gives $d$ steps: first some down, then the rest up.', {w: 230, size: 17.5, tone: 'gold'});
    g.say(on(s, 6), 512, 164, 'Never below the ground!', {w: 230, size: 17.5, tone: 'red'});
    g.say(on(s, 10), 512, 222, 'The leaves $1,2,3$ give $6$ walks.', {w: 230, size: 17.5, tone: 'blue'});
    g.say(on(s, 15), 320, 312, 'Every single walk is easy to check. That’s what a good rule needs.', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 19), 320, 364, 'The numbers of steps down are the **marks** in the forest.', {w: 600, tone: 'blue', size: 17.5});
  }],
  /* 7 */ [25, 'Forests', (g, s) => {
    const n = Math.floor(s / 1.8) % 4, R = [66, 206, 376, 550]; ENDS.forEach((E, q) => { E.forEach(([t, w], i) => { const k = go(s, 1 + q * 1.4 + i * .5, 2 + q * 1.4 + i * .5), U = 14, V = 12, x = R[q] + (i - (E.length - 1) / 2) * 60 - (w.length - 1) * U / 2 * .62, y = 156 - (q ? 0 : 0); g.fade(k, () => { g.line([[x - 3, y], [x + (w.length - 1) * U * .62 + 3, y]], C.ink, 1.8); path(g, w, x, y, U * .62, V, t ? C.brown : C.teal, k); }); if (q === n) { const [a, h] = onWalk(w, lap(s, 0, 1.8)); ball(g, [x + a * U * .62, y - h * V], 5, HUES[4]); } }); mid(g, [6 - q, q].filter(v => v), R[q], 194, 13, HUES[2]); g.text(R[q], 230, E.length, 26, C.ink, 'center', 700); if (q === n) g.glow(1, R[q] - 60, 176, 120, 36, s); });
    g.say(on(s, .2), 320, 28, 'Now sort the $8$ walks by where they end.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 2), 320, 62, 'green: first tower · brown: second tower', {w: 600, tone: 'bare', size: 17});
    g.say(on(s, 8), 320, 272, 'End at height $6-2k$: these walks belong to the shape with rows $6-k$ and $k$.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 13), 320, 328, 'So the numbers $1,2,3,2$ really count walks. Nothing is subtracted!', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 18), 320, 384, 'It works for any two shapes, as long as the third has at most two rows.', {w: 600, tone: 'blue', size: 17.5});
  }],
  /* 8 */ [22, 'More shapes', (g, s) => {
    const k = bob(s, 6), tip = (l, x, y, z, hue, on) => l.forEach((v, i) => span(v).forEach(j => { const a = on ? k : 0; g.box(x + mix(j, i, a) * z, y + mix(i, j, a) * z, z - 2, z - 2, ...hue, 3, 2); })); tip([3, 2, 1], 62, 82, 26, HUES[0], 0); tip([4, 1, 1], 240, 76, 26, HUES[1], 1); tip([2, 2, 2], 452, 82, 26, HUES[2], 1); [[196, 'and'], [394, '→']].forEach(([x, t]) => g.text(x, 120, t, 20, C.soft)); g.line([[236, 72], [318, 154]], C.rust, 2, [5, 6]); g.line([[448, 78], [530, 160]], C.rust, 2, [5, 6]); { const p = lap(s, 0, 2.4); ball(g, [236 + 82 * p, 72 + 82 * p], 6, HUES[4]); ball(g, [448 + 82 * p, 78 + 82 * p], 6, HUES[4]); { const c = Math.floor(s / 1.5) % 2; g.halo(1, c ? 489 : 277, c ? 119 : 113, 58, s); } }
    g.say(on(s, .2), 320, 28, 'Tip two of the three shapes: the number stays the same.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 4), 320, 226, 'For cups: tipping over changes the sign for every odd shuffle. Two times minus is plus.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 10), 320, 288, 'So two columns turn into two rows, and the rule works again.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 15), 320, 340, 'Here the number is $1$, before and after.', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 9 */ [25, 'More shapes', (g, s) => {
    const X = i => 60 + i * 80, n = Math.floor(s / 1.6) % 7; CUTS.forEach((v, i) => { const k = go(s, .8 + i * .5, 1.6 + i * .5), old = HOOKS[i - 1] || 0, now = HOOKS[i] || 0; span(v).forEach(q => { const hot = q < old; g.box(X(i), 190 - q * 15 * k, 44, 13, ...(s > 7 ? hot ? HUES[1] : HUES[2] : HUES[0]), 3, 2); }); g.text(X(i) + 22, 190 - (v - 1) * 15 - 13, v, 18, C.ink, 'center', 700); if (i < 6 && s > 9) { g.fade(go(s, 9 + i * .5, 9.6 + i * .5), () => { mid(g, [6 - i, ...span(i).map(() => 1)], X(i) + 24, 238, 9, HUES[2]); if (now) g.arrow([X(i) + 47, 196 - now * 6], [X(i) + 76, 196 - now * 6], C.rust, 3); }); } }); g.glow(1, X(n) - 3, 190 - (CUTS[n] - 1) * 15 - 4, 50, CUTS[n] * 15 + 6, s);
    g.say(on(s, .2), 320, 28, 'The hooks: cut again, but tip one small piece over.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 7), 320, 294, 'Each pile belongs to **two** hooks. Gold was already in the pile before.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 12), 320, 336, 'So the hooks get the blue numbers $1,2,4,4,2,1$.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 17), 320, 392, '**Jonah Blasiak** found a rule in $2017$ that counts the blue ones directly, for any two other shapes.', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 10 */ [23, 'More shapes', (g, s) => {
    LEFT.forEach(([n, a, b], i) => { const x = 40 + i * 84, share = (a / b) ** 3, k = go(s, 1 + i * .8, 2 + i * .8), h = 170; g.box(x, 82, 58, h, ...HUES[0], 5, 2.4); g.box(x, 82 + h * (1 - share * k), 58, h * share * k || .1, ...HUES[4], 5, 2.4); g.text(x + 29, 268, n, 18, C.ink, 'center', 700); g.fade(k, () => g.text(x + 29, 98, (share < .01 ? '< 1' : Math.round(share * 100)) + ' %', 17, C.ink, 'center', 700)); }); { const i = Math.floor(s / 1.1) % 7; g.halo(1, 69 + i * 84, 268, 17, s, C.red); }
    g.say(on(s, .2), 320, 28, 'How many triples do these rules miss?', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 2), 320, 62, 'below: the number of boxes · red: no rule yet', {w: 600, tone: 'bare', size: 16.5});
    g.say(on(s, 8), 320, 306, 'With $6$ boxes it’s $1$ triple out of $1331$.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 12), 320, 348, 'With $20$ boxes it’s most of them.', {w: 600, tone: 'red', size: 17.5});
    g.say(on(s, 16), 320, 390, 'So for large shapes you need a different idea.', {w: 600, tone: 'gold', size: 17.5});
  }],
  /* 11 */ [26, 'Almost all triples', (g, s) => {
    const w = v => v / 4096 * 520, k = go(s, 7, 10); g.box(60, 78, w(4096), 44, ...HUES[0], 6, 2.8); g.text(60 + w(1500), 101, 4096, 23, C.ink, 'center', 700); g.box(60 + w(4096) + 6, 78, w(144) + 2, 44, ...HUES[2], 5, 2.8); g.text(594, 64, 144, 17, C.ink, 'center', 700); [0, 1].forEach(i => { const a = 60 + i * (w(320) + 6), b = 60 + w(4096) - w(320) * (2 - i); g.box(mix(a, b, k), mix(148, 81, k), w(320) - 2, 38, ...HUES[4], 5, 2.6); g.text(mix(a, b, k) + w(320) / 2 - 1, mix(148, 81, k) + 19, 320, 17, C.ink, 'center', 700); }); if (k === 1) { const f = bob(s, 4); g.halo(1, 60 + mix(0, w(3456), f), 134, 9, s); g.text(330, 160, '4096 − 640 + 144 = 3600', 22, C.deep, 'center', 700); } else g.halo(1, 60 + w(320) * (Math.floor(s) % 2 + .5), 167, 24, s, C.red);
    g.say(on(s, .2), 320, 28, 'The old recipe for three staircases: plus and minus', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 2, 6.6), 430, 166, 'These parts have a minus.', {w: 300, tone: 'red', size: 17.5});
    g.say(on(s, 7), 320, 232, 'Take them away from the **first** part. It’s easy to work out, and it’s larger.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 13), 320, 290, 'Then only plus parts are left: $3600\\div720=5$.', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 17), 320, 344, '**Igor Pak** and **Zachary Slonim** use this trick for large shapes, in a preprint from December $2026$.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 22), 320, 398, 'In their proof the first part is bigger, and the fractions need care.', {w: 600, tone: 'bare', size: 17});
  }],
  /* 12 */ [25, 'Almost all triples', (g, s) => {
    const n = Math.floor(s / 2.2) % 4; span(4).forEach(q => { const l = TYPICAL[(n * 4 + q) % 12], x = 28 + q * 122; g.fade(go(s % 2.2, 0, .3), () => shape(g, l, x, 74, 5, HUES[q % 3])); }); shape(g, span(30).map(() => 2), 556, 62, 5.4, HUES[4]); { const q = Math.floor(s / .55) % 4; g.glow(1, 24 + q * 122, 68, 104, 140, s); if (s > 12) g.halo(1, 562, 160, 20, s, C.red); }
    g.say(on(s, .2), 320, 28, 'Random shapes with $60$ boxes', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 3), 250, 232, 'Most shapes look like this: not long and thin.', {w: 440, tone: 'green', size: 17.5});
    g.say(on(s, 8), 285, 274, 'If all three are like that and huge, the trick always works.', {w: 530, tone: 'blue', size: 17.5});
    g.say(on(s, 13), 320, 328, 'So **one** rule is right for almost all triples. The share of the others is at most a constant divided by $n$.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 18.6), 320, 393, 'For smaller $n$ the rule is only a finite list. A first estimate for “huge” is about $10^{22}$ boxes.', {w: 600, tone: 'red', size: 17.5});
  }],
  /* 13 */ [25, 'What is left', (g, s) => {
    const n = Math.floor(s / 2.4) % 4, z = 34; SEVEN.forEach((l, i) => { mid(g, l, 70 + (i % 2) * 90, 110 + Math.floor(i / 2) * 84, 15, i === n ? HUES[4] : HUES[2]); if (i === n) g.halo(1, 70 + (i % 2) * 90, 110 + Math.floor(i / 2) * 84, 40, s, C.red); }); SEVEN.forEach((l, i) => { mid(g, l, 330 + i * 56, 82, 9, HUES[2]); mid(g, l, 280, 130 + i * z, 8, HUES[2]); SEVEN.forEach((_, j) => { g.box(304 + j * 56, 113 + i * z, 52, 31, ...HUES[4], 5, 2.2); g.text(330 + j * 56, 131 + i * z, TIMES7[n][i][j], 20, C.ink, 'center', 700); }); }); { const c = Math.floor(s * 3) % 16; g.halo(1, 330 + c % 4 * 56, 130 + Math.floor(c / 4) * z, 15, s, C.red); }
    g.say(on(s, .2), 320, 28, 'Seven boxes: these $4$ shapes are left, so $64$ triples.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 4), 320, 271, 'A computer finds every number. But **what** do they count?', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 9), 320, 325, '**Guo**, **Kang** and **Xiong** count coloured fillings, for all triples. But you can’t check one filling on its own.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 16), 320, 393, 'Igor Pak believes that there’s **no** good rule for all triples. Nobody has proved that, either.', {w: 600, tone: 'red', size: 17.5});
  }],
  /* 14 */ [20, 'What is left', (g, s) => {
    const n = Math.floor(s / 1.7) % 4; path(g, WALKS[0][2], 40, 170, 17, 17, C.teal); ball(g, [40 + onWalk(WALKS[0][2], bob(s, 4))[0] * 17, 170 - onWalk(WALKS[0][2], bob(s, 4))[1] * 17], 7, HUES[4]); g.line([[34, 171], [150, 171]], C.ink, 2.2); mid(g, [4, 1, 1], 236, 130, 22, HUES[2]); shape(g, TYPICAL[1], 346, 84, 6.4, HUES[1]); mid(g, [3, 2, 1], 546, 130, 24, HUES[4]); ['two rows', 'hooks', 'almost all, if huge', 'every triple'].forEach((t, i) => g.text([92, 236, 384, 546][i], 232, t, 17, i > 2 ? C.red : C.deep)); g.halo(1, [92, 236, 384, 546][n], 130, 40, s, n > 2 ? C.red : C.rust);
    g.say(on(s, .2), 320, 34, 'Where it stands', {w: 560, tone: 'big', size: 21});
    g.say(on(s, 2.4), 200, 282, '**Solved**', {w: 250, tone: 'green', size: 17.5});
    g.say(on(s, 5), 530, 280, '**Open**', {w: 200, tone: 'red', size: 17.5});
    g.say(on(s, 8), 320, 346, 'One rule for all triples, with things that you can check fast. Or a proof that there’s none.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 13), 320, 403, 'The walks and the “almost all” rule come from new preprints.', {w: 600, tone: 'blue', size: 17.5});
  }],
]};
});
