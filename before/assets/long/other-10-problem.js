longFilms.add('other-10-problem', K => {
const {span, C, go, mix, on, years} = K;
/* ---- piles: the stamps from top to bottom. Fold i joins stamps i and i + 1: on the right for odd i, on the left for even i ---- */
const places = o => { const p = []; o.forEach((v, i) => { p[v] = i; }); return p; }, clash = ([a, b], [c, d]) => { [a, b] = [Math.min(a, b), Math.max(a, b)]; [c, d] = [Math.min(c, d), Math.max(c, d)]; return a < c && c < b && b < d || c < a && a < d && d < b; };
const folds = o => { const p = places(o); return span(o.length - 1).map(i => [p[i + 1], p[i + 2], i % 2 ? -1 : 1]); }, legal = o => { const f = folds(o); return f.every((a, i) => f.every((b, j) => j <= i || a[2] !== b[2] || !clash(a, b))); };
const grow = o => span(o.length + 1).map(i => [...o.slice(0, i), o.length + 1, ...o.slice(i)]).filter(legal), allOf = n => { let a = [[1]]; for (let k = 1; k < n; k++) a = a.flatMap(grow); return a; };
const COUNT = span(9).map(i => allOf(i + 1).length), THREE = allOf(3), FOUR = allOf(4), perms = n => n ? perms(n - 1).flatMap(p => span(n).map(i => [...p.slice(0, i), n, ...p.slice(i)])) : [[]], ALL4 = perms(4).sort((a, b) => a.join('') - b.join('')), SHARE = COUNT.slice(0, 8).map((v, i) => v / perms(i + 1 > 7 ? 7 : i + 1).length / (i + 1 > 7 ? 8 : 1));
// A map: stamps numbered row by row; four kinds of folds, by direction and by odd or even line.
const sheet = (m, n) => { const id = (r, c) => r * n + c + 1, kinds = [[], [], [], []]; span(m).forEach(r => span(n).forEach(c => { if (c < n - 1) kinds[c % 2].push([id(r, c), id(r, c + 1)]); if (r < m - 1) kinds[2 + r % 2].push([id(r, c), id(r + 1, c)]); })); return kinds; };
const MAP = ALL4.filter(o => { const p = places(o); return sheet(2, 2).every(f => f.every((a, i) => f.every((b, j) => j <= i || !clash(a.map(v => p[v]), b.map(v => p[v]))))); }), SQUARES = ['1', '8', '1 368', '300 608', '186 086 600', '123 912 532 224'];
const REST = [1406, 4210, 12198, 37378, 111278, 346846, 1053874, 3328188, 10274466, 32786630, 102511418].map((r, i) => r * (i + 10)), STRIP = [...COUNT, ...REST], STEP = STRIP.slice(1).map((v, i) => v / STRIP[i]), ROOT = STRIP.map((v, i) => v ** (1 / (i + 1))), INSIDE = FOUR.filter(o => { const [a, b] = folds(o).filter(f => f[2] < 0)[0].slice(0, 2).sort((x, y) => x - y), q = o.indexOf(4); return a < q && q < b; });
/* ---- drawing ---- */
const HUE = [[C.sky, C.blue], [C.sand, C.rust], [C.mint, C.teal], [C.lilac, C.plum], [C.blush, C.red], ['#e9efc9', '#7a8a2a'], [C.gold, C.brown], ['#e3e6ea', '#546675']];
// half a ring from [x, a] to [x, b], opening to side q
const bend = (x, a, b, q, wide = .62) => { const c = (a + b) / 2, r = (b - a) / 2, w = Math.min(Math.abs(r) * wide + 5, 60); return span(25).map(i => { const t = -Math.PI / 2 + i * Math.PI / 24; return [x + q * w * Math.cos(t), c + r * Math.sin(t)]; }); };
const pile = (g, o, x, y, w, d, {k = () => 1, names = 1, red = [], thick = 4} = {}) => { const p = places(o), Y = i => y + i * d; folds(o).forEach(([a, b, q], i) => { const t = k(i + 1); if (t > 0) g.grow(bend(q > 0 ? x + w : x, Y(a), Y(b), q), t, red.includes(i + 1) ? C.red : C.soft, red.includes(i + 1) ? thick + 1.5 : thick); }); o.forEach((v, i) => g.fade(k(v - 1), () => { const h = d * .66; g.box(x, Y(i) - h / 2, w, h, ...HUE[v - 1], 4, 2); if (names) g.text(x + w / 2, Y(i) + 1, v, Math.min(20, d * .56), C.ink); })); };
const tiny = (g, o, x, y, ok) => { g.box(x - 27, y - 15, 54, 30, ok ? C.mint : C.blush, ok ? C.teal : C.red, 5, 1.8); g.text(x, y + 1, o.join(''), 17, C.ink); };
// The strip seen from the side while it closes like an accordion. t from 0 (flat) to 1 (a pile).
const accordion = (g, t, x, y, n) => { const L = mix(78, 130, t), a = t * (Math.PI - .16); let p = [x, y]; const Q = [p]; span(n).forEach(i => { const u = i % 2 ? a : 0; p = [p[0] + L * Math.cos(u), p[1] + L * Math.sin(u) + (i % 2 ? 0 : 16 * t)]; Q.push(p); }); span(n).forEach(i => { g.line([Q[i], Q[i + 1]], HUE[i][1], 11); const m = [(Q[i][0] + Q[i + 1][0]) / 2, (Q[i][1] + Q[i + 1][1]) / 2]; g.disc(...m, 13, HUE[i][0], HUE[i][1], 2); g.text(...m, i + 1, 17, C.ink); }); };
return {name: 'Folding stamps and maps: the problem', poster: 57, logic: {legal, allOf, COUNT, THREE, FOUR, ALL4, SHARE, MAP, SQUARES, STRIP, STEP, ROOT, INSIDE, sheet}, scenes: [
  /* 1 */ [21, 'Folding a strip', (g, s) => {
    accordion(g, go(s, 3, 10), mix(48, 140, go(s, 3, 10)), mix(200, 130, go(s, 3, 10)), 4);
    g.say(on(s, .3), 320, 36, 'Take a strip of four stamps and fold it.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'You may fold only along the lines between the stamps.', {tone: 'blue'}], [7, 'At the end you have a **pile**, one stamp wide.', {tone: 'green'}], [11.5, 'Read the numbers from top to bottom. Here: $1,2,3,4$.', {tone: 'gold'}], [16, 'Which other orders can you get?']], {x: 518, top: 78, w: 232, gap: 14});
  }],
  /* 2 */ [22, 'Folding a strip', (g, s) => {
    THREE.forEach((o, i) => { const x = 52 + (i % 3) * 128, y = 100 + Math.floor(i / 3) * 140, a = 1.6 + i * 1.2; g.fade(go(s, a, a + .4), () => pile(g, o, x, y, 48, 30, {k: v => go(s, a + v * .3, a + .4 + v * .3)})); });
    g.say(on(s, .3), 320, 36, 'With three stamps every order works.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Here you see the pile from the side. The grey curves are the **folds**.', {tone: 'blue'}], [7, 'The fold between 1 and 2 is on the right. The next one is on the left.', {tone: 'gold'}], [13.5, 'All $6$ orders are possible: $T(3)=6$.', {tone: 'green'}]], {x: 524, top: 86, w: 220, gap: 16});
  }],
  /* 3 */ [23, 'Folding a strip', (g, s) => {
    pile(g, [1, 3, 2, 4], 150, 116, 96, 58, {k: v => go(s, 1.6 + v * 1.5, 2.6 + v * 1.5), red: s > 9 ? [1, 3] : [], thick: 5}); if (s > 9.5) g.halo(1, 246 + 40, 203, 22, s, C.red); g.fade(go(s, 12, 12.6), () => { g.cross(204, 358, 15); g.text(236, 359, 'impossible', 21, C.red, 'left'); });
    g.say(on(s, .3), 320, 36, 'With four stamps something goes wrong.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Try the order $1,3,2,4$.', {tone: 'blue'}], [6, 'On the right there are two folds: 1 to 2, and 3 to 4.', {tone: 'gold'}], [9.5, 'They **cross**! The paper would have to go through itself.', {tone: 'red'}], [16, 'So this order can’t be folded.', {tone: 'red'}]], {x: 520, top: 82, w: 226, gap: 15});
  }],
  /* 4 */ [22, 'Folding a strip', (g, s) => {
    [['side by side', [[0, 1], [2, 3]], 1], ['one inside the other', [[0, 3], [1, 2]], 1], ['crossing', [[0, 2], [1, 3]], 0]].forEach(([t, f, ok], i) => g.fade(go(s, 1.6 + i * 2.4, 2.1 + i * 2.4), () => { const x = 44 + i * 122, y = 104; span(4).forEach(j => g.line([[x, y + j * 44], [x + 40, y + j * 44]], C.faint, 9)); f.forEach(([a, b], j) => g.line(bend(x + 40, y + a * 44, y + b * 44, 1), ok ? (j ? C.teal : C.blue) : C.red, 5)); ok ? g.tick(x + 40, 282, 12) : g.cross(x + 40, 282, 10); g.text(x + 40, 318, i === 1 ? 'nested' : t, 18, C.ink); }));
    g.say(on(s, .3), 320, 36, 'The rule for two folds on the same side', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'They may lie side by side, or one inside the other.', {tone: 'green'}], [6.4, 'They must never cross.', {tone: 'red'}], [10, 'Folds on **different** sides never disturb each other.', {tone: 'blue'}], [15, 'An order can be folded exactly if no two folds cross.', {tone: 'gold'}]], {x: 524, top: 82, w: 218, gap: 15});
  }],
  /* 5 */ [21, 'How many piles?', (g, s) => {
    ALL4.forEach((o, i) => g.fade(go(s, 1.6 + i * .3, 2 + i * .3), () => tiny(g, o, 60 + (i % 5) * 72, 98 + Math.floor(i / 5) * 48, legal(o)))); g.fade(go(s, 10, 10.6), () => { g.text(206, 346, '16 work, 8 don’t', 23, C.ink); });
    g.say(on(s, .3), 320, 36, 'Test all 24 orders of four stamps.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Green orders can be folded. Red ones have crossing folds.', {tone: 'green'}], [9.5, 'We write $T(n)$ for the number of piles from $n$ stamps.', {tone: 'blue'}], [14, 'So $T(4)=16$.', {tone: 'gold', size: 20}]], {x: 524, top: 90, w: 218, gap: 18});
  }],
  /* 6 */ [22, 'How many piles?', (g, s) => {
    COUNT.forEach((v, i) => g.fade(go(s, 1.6 + i * .5, 2 + i * .5), () => { const y = 100 + i * 30; g.text(48, y, i + 1, 18, C.blue); g.text(150, y, v, 20, C.ink, 'right'); if (i < 8) { const w = SHARE[i] * 150; g.box(196, y - 10, w, 20, C.gold, C.brown, 3, 1.5); g.text(204 + w, y, SHARE[i] >= .995 ? '100%' : SHARE[i] < .1 ? (SHARE[i] * 100).toFixed(1) + '%' : Math.round(SHARE[i] * 100) + '%', 16.5, C.soft, 'left'); } })); g.fade(go(s, 1.2, 1.6), () => { g.text(48, 72, 'n', 17, C.soft); g.text(130, 72, 'T(n)', 17, C.soft); g.text(262, 72, 'share of all orders', 17, C.soft); });
    g.say(on(s, .3), 320, 36, 'Longer strips', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'The number of piles grows quickly.', {tone: 'blue'}], [6.5, 'But the number of **all** orders grows much faster. So most orders can’t be folded.', {tone: 'gold'}], [12, 'Can you find a formula? $1,2,6,16,50,144,\\dots$', {tone: 'green'}], [16.5, 'Nobody has found one so far.', {tone: 'red'}]], {x: 526, top: 80, w: 214, gap: 14});
  }],
  /* 7 */ [23, 'Where it comes from', (g, s) => {
    years(g, on(s, .2), ['1891', '1968', '1971'], s < 9 ? 0 : s < 14.5 ? 1 : 2); if (s < 14.5) pile(g, s < 9 ? [2, 4, 3, 1] : [5, 4, 1, 2, 3], 150, s < 9 ? 104 : 98, 100, s < 9 ? 56 : 45, {k: v => s < 9 ? go(s, 1 + v * .6, 1.6 + v * .6) : go(s, 9 + v * .4, 9.5 + v * .4)}); else g.fade(go(s, 14.5, 15), () => span(9).forEach(i => { const x = 104 + (i % 3) * 70, y = 90 + Math.floor(i / 3) * 70; g.box(x, y, 68, 68, ...HUE[i % 8], 3, 2); g.text(x + 34, y + 35, i + 1, 24, C.ink); }));
    g.say(on(s, .3), 320, 36, 'An old puzzle from France', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, '1891: **Édouard Lucas** prints the question in a book on numbers. The book says it comes from **Émile Lemoine**.', {tone: 'blue'}], [9, '1968: Koehler and Lunnon study the strip with computers and clever rules.', {tone: 'green'}], [14.5, '1971: **W. F. Lunnon** counts foldings of whole **maps**.', {tone: 'gold'}]], {x: 512, top: 68, w: 242, gap: 13, bottom: 374});
  }],
  /* 8 */ [23, 'Maps', (g, s) => {
    const z = 62, x0 = 40, y0 = 104; span(4).forEach(i => { const x = x0 + (i % 2) * z, y = y0 + Math.floor(i / 2) * z; g.box(x, y, z - 2, z - 2, ...HUE[i], 3, 2.5); g.text(x + z / 2, y + z / 2, i + 1, 24, C.ink); }); g.fade(go(s, 2, 2.5), () => { g.line([[x0 + z - 1, y0 - 12], [x0 + z - 1, y0 + 2 * z + 10]], C.red, 3, [6, 5]); g.line([[x0 - 12, y0 + z - 1], [x0 + 2 * z + 10, y0 + z - 1]], C.red, 3, [6, 5]); }); MAP.forEach((o, i) => g.fade(go(s, 8 + i * .5, 8.4 + i * .5), () => tiny(g, o, 242 + (i % 2) * 82, 110 + Math.floor(i / 2) * 46, 1))); g.fade(go(s, 14, 14.5), () => g.text(284, 296, '8 piles', 22, C.deep));
    g.say(on(s, .3), 320, 36, 'A map has folds in two directions.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'The smallest map has $2\\times2$ squares.', {tone: 'blue'}], [5.5, 'Now all folds have to fit together: left and right, top and bottom.', {tone: 'gold'}], [13.5, 'Only $8$ of the $24$ orders work.', {tone: 'green'}], [18, 'We write $F(2,2)=8$.', {tone: 'blue'}]], {x: 524, top: 82, w: 218, gap: 14});
  }],
  /* 9 */ [22, 'Maps', (g, s) => {
    SQUARES.forEach((t, i) => g.fade(go(s, 1.6 + i * .9, 2.1 + i * .9), () => { const y = 100 + i * 42, n = i + 1, z = 28 / n; span(n * n).forEach(j => g.box(40 + (j % n) * z, y - 14 + Math.floor(j / n) * z, z, z, C.sky, C.blue, 0, 1)); g.text(118, y, n + ' × ' + n, 18, C.blue); g.text(380, y, t, 20, C.ink, 'right'); }));
    g.say(on(s, .3), 320, 36, 'Square maps', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'These are the numbers $F(1,1)$ to $F(6,6)$.', {tone: 'blue'}], [7.5, 'From $5\\times5$ on you need a clever computer search.', {tone: 'gold'}], [11, 'The numbers for $8\\times8$ and $9\\times9$ were found only in 2026.', {tone: 'green'}], [16, 'A real road map has many more squares.', {tone: 'red'}]], {x: 524, top: 82, w: 218, gap: 14});
  }],
  /* 10 */ [25, 'The question', (g, s) => {
    g.say(on(s, .3), 320, 42, 'What we want to know', {tone: 'big', size: 23, w: 460});
    g.say(on(s, 1.6), 320, 108, '$F(m,n)$: the number of piles from a map with $m$ rows and $n$ columns. A strip is $T(n)=F(1,n)$.', {w: 590, size: 19, tone: 'blue'});
    g.say(on(s, 7), 166, 206, '**1.** Is there a formula for $F(m,n)$ ? Or just for $T(n)$ ?', {w: 284, tone: 'green', size: 19}); g.say(on(s, 11.5), 478, 206, '**2.** $T(n)$ grows like $\\lambda^n$. What is the number $\\lambda$ exactly?', {w: 284, tone: 'gold', size: 19});
    g.say(on(s, 16.5), 320, 306, '**3.** Do the steps $T(n+1)/T(n)$ settle down to $\\lambda$ ?', {w: 520, tone: 'gold', size: 19}); g.say(on(s, 20.5), 320, 378, 'All three questions are **open**.', {w: 360, tone: 'red', size: 19});
  }],
  /* 11 */ [23, 'The question', (g, s) => {
    const X = n => 44 + n * 16.5, Y = v => 372 - (v - 1) * 104, k = go(s, 2, 9); [1, 2, 3].forEach(v => { g.line([[X(0), Y(v)], [X(20) + 6, Y(v)]], C.faint, 1.5); g.text(28, Y(v), v, 17, C.soft); }); g.line([[X(0), Y(3.5)], [X(20) + 6, Y(3.5)]], C.red, 2, [7, 6]); g.text(28, Y(3.5), '3.5', 16.5, C.red); const pts = STEP.map((v, i) => [X(i + 2), Y(v)]); g.grow(pts, k, C.brown, 3); pts.slice(0, Math.ceil(pts.length * k)).forEach(p => g.disc(...p, 4.5, C.gold, C.brown, 1.5)); g.grow(ROOT.map((v, i) => [X(i + 1), Y(v)]), go(s, 11, 16), C.teal, 4); g.text(X(10), 400, 'n, from 1 to 20', 17, C.soft);
    g.say(on(s, .3), 320, 36, 'How fast do the strip numbers grow?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'Gold: each number divided by the one before, $T(n+1)/T(n)$.', {tone: 'gold'}], [7, 'The values jump up and down. But they seem to calm down.', {tone: 'gold'}], [11, 'Green: the average growth $T(n)^{1/n}$. It climbs slowly.', {tone: 'green'}], [17, 'Both seem to aim at about $3.5$.', {tone: 'red'}]], {x: 524, top: 76, w: 220, gap: 13});
  }],
  /* 12 */ [23, 'Why it is hard', (g, s) => {
    const o = INSIDE[0]; pile(g, o, 150, 112, 96, 58, {k: v => go(s, 1.4 + v * .8, 2 + v * .8), thick: 5}); const p = o.indexOf(4); if (s > 6) { g.halo(on(s, 6), 150, 112 + p * 58, 18, s, C.red); }
    g.say(on(s, .3), 320, 36, 'Where can stamp number 5 go?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'This is the pile $' + o.join(',') + '$. The strip ends with stamp 4.', {tone: 'blue'}], [6, 'Its free edge is **locked in** behind a fold.', {tone: 'red'}], [10.5, 'Then only a few places are left for the next stamp.', {tone: 'gold'}], [15.5, 'So you can’t go from $n$ to $n+1$ by a simple rule. The whole pile matters.', {tone: 'red'}]], {x: 520, top: 80, w: 226, gap: 14});
  }],
  /* 13 */ [22, 'Why it is hard', (g, s) => {
    const o = [3, 2, 1, 4, 7, 6, 5], X = v => 62 + v * 48, y = 210; g.line([[30, y], [386, y]], C.soft, 9); g.line([[30, y], [386, y]], '#fff', 1.5, [9, 8]); const q = places(o), arc = (a, b, up) => span(25).map(i => { const c = (X(a) + X(b)) / 2, r = (X(b) - X(a)) / 2, t = Math.PI - i * Math.PI / 24; return [c + r * Math.cos(t), y + (up ? -1 : 1) * Math.abs(r) * 1.02 * Math.sin(t)]; }); const river = [[X(q[1]), 392], ...span(6).flatMap(i => arc(q[i + 1], q[i + 2], i % 2 === 0)), [X(q[7]), 88]]; g.grow(river, go(s, 2, 10), C.blue, 7); o.forEach((v, i) => g.fade(go(s, 2 + v, 2.4 + v), () => { g.disc(X(i), y, 12, C.paper, C.ink, 2); g.text(X(i), y + 1, v, 16.5, C.ink); }));
    g.say(on(s, .3), 320, 36, 'The same pattern in another dress: a river', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'A river crosses a road at some bridges. It never touches itself.', {tone: 'blue'}], [8, 'The bends are arcs above and below the road. They must not cross: the same rule!', {tone: 'green'}], [15, 'Such curves are called **meanders**. Physicists study them too. No formula either.', {tone: 'gold'}]], {x: 524, top: 82, w: 220, gap: 15});
  }],
  /* 14 */ [19, 'Why it is hard', (g, s) => {
    g.say(on(s, .2), 320, 36, 'The problem in one picture', {tone: 'big', size: 23, w: 500}); pile(g, [2, 1, 4, 3], 60, 112, 76, 52, {k: v => go(s, 1 + v * .5, 1.5 + v * .5)}); pile(g, [1, 3, 2, 4], 252, 112, 76, 52, {k: v => go(s, 3.4 + v * .3, 3.9 + v * .3), red: [1, 3]}); g.fade(go(s, 4, 4.5), () => g.tick(98, 330, 14)); g.fade(go(s, 5.4, 6), () => g.cross(290, 330, 12));
    g.stack(s, [[1.6, 'Fold a strip or a map into one pile.'], [4.5, 'On each side the folds must not cross.', {tone: 'green'}], [8, 'How many orders are possible? No formula is known.', {tone: 'gold'}], [12, 'The next film shows what can be proved.', {tone: 'blue'}]], {x: 522, top: 84, w: 222, gap: 14});
  }]
]};
});
