longFilms.add('stanley-07-solution', K => {
const {span, sum, C, go, mix, on, card, chip, years, HUES, minus, CUBE, ring} = K;
/* ---- the net of the cube, and Karu's recipe on tables of numbers ---- */
const EDGES = [...new Set(CUBE.faces.flatMap(f => f.map((v, i) => [v, f[(i + 1) % 4]].sort((a, b) => a - b).join())))].map(e => e.split(',').map(Number)), CUBENET = [[[]], CUBE.points.map((_, i) => [i]), EDGES, CUBE.faces], polyNet = n => [[[]], span(n).map(i => [i]), span(n).map(i => [i, (i + 1) % n])];
const inside = (a, b) => a.every(v => b.includes(v)), ones = net => net.map(l => l.map(() => 1));
const forget = t => t.slice(0, -1), above = (net, t) => t.map((l, k) => l.map((_, i) => sum(t.slice(k).map((q, r) => (-1) ** (t.length - 1 - k - r) * sum(q.filter((_, j) => inside(net[k][i], net[k + r][j]))))))), lower = (net, t) => { const c = forget(t), e = above(net, c); return e.map((l, k) => l.map((v, i) => v - c[k][i])).slice(0, -1); };
const run = (net, w) => [...w].reverse().reduce((h, x) => [...h, x === 'c' ? forget(h.at(-1)) : lower(net, h.at(-1))], [ones(net)]), DC = run(CUBENET, 'dc'), CDW = run(CUBENET, 'cd'), READ = {ccc: run(CUBENET, 'ccc').at(-1)[0][0], dc: DC.at(-1)[0][0], cd: CDW.at(-1)[0][0]};
/* ---- the pentagon: numbers on the edges, differences at the corners ---- */
const EDGE = [1, 2, 1, 2, 3], DIFF = EDGE.map((v, i) => v - EDGE[(i + 4) % 5]), FIVE = run(polyNet(5), 'd').at(-1)[0][0], dd = (f13, f1, f3) => f13 - 2 * f1 - 2 * f3 + 4, QUAD = dd(24 * 4, 16, 24);
const YEARS = ['1994', '1999', '2004', '2006'], LAB = ['nothing', 'corners', 'edges', 'squares'];
// The net as rows of little boxes, the empty face at the bottom.
const net = (g, x, y, w, table, {k = () => 1, look = () => HUES[0], dy = 74, sizes = [1, 8, 12, 6]} = {}) => sizes.forEach((n, l) => { const yy = y - l * dy; g.fade(k(l), () => { g.text(x - 14, yy, LAB[l], 17, C.soft, 'right', 500); span(n).forEach(i => { const z = 26, xx = x + (w - (n - 1) * 28) / 2 + i * 28 - 0; card(g, xx, yy, z, table[l] ? minus(table[l][i]) : '', ...look(l, i), C.ink, 16); }); }); });
const tilt = (cx, cy, u) => ring(0, 0, 1, 5).map(([x, y]) => [cx + x * u, cy + y * u * .5]);
const pillars = (g, cx, cy, u, h, {H = 60, k = 1, look = () => [C.gold, C.brown], tag} = {}) => { const P = tilt(cx, cy, u); g.fade(k, () => { g.area(P, C.mint, C.teal, 3.5); [0, 1, 4, 2, 3].forEach(i => { const [x, y] = P[i], t = Math.max(0, h[i]) * H; g.box(x - 9, y - t, 18, t + 1, ...look(i), 3, 2.2); g.disc(x, y - t, 9, look(i)[0], look(i)[1], 2.4); if (tag) g.text(x, y - t - 20, tag(i), 18, C.brown); }); }); return P; };
return {name: 'Two letters for a solid: the solution', poster: 196, logic: {CUBENET, DC, CDW, READ, EDGE, DIFF, FIVE, QUAD, dd, run, polyNet}, scenes: [
  /* 1 */ [17, 'The answer', (g, s) => {
    years(g, on(s, .2), YEARS, 2); g.say(on(s, .3), 320, 40, 'In October 2004 **Kalle Karu** showed: there is never a minus.', {w: 610, size: 20, tone: 'bare'});
    g.say(on(s, 2.4), 320, 106, '$\\Psi=c^3+6\\,dc+4\\,cd$', {w: 420, size: 27, tone: 'gold'}); g.say(on(s, 4.4), 320, 172, 'Every such number is at least 0, for every sphere-like net.', {w: 580, size: 19.5, tone: 'green'});
    [6, 4].forEach((n, j) => g.fade(on(s, 7.4 + j), () => { span(n).forEach(i => g.box(110 + j * 250 + i * 27, 288 - i * 7, 22, 30 + i * 7, ...HUES[j ? 2 : 3], 4, 2)); g.text(98 + j * 250, 304, n + ' =', 24, C.ink, 'right'); })); g.say(on(s, 9.4), 320, 352, 'His idea: each number is the **size of a space**. A size can’t be negative.', {w: 600, size: 19});
  }],
  /* 2 */ [21, 'Peeling off letters', (g, s) => {
    net(g, 104, 344, 330, DC[0], {k: l => on(s, .8 + l * 1.3)}); g.say(on(s, .3), 320, 32, 'First, a way to read the numbers off the net.', {tone: 'bare', size: 21, w: 600});
    g.say(on(s, 1.4), 540, 96, 'Here is the cube, level by level.', {w: 184}); g.say(on(s, 6.4), 540, 178, 'Write a 1 on every part, and on “nothing” too.', {w: 184, tone: 'gold'}); g.say(on(s, 11), 540, 284, 'Pick a word, like $dc$. Peel off its letters **from the back**.', {w: 184, tone: 'blue'});
    g.say(on(s, 15.4), 320, 402, 'Every letter changes the table a little.', {w: 520, size: 19, tone: 'green'});
  }],
  /* 3 */ [27, 'Peeling off letters', (g, s) => {
    const t = s < 4 ? DC[0] : s < 13.4 ? DC[1] : null, tab = t || [[s < 21 ? 7 : 6], [], []]; g.say(on(s, .3), 320, 32, 'The word $dc$. Its last letter is $c$.', {tone: 'bare', size: 21, w: 600});
    net(g, 104, 344, 330, s < 13.4 ? DC[0] : [[s < 20 ? 7 : 6], DC[0][1]], {k: l => l === 3 ? 1 - go(s, 3, 4) : l === 2 ? 1 - go(s, 9, 10) : l === 1 ? 1 - .75 * go(s, 20, 21) : 1, look: l => l === 0 && s > 13.4 ? HUES[1] : l === 1 && s > 11 && s < 20 ? HUES[2] : HUES[0]});
    g.say(on(s, 2), 540, 98, '**c** means: forget the top level.', {w: 186, tone: 'gold'}); g.say(on(s, 6.4), 540, 190, '**d** means more. First, forget the top level too.', {w: 186, tone: 'blue'});
    g.say(on(s, 10.4), 540, 290, 'Then add up all that is above, with signs $+,-,+$ …', {w: 186, tone: 'blue'});
    g.say(on(s, 13.4, 19.6), 246, 398, '8 corners $-$ itself: $\\ 8-1=7$', {w: 380, size: 19}); g.say(on(s, 20), 246, 398, 'Take away the old number: $\\ 7-1=\\mathbf 6$', {w: 390, size: 19, tone: 'green'}); g.say(on(s, 22.4), 540, 392, 'That is the 6 in $6\\,dc$!', {w: 190, tone: 'green', size: 18});
  }],
  /* 4 */ [25, 'Peeling off letters', (g, s) => {
    const T = CDW[1]; g.say(on(s, .3), 320, 32, 'Now the word $cd$. This time $d$ comes first.', {tone: 'bare', size: 21, w: 600});
    net(g, 104, 344, 330, s < 6.4 ? CDW[0] : [s > 12 ? T[0] : [1], T[1], CDW[0][2].map(() => 0)], {k: l => l === 3 ? 1 - go(s, 2.4, 3.4) : l === 2 ? 1 - .8 * go(s, 9, 10) : l === 1 ? 1 - .8 * go(s, 18, 19) : 1, look: l => l === 0 && s > 12 ? HUES[1] : l === 1 && s > 6.4 && s < 11.4 ? HUES[2] : HUES[0]});
    g.say(on(s, 2.4), 540, 80, 'Forget the squares.', {w: 186}); g.say(on(s, 5), 540, 176, 'At a corner: 3 edges, minus itself, minus the old 1.\n$3-1-1=1$', {w: 186, tone: 'blue', size: 18}); g.say(on(s, 11.4), 540, 290, 'At the bottom:\n$12-8+1=5$,\nthen $5-1=\\mathbf 4$', {w: 186, tone: 'gold'});
    g.say(on(s, 17.4), 246, 398, 'Last, $c$ forgets the corners. **4** is left: $4\\,cd$.', {w: 400, size: 18.5, tone: 'green'});
  }],
  /* 5 */ [18, 'Peeling off letters', (g, s) => {
    g.say(on(s, .3), 320, 40, 'This recipe works for every such net and every word.', {tone: 'bare', size: 21, w: 600});
    [['c', 'forget', C.gold, C.brown], ['d', 'forget, add with signs, take away', C.sky, C.blue]].forEach(([l, t, f, e], i) => g.fade(on(s, 1.6 + i * 1.6), () => { chip(g, 92, 122 + i * 76, 27, l, f, e); g.text(140, 122 + i * 76, t, 23, C.ink, 'left'); }));
    g.fade(on(s, 6), () => { g.halo(1, 466, 198, 1, s, C.red); g.line([[344 + 82, 218], [524, 218]], C.red, 4); });
    g.say(on(s, 6), 320, 284, 'But look: in $d$ there is a **take away**. Who says that the result can’t drop below 0?', {w: 560, size: 20, tone: 'red'}); g.say(on(s, 11.4), 320, 374, 'With numbers alone we can’t tell. So Karu uses spaces.', {w: 560, size: 20, tone: 'green'});
  }],
  /* 6 */ [22, 'From numbers to spaces', (g, s) => {
    const h = span(5).map(i => .55 + .4 * Math.sin(s * .9 + i * 1.9)); pillars(g, 158, 262, 116, h, {k: on(s, 1), H: 86});
    g.say(on(s, .3), 320, 32, 'Take a small shape again: a pentagon.', {tone: 'bare', size: 21, w: 600});
    g.say(on(s, 2), 486, 88, 'Instead of a 1, every corner gets a free number: a height.', {w: 286, tone: 'gold'}); g.say(on(s, 7), 486, 180, 'All ways to choose the 5 heights form a **space**. It has size 5.', {w: 286, tone: 'blue'});
    g.say(on(s, 12), 486, 286, 'Its size is called the **dimension**, $\\dim$: how many numbers you may choose freely.', {w: 286}); g.say(on(s, 17), 320, 392, 'So a table of numbers becomes a net of spaces.', {w: 560, size: 19.5, tone: 'green'});
  }],
  /* 7 */ [23, 'From numbers to spaces', (g, s) => {
    const l = .35 * (1 + Math.sin(s * 1.5)) * on(s, 4.4), h = [.5, .2, .75, .35, .6].map(v => v + l); pillars(g, 158, 272, 116, h, {H: 86}); if (s > 4.4) g.fade(on(s, 4.4), () => { g.arrow([298, 230], [298, 170], C.rust, 5); g.arrow([298, 230], [298, 290], C.rust, 5); });
    g.say(on(s, .3), 320, 32, 'How can a space show “add up with signs”?', {tone: 'bare', size: 21, w: 600});
    g.say(on(s, 2.6), 486, 100, 'New rule: raising **all** heights together counts as nothing.', {w: 270, tone: 'red'}); g.say(on(s, 8), 486, 190, 'One number is lost, so the new size is $5-1=4$.', {w: 270, tone: 'blue'});
    g.say(on(s, 13), 486, 282, 'That is the sum with signs: 5 corners, minus the bottom.', {w: 270, tone: 'gold'}); g.say(on(s, 17.6), 320, 392, 'Good. The sum with signs is a size too, so it is never negative.', {w: 610, size: 19, tone: 'green'});
  }],
  /* 8 */ [22, 'From numbers to spaces', (g, s) => {
    g.say(on(s, .3), 320, 32, 'But now the last step: take away the old number.', {tone: 'bare', size: 21, w: 600});
    const X = 110, box = (x, y, n, c, k) => g.fade(k, () => span(n).forEach(i => g.box(x - 34, y - i * 40, 68, 34, ...HUES[c], 7, 2.6))); box(X, 246, 4, 2, on(s, 1)); box(X + 200, 246, 1, 1, on(s, 1.8)); g.fade(on(s, 1), () => g.text(X, 306, 'new: size 4', 18, C.blue)); g.fade(on(s, 1.8), () => g.text(X + 200, 306, 'old: size 1', 18, C.brown));
    if (s > 5) { g.arrow([X + 44, 263], [X + 44 + 116 * go(s, 5, 6), 263], C.rust, 5); span(3).forEach(i => g.fade(on(s, 9 + i * .4), () => { g.arrow([X + 44, 223 - i * 40], [X + 100, 223 - i * 40], C.soft, 3.5); g.text(X + 116, 223 - i * 40, '0', 22, C.soft); })); }
    g.say(on(s, 5), 494, 112, 'Suppose there is a map from the new space **onto** the old one.', {w: 268, tone: 'gold'}); g.say(on(s, 9), 494, 208, 'Then look at all choices that are sent to 0. They form a space as well.', {w: 268, tone: 'blue'}); g.say(on(s, 13.6), 494, 300, 'Its size is $4-1=3$.', {w: 268, tone: 'green', size: 20});
    g.say(on(s, 16.6), 320, 384, 'A size again, so no minus! All we need is this map.', {w: 580, size: 19.5, tone: 'green'});
  }],
  /* 9 */ [26, 'Karu’s trick', (g, s) => {
    const P = ring(158, 226, 118, 5), mid = P.map((p, i) => { const q = P[(i + 1) % 5]; return [(p[0] + q[0]) / 2, (p[1] + q[1]) / 2]; }), hot = s > 12 ? Math.floor((s - 12) / 1.4) : -1; g.area(P, C.mint, C.teal, 4.5);
    if (hot >= 0 && hot < 5) g.line([mid[(hot + 4) % 5], P[hot], mid[hot]], C.rust, 8); mid.forEach((p, i) => g.fade(on(s, 6 + i * .5), () => chip(g, ...p, 19, EDGE[i], ...HUES[1]))); P.forEach((p, i) => { g.disc(...p, 8, C.paper, C.teal, 2.6); const q = [158 + (p[0] - 158) * 1.2, 226 + (p[1] - 226) * 1.2]; g.fade(on(s, 12 + i * 1.4), () => { g.disc(...q, 18, C.sky, C.blue, 2.6); g.text(...q, minus(DIFF[i]), 19); }); });
    g.say(on(s, .3), 320, 30, 'The trick: use the level that was just forgotten!', {tone: 'bare', size: 21, w: 600});
    g.say(on(s, 2.4), 494, 96, 'The edges are gone from the table. But they can still help.', {w: 270}); g.say(on(s, 6), 494, 186, 'Write a number on every edge. Neighbours must be different.', {w: 270, tone: 'gold'}); g.say(on(s, 11.6), 494, 276, 'At every corner, write the **difference** of its two edges.', {w: 270, tone: 'blue'});
    g.say(on(s, 19.6), 320, 394, 'No difference is 0. And going all the way round, they add up to 0.', {w: 612, size: 18.5, tone: 'green'});
  }],
  /* 10 */ [26, 'Karu’s trick', (g, s) => {
    const h = span(5).map(i => .55 + .4 * Math.sin(s * .7 + i * 1.9)); pillars(g, 158, 262, 112, h, {H: 74, tag: i => minus(DIFF[i])});
    g.say(on(s, .3), 320, 32, 'Now the map: multiply and add up.', {tone: 'bare', size: 21, w: 600});
    g.say(on(s, 2), 490, 92, '$y_1,\\dots,y_5$ are the heights.\n$-2,1,-1,1,1$ are the differences.', {w: 288}); g.say(on(s, 6), 490, 162, '$-2y_1+y_2-y_3+y_4+y_5$', {w: 288, size: 21, tone: 'gold'});
    g.say(on(s, 10), 490, 242, 'Raise all heights together: nothing changes, because the differences add up to 0. So the rule is kept.', {w: 288, size: 17.5, tone: 'blue'});
    g.say(on(s, 16), 490, 342, 'The differences aren’t 0, so every number can come out: **onto**!', {w: 288, size: 18, tone: 'green'}); g.say(on(s, 20.6), 246, 408, 'Sent to 0: size $5-1-1=3$. And $\\Psi=c^2+\\mathbf 3\\,d$.', {w: 460, size: 18.5, tone: 'gold'});
  }],
  /* 11 */ [24, 'Karu’s trick', (g, s) => {
    const cx = 158, cy = 214; g.fade(on(s, 1), () => { g.box(40, 96, 236, 236, C.paper, C.line, 8, 2.5); });
    const L = [t => [mix(48, 268, t), 150 + 60 * Math.sin(t * 5)], t => [mix(70, 250, t), mix(320, 104, t)], t => [150 + 66 * Math.cos(t * 6.28), 226 + 60 * Math.sin(t * 6.28)], t => [mix(48, 268, t), mix(260, 296, t)]]; L.forEach((f, i) => g.grow(span(41).map(j => f(j / 40)), go(s, 5 + i * .9, 6 + i * .9), HUES[i][1], 3.4)); g.fade(on(s, 14.4), () => { g.disc(232, 190, 9, C.gold, C.brown, 3); g.halo(1, 232, 190, 13, s); });
    g.say(on(s, .3), 320, 32, 'Does a good choice exist in every dimension, for every net?', {tone: 'bare', size: 20.5, w: 610});
    g.say(on(s, 1.4), 474, 104, 'Think of all choices as points of a big space.', {w: 300}); g.say(on(s, 5), 474, 184, 'Each part of the net forbids some choices. They only fill a **thin curve**.', {w: 300, tone: 'red'}); g.say(on(s, 10), 474, 274, 'There are finitely many parts, so finitely many curves. They can’t fill the whole space.', {w: 300, tone: 'blue'});
    g.say(on(s, 15), 320, 384, 'So there is a choice that is good for **all parts at once**.\nThat gives the map we wanted.', {w: 560, size: 19.5, tone: 'green'});
  }],
  /* 12 */ [19, 'Never a minus', (g, s) => {
    g.say(on(s, .3), 320, 32, 'Now peel off a whole word, letter by letter.', {tone: 'bare', size: 21, w: 600});
    [['1 everywhere: a line on every part', C.mint, C.teal], ['c: forget the top level', C.gold, C.brown], ['d: keep only what is sent to 0', C.sky, C.blue], ['… until one space is left', C.lilac, C.plum]].forEach(([t, f, e], i) => g.fade(on(s, 1.2 + i * 2), () => { const y = 92 + i * 60; g.box(70, y - 21, 330, 42, f, e, 10, 2.8); g.text(235, y, t, 18.5); if (i) g.arrow([235, y - 39], [235, y - 23], C.rust, 4); }));
    g.say(on(s, 2.6), 526, 110, 'After every step the table holds **sizes of spaces**.', {w: 206, tone: 'blue'}); g.say(on(s, 7.4), 526, 232, 'And there is still no gap, so the next step works too.', {w: 206});
    g.say(on(s, 11.4), 320, 364, 'The size of the last space is the number in front of the word. **So it is at least 0.**', {w: 580, size: 20, tone: 'green'});
  }],
  /* 13 */ [19, 'Never a minus', (g, s) => {
    g.say(on(s, .3), 320, 36, 'What did the proof really use?', {tone: 'bare', size: 21, w: 600});
    [['Counting with signs gives what Euler’s rule says.', 1.6], ['The net has no gaps, just like a sphere.', 4.6]].forEach(([t, a], i) => { g.fade(on(s, a), () => g.tick(70, 104 + i * 66, 13)); g.say(on(s, a), 346, 104 + i * 66, t, {w: 500, size: 20, tone: 'green'}); });
    g.fade(on(s, 8), () => g.cross(70, 236, 11)); g.say(on(s, 8), 346, 236, 'No flat sides, and no good order of gluing.', {w: 500, size: 20, tone: 'red'});
    g.say(on(s, 11.6), 320, 344, 'So it works for **every Gorenstein* poset**, just as Stanley had asked. That includes nets that no solid can have.', {w: 580, size: 20, tone: 'gold'});
  }],
  /* 14 */ [23, 'Never a minus', (g, s) => {
    g.say(on(s, .3), 320, 32, 'Every number that isn’t negative is a **law** for shapes.', {tone: 'bare', size: 20.5, w: 600});
    g.say(on(s, 2), 320, 94, 'In dimension 4, the number in front of $dd$ is', {tone: 'bare', size: 19, w: 580}); g.say(on(s, 3.4), 320, 146, '$f_{\\{1,3\\}}-2f_{\\{1\\}}-2f_{\\{3\\}}+4\\ \\ge 0$', {w: 500, size: 23, tone: 'gold'});
    [['16 corners', 2], ['24 squares', 0], ['24 × 4 = 96 pairs', 1]].forEach(([t, c], i) => g.fade(on(s, 8 + i * 1.2), () => { const w = [140, 140, 200][i], x = [60, 214, 368][i]; g.box(x, 200, w, 42, ...HUES[c], 9, 2.6); g.text(x + w / 2, 221, t, 19); })); g.say(on(s, 7), 320, 268, 'the cube of dimension 4', {tone: 'bare', size: 17.5}); g.say(on(s, 12.4), 320, 310, '$96-2\\cdot16-2\\cdot24+4=20$', {w: 460, size: 21, tone: 'green'});
    g.say(on(s, 16.4), 320, 382, 'Stanley had shown before: for all these nets together, no other law of this kind is needed.', {w: 600, size: 18.5, tone: 'blue'});
  }],
  /* 15 */ [24, 'What is sure, what is open', (g, s) => {
    g.say(on(s, .2), 320, 32, 'Where it stands', {tone: 'big', size: 23, w: 500});
    g.fade(on(s, 1), () => g.tick(56, 98, 13)); g.say(on(s, 1), 346, 98, 'Never a minus, for every Gorenstein* poset. Checked by referees and printed in a journal in 2006.', {w: 520, tone: 'green'});
    g.fade(on(s, 6.4), () => g.tick(56, 186, 13)); g.say(on(s, 6.4), 346, 186, 'Richard Ehrenborg and Karu added more: if the net is a lattice, the simplest solid (the simplex) has the smallest numbers.', {w: 520, tone: 'green', size: 18});
    g.fade(on(s, 13), () => g.text(56, 282, '?', 34, C.rust)); g.say(on(s, 13), 346, 282, 'Which formulas in $c$ and $d$ really come from a solid? Nobody knows them all.', {w: 520, tone: 'gold'});
    g.say(on(s, 18), 320, 374, 'Turn a number into a space, and the minus has nowhere to hide.', {w: 580, size: 19.5, tone: 'blue'});
  }]
]};
});
