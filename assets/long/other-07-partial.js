longFilms.add('other-07-partial', K => {
const {span, sum, mod, dice, C, go, mix, on, card, chip} = K;
/* ---- squares and colours ---- */
const clock = n => span(n).map(i => span(n).map(j => (i + j) % n)), MIXED = [[0, 1, 2, 3, 4], [1, 0, 3, 4, 2], [2, 3, 4, 0, 1], [3, 4, 1, 2, 0], [4, 2, 0, 1, 3]], THREE = clock(3), DIAG = [[0, 0], [1, 1], [2, 2]];
// A walk of three links with given colours, starting at row dot x: [row, column, row, column, colour of the closing link]
const walk = (L, x, [a, b, c]) => { const y = L[x].indexOf(a), u = L.findIndex(r => r[y] === b), v = L[u].indexOf(c); return [x, y, u, v, L[x][v]]; };
const TRIO = [1, 3, 2], SAME = [walk(clock(5), 0, TRIO), walk(clock(5), 1, TRIO)], OTHER = [0, 1, 2], SPLIT = [walk(MIXED, 0, OTHER), walk(MIXED, 2, OTHER)];
// Random filling of a clock table with 21 hours: cells in random order, kept when they still fit.
const BIG = 21, FILL = (() => { const r = dice(2), cells = span(BIG * BIG); for (let i = cells.length - 1; i > 0; i--) { const j = Math.floor(r() * (i + 1)); [cells[i], cells[j]] = [cells[j], cells[i]]; } const R = new Set(), Q = new Set(), S = new Set(), out = []; for (const c of cells) { const i = Math.floor(c / BIG), j = c % BIG, v = (i + j) % BIG; if (R.has(i) || Q.has(j) || S.has(v)) continue; R.add(i); Q.add(j); S.add(v); out.push([i, j]); } return out; })();
const MILLION = 1e6, LOG = Math.log(MILLION), HISTORY = [['1978', Math.sqrt(MILLION)], ['1982', LOG ** 2], ['2020', LOG / Math.log(LOG)], ['2023', 1]], SIX5 = [[0, 0], [1, 1], [2, 3], [3, 4], [4, 5]];
const thin = n => String(n).replace(/\B(?=(\d{3})+$)/g, ' ');
/* ---- drawing ---- */
const HUE = [[C.sand, C.rust], [C.sky, C.blue], [C.mint, C.teal], [C.lilac, C.plum], [C.blush, C.red], ['#e9efc9', '#7a8a2a']], INK = HUE.map(h => h[1]);
const square = (g, L, x, y, z, lit = [], show = () => 1, name = v => v + 1) => L.forEach((r, i) => r.forEach((v, j) => { card(g, x + (j + .5) * z, y + (i + .5) * z, z - 4, name(v), ...HUE[v], C.ink); const q = lit.findIndex(c => c[0] === i && c[1] === j), a = q < 0 ? 0 : show(q); if (a > 0) g.fade(a, () => g.disc(x + (j + .5) * z, y + (i + .5) * z, z * .4, null, C.ink, 3.5)); }));
// A loop of four links: dots at the corners of a square, sides coloured. bold: which sides are taken
const loop = (g, w, cols, cx, cy, u, k, taken = [], dim = 0) => { const P = [[cx - u, cy - u], [cx + u, cy - u], [cx - u, cy + u], [cx + u, cy + u]], E = [[0, 1], [1, 2], [2, 3], [3, 0]], all = [...cols, w[4]]; E.forEach(([a, b], i) => { const t = taken.includes(i); g.fade(t || !taken.length ? 1 : 1 - dim, () => g.grow([P[a], P[b]], k(i), INK[all[i]], t ? 11 : 5.5)); }); P.forEach((p, i) => chip(g, ...p, 15, '', i % 2 ? C.paper : C.mint, C.teal)); };
return {name: 'Choosing cells in a Latin square: what is known', poster: 106, logic: {MIXED, TRIO, SAME, OTHER, SPLIT, FILL, BIG, HISTORY, SIX5}, scenes: [
  /* 1 */ [20, 'What is known', (g, s) => {
    const n = 9, z = 34, x = 48, y = 82; span(n).forEach(i => span(n).forEach(j => g.box(x + j * z + 1, y + i * z + 1, z - 2, z - 2, C.paper, C.faint, 3, 1.2))); span(n).forEach(i => { const j = (i * 2 + 1) % n, last = i === 6; g.fade(go(s, 1.5 + i * .3, 1.9 + i * .3), () => last ? g.text(x + (j + .5) * z, y + (i + .5) * z, '?', 24, C.red) : g.disc(x + (j + .5) * z, y + (i + .5) * z, 12, C.teal, C.deep, 2)); });
    g.say(on(s, .3), 320, 36, 'In a large Latin square you can choose all cells but one.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[1.6, '**Richard Montgomery** proved this in a 2023 preprint: for every large $n$ there are $n-1$ cells without any repeat.', {tone: 'green'}], [8, 'For even $n$ you can’t always do better. For **odd** $n$ the last cell is still open.', {tone: 'red'}], [14, 'The proof is long. Here are its main ideas.', {tone: 'gold'}]], {x: 514, top: 82, w: 238, gap: 14});
  }],
  /* 2 */ [23, 'What is known', (g, s) => {
    HISTORY.forEach(([y, v], i) => g.fade(go(s, 1.6 + i * 2.4, 2.1 + i * 2.4), () => { const Y = 112 + i * 62, w = 60 * Math.log10(v) + 10; g.text(38, Y, y, 19, C.blue, 'left'); g.box(104, Y - 18, w, 36, i === 3 ? C.mint : C.gold, i === 3 ? C.teal : C.brown, 5, 2); g.text(104 + w + 12, Y, (i && i < 3 ? 'about ' : '') + thin(Math.round(v)), 21, C.ink, 'left'); }));
    g.say(on(s, .3), 320, 36, 'How many cells may be missing, for $n=1\\,000\\,000$?', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[1.6, '1978: at most $\\sqrt n$. Found by Brouwer, de Vries and Wieringa, and by Woolbright.'], [4.5, '1982: about $(\\log n)^2$.\n**Peter Shor**, corrected in 2008.', {tone: 'blue'}], [8, '2020: about $\\log n/\\log\\log n$. Keevash, Pokrovskiy, Sudakov and Yepremyan.', {tone: 'blue'}], [12.5, '2023: just **one**.', {tone: 'green', size: 20}]], {x: 502, top: 70, w: 258, gap: 11});
    g.say(on(s, 16.5), 190, 372, 'These sizes leave out constant factors.', {w: 320, size: 17.5});
  }],
  /* 3 */ [23, 'Step 1: see it as colours', (g, s) => {
    const z = 54; square(g, THREE, 34, 128, z, DIAG, q => go(s, 13 + q * .5, 13.4 + q * .5)); const X = [260, 372], Y = i => 146 + i * 66; g.fade(go(s, 1.8, 2.3), () => g.arrow([204, 208], [236, 208], C.rust, 4)); THREE.forEach((r, i) => r.forEach((v, j) => { const pick = i === j, k = go(s, 6 + (i * 3 + j) * .3, 6.6 + (i * 3 + j) * .3); g.fade(s > 13 && !pick ? .22 : 1, () => g.grow([[X[0], Y(i)], [X[1], Y(j)]], k, INK[v], s > 13 && pick ? 9 : 4.5)); })); span(3).forEach(i => { g.fade(go(s, 2 + i * .3, 2.4 + i * .3), () => chip(g, X[0], Y(i), 17, 'r' + (i + 1), C.mint, C.teal, C.ink)); g.fade(go(s, 3.4 + i * .3, 3.8 + i * .3), () => chip(g, X[1], Y(i), 17, 'c' + (i + 1), C.paper, C.teal, C.ink)); });
    g.say(on(s, .3), 320, 36, 'Turn the square into a network.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.8, 'Draw a dot for each row and a dot for each column.', {tone: 'blue'}], [6, 'Each cell becomes a **link**. Its symbol becomes the **colour** of the link.', {tone: 'green'}], [13, 'Chosen cells: links without common dots, all in different colours. This is a **rainbow matching**.', {tone: 'gold'}]], {x: 526, top: 78, w: 214, gap: 13});
  }],
  /* 4 */ [24, 'Step 1: see it as colours', (g, s) => {
    SAME.forEach((w, q) => { const a = 2 + q * 6.5; g.fade(go(s, a - .4, a), () => loop(g, w, TRIO, 114 + q * 184, 194, 56, i => i < 3 ? go(s, a + i * .8, a + .8 + i * .8) : go(s, a + 4, a + 4.8))); });
    g.say(on(s, .3), 320, 36, 'In a clock table something special happens.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Walk along three links with three given colours.', {tone: 'blue'}], [6, 'Look at the link that closes the loop.'], [8.5, 'Start somewhere else, with the same three colours. The closing link has the **same** colour again!', {tone: 'green'}], [16, 'If this rule always holds, the square is hidden **addition**, like a clock.', {tone: 'gold'}]], {x: 522, top: 72, w: 222, gap: 12});
    g.fade(go(s, 14, 14.6), () => { g.text(206, 296, 'closing link: same colour', 19, INK[SAME[0][4]]); });
  }],
  /* 5 */ [25, 'Step 1: see it as colours', (g, s) => {
    const pos = s < 11 ? 0 : Math.floor((s - 11) / 3.2) % 2 + 1; SPLIT.forEach((w, q) => { const a = 1.6 + q * 3; const taken = !pos ? [] : (pos === 1) === (q === 0) ? [1, 3] : [0, 2]; g.fade(go(s, a - .4, a), () => loop(g, w, OTHER, 114 + q * 184, 186, 56, i => go(s, a + i * .5, a + .5 + i * .5), taken, .75)); }); if (pos) g.text(206, 292, 'position ' + pos, 21, C.ink); g.fade(go(s, 11, 11.5), () => { const c = SPLIT[pos === 2 ? 1 : 0][4]; g.text(180, 326, 'uses the extra colour', 18, C.soft); chip(g, 294, 326, 13, '', HUE[c][0], INK[c]); });
    g.say(on(s, .3), 320, 36, 'If the rule fails, you win a tool.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Here the first three colours agree, but the closing links **differ**.', {tone: 'red'}], [7, 'In each loop take two opposite links. There are two ways to do it.', {tone: 'blue'}], [11, 'Both positions cover the same 8 dots. But they use a different extra colour.', {tone: 'green'}], [17.5, 'This is a **switch**. It exchanges one colour for another.', {tone: 'gold'}]], {x: 520, top: 72, w: 224, gap: 12});
  }],
  /* 6 */ [22, 'Step 2: fill at random', (g, s) => {
    const z = 13.6, x = 60, y = 78; g.box(x - 3, y - 3, BIG * z + 6, BIG * z + 6, C.paper, C.line, 5, 2); span(BIG - 1).forEach(i => { g.line([[x, y + (i + 1) * z], [x + BIG * z, y + (i + 1) * z]], C.faint, 1); g.line([[x + (i + 1) * z, y], [x + (i + 1) * z, y + BIG * z]], C.faint, 1); }); FILL.forEach(([i, j], q) => g.fade(go(s, 1.6 + q * .35, 1.9 + q * .35), () => g.disc(x + (j + .5) * z, y + (i + .5) * z, 5.6, C.teal, C.deep, 1.2))); g.fade(go(s, 9, 9.5), () => { const R = FILL.map(c => c[0]); span(BIG).filter(i => !R.includes(i)).forEach(i => g.box(x, y + i * z, BIG * z, z, 'rgba(192,80,31,.22)', C.red, 2, 1.2)); });
    g.say(on(s, .3), 320, 36, 'Now start choosing, at random.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Take random cells and keep those that fit. Here $n=' + BIG + '$.', {tone: 'blue'}], [9, 'You soon reach ' + FILL.length + ' cells. Then ' + (BIG - FILL.length) + ' rows stay empty.', {tone: 'red'}], [13, 'In small, careful portions this gets very close to full. The method is by **Vojtěch Rödl**, 1985.', {tone: 'green'}]], {x: 520, top: 84, w: 224, gap: 15});
  }],
  /* 7 */ [22, 'Step 2: fill at random', (g, s) => {
    const x = 46, y = 84, w = 320; g.box(x, y, w, w - 40, C.paper, C.line, 8, 2); g.fade(go(s, 1.6, 2.2), () => { g.box(x + 6, y + 6, 208, 268, C.mint, C.teal, 8, 2.5); g.text(x + 100, y + 44, 'random part', 20, C.deep); }); g.fade(go(s, 5, 5.6), () => { g.box(x + 222, y + 6, 92, 128, C.sand, C.rust, 8, 2.5); g.text(x + 268, y + 60, 'machine', 17, C.brown); g.text(x + 268, y + 82, '1', 19, C.brown); g.box(x + 222, y + 142, 92, 132, C.sky, C.blue, 8, 2.5); g.text(x + 268, y + 198, 'machine', 17, C.blue); g.text(x + 268, y + 220, '2', 19, C.blue); }); g.fade(go(s, 9.5, 10), () => [[92, 330], [120, 318], [150, 334], [184, 322]].forEach(([a, b]) => g.disc(a, b, 6, C.red))); [[92, 330], [120, 318], [150, 334], [184, 322]].forEach(([a, b], i) => g.hop([a + 6, b - 4], [x + 220, y + 80 + i * 8], 18, go(s, 11.5 + i * .3, 12.3 + i * .3), C.red, 2.6));
    g.say(on(s, .3), 320, 36, 'The trick: build a reserve **before** you start.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Use only three quarters of the square for the random filling.', {tone: 'green'}], [5, 'In the rest, first build two clever machines.', {tone: 'blue'}], [9.5, 'Some rows, columns and symbols stay unused. Nobody knows in advance **which**.', {tone: 'red'}], [15, 'The machines must swallow any small rest. This is called **absorption**.', {tone: 'gold'}]], {x: 516, top: 72, w: 232, gap: 12});
  }],
  /* 8 */ [25, 'Step 3: the two machines', (g, s) => {
    const base = INK[0], pick = s < 9 ? -1 : Math.floor((s - 9) / 2.6) % 4; g.box(44, 206, 330, 112, C.sky, C.blue, 14, 2.5); g.text(209, 262, 'machine 2: always the same', 18, C.blue); g.text(209, 286, 'dots and colours', 18, C.blue); span(4).forEach(i => { const x = 84 + i * 83, hot = i === pick, k = go(s, 1.6 + i * .4, 2.1 + i * .4); g.fade(k, () => { g.line([[x - 18, 110], [x + 18, 110]], base, hot ? 9 : 5); [x - 20, x + 20].forEach(q => g.disc(q, 110, 10, C.paper, C.teal, 2.5)); }); if (hot) { g.arrow([x, 134], [x, 198], C.rust, 5); g.halo(1, x, 110, 36, s); } });
    g.say(on(s, .3), 320, 36, 'Machine 2, the **absorber**, eats links of one colour.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[1.6, 'Fix one colour. Its links are called **base links**.', {tone: 'blue'}], [5.5, 'Later somebody chooses some of them. The absorber must cover their end dots.'], [9, 'It is made of many switches. Turn some, and it can swallow **this** choice, or **that** one.', {tone: 'green'}], [16.5, 'Each time it uses exactly the same colours of its own. So nothing is lost.', {tone: 'gold'}]], {x: 520, top: 72, w: 226, gap: 12});
  }],
  /* 9 */ [25, 'Step 3: the two machines', (g, s) => {
    const R = 86, cx = 200, cy = 196, P = span(8).map(i => { const a = (i + .5) * Math.PI / 4; return [cx + R * 1.12 * Math.sin(a), cy - R * Math.cos(a)]; }), t = s < 7 ? 0 : s < 11.5 ? 1 : 2; span(8).forEach(i => { const b = i % 2 === 0, k = go(s, 1.6 + i * .35, 2 + i * .35), hot = t === 0 || (t === 1) === b; g.fade(hot ? 1 : .2, () => g.grow([P[i], P[(i + 1) % 8]], k, b ? INK[0] : INK[1 + (i >> 1)], t && hot ? 10 : 5.5)); }); P.forEach((p, i) => g.fade(go(s, 1.2, 1.6), () => chip(g, ...p, 13, '', i % 2 ? C.paper : C.mint, C.teal))); if (t) g.text(cx, cy - 8, t === 1 ? '4 base' : '4 rainbow', 19, C.ink); if (t) g.text(cx, cy + 16, 'links', 19, C.ink);
    g.say(on(s, .3), 320, 36, 'Machine 1 is a translator. It turns any rest into base links.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[1.6, 'It is a store of small **boxes**. A box is a loop with 8 links.', {tone: 'blue'}], [7, 'Its 8 dots can be covered by 4 base links …'], [11.5, '… or by 4 links in 4 other colours. So a box can give away colours, or collect them.', {tone: 'green'}], [17, 'Step by step this uses up all missing colours but **one**.', {tone: 'gold'}]], {x: 520, top: 72, w: 226, gap: 12});
    g.say(on(s, 20), 200, 344, 'One row and one column are left over.', {w: 320, tone: 'red'});
  }],
  /* 10 */ [22, 'Step 3: the two machines', (g, s) => {
    const seg = [['random filling', 'n − 4b − m − w', C.mint, C.teal, 1.8], ['machine 1', '4b + w − 1', C.sand, C.rust, 5], ['machine 2', 'm', C.sky, C.blue, 8.2]]; seg.forEach(([t, f, a, b, at], i) => g.fade(go(s, at, at + .6), () => { const y = 78 + i * 58; g.box(40, y, 340, 48, a, b, 8, 2.5); g.text(56, y + 25, t, 18, C.ink, 'left'); g.text(364, y + 25, f, 20, C.ink, 'right'); })); g.fade(go(s, 11.5, 12.1), () => { g.line([[40, 260], [380, 260]], C.ink, 3); g.text(364, 290, 'n − 1', 28, C.deep, 'right', 700); g.text(56, 290, 'together', 18, C.ink, 'left'); g.tick(250, 290, 12); });
    g.say(on(s, .3), 320, 36, 'Count the cells at the end.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.8, '$w$ is the number of rows that the random part leaves over.', {tone: 'blue'}], [5, 'Machine 1 has $b$ boxes with 4 colours each. It takes in the rest and loses one.'], [8.2, 'Machine 2 always uses its $m$ colours.', {tone: 'blue'}], [11.5, 'All letters cancel. Exactly **one** cell is missing.', {tone: 'green', size: 19.5}]], {x: 520, top: 80, w: 226, gap: 13});
    g.say(on(s, 16), 210, 368, 'Each part must be much bigger than the rest it swallows. That is why $n$ must be large.', {w: 370, tone: 'gold', size: 18});
  }],
  /* 11 */ [23, 'What is still open', (g, s) => {
    const z = 48, x0 = 72, y0 = 100, L = clock(6); span(6).forEach(i => { g.text(x0 + (i + .5) * z, y0 - 13, i, 17, C.blue); g.text(x0 - 15, y0 + (i + .5) * z, i, 17, C.blue); }); square(g, L, x0, y0, z, SIX5, q => go(s, 1.6 + q * .5, 2 + q * .5), v => v); g.glow(on(s, 5), x0 + 2 * z + 2, y0 + 5 * z + 2, z - 4, z - 4, s, C.red);
    g.say(on(s, .3), 320, 32, 'Why is one cell lost? Look at the clock with 6 hours.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[1.6, 'Five cells fit. Left over are row 5, column 2 and the symbol 4.', {tone: 'blue'}], [6, 'But that cell holds $5+2=7$, so hour $1$. It should be $4$!', {tone: 'red'}], [11, 'The gap is always half a turn: 3 hours. The sum forces it.', {tone: 'gold'}], [16, 'So this pair **can’t** be repaired. For odd $n$ there is no such reason.', {tone: 'green'}]], {x: 520, top: 66, w: 226, gap: 13});
  }],
  /* 12 */ [22, 'What is still open', (g, s) => {
    const X = v => 50 + v * 540; g.line([[X(0), 176], [X(1), 176]], C.line, 5); g.fade(go(s, 1.6, 2.2), () => { g.box(X(0), 160, 70, 32, C.sky, C.blue, 6, 2.5); g.text(X(0) + 35, 140, 'small', 18, C.blue); }); g.fade(go(s, 6, 6.6), () => { g.box(X(.62), 160, 540 * .38, 32, C.mint, C.teal, 6, 2.5); g.text(X(.81), 140, 'large enough', 18, C.deep); g.arrow([X(.96), 176], [X(1.03), 176], C.deep, 4); }); g.fade(go(s, 11, 11.6), () => { g.box(X(0) + 78, 160, 540 * .62 - 88, 32, C.blush, C.red, 6, 2.5); g.text(X(.37), 177, '?', 24, C.red); });
    g.say(on(s, .3), 320, 36, 'Is the question about $n-1$ cells finished now?', {w: 610, size: 20.5, tone: 'bare'});
    g.say(on(s, 2), 120, 262, 'Small squares: a computer can try them.', {w: 200, tone: 'blue'}); g.say(on(s, 6.4), 508, 262, 'Here the theorem works. The paper is a preprint from 2023.', {w: 240, tone: 'green'}); g.say(on(s, 11.4), 306, 262, 'In between:\nunknown.', {w: 150, tone: 'red'});
    g.say(on(s, 15.5), 320, 360, 'The proof doesn’t say how large “large” is. So the gap can’t be closed by a computer yet.', {w: 580, tone: 'gold'});
  }],
  /* 13 */ [22, 'What is still open', (g, s) => {
    square(g, MIXED, 54, 86, 58, [[0, 2], [1, 0], [2, 3], [3, 1], [4, 4]], q => go(s, 1.6 + q * .4, 2 + q * .4));
    g.say(on(s, .3), 320, 36, 'And **Ryser**’s question about odd orders?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'It asks for the very last cell. This is still open.', {tone: 'red'}], [5.5, '**Matthew Kwan** showed that almost all Latin squares have a full transversal.', {tone: 'green'}], [11, 'But “almost all” isn’t “all”. The orderly squares are rare, and they are the hard ones.', {tone: 'gold'}], [17, 'A small error is no longer allowed.']], {x: 516, top: 76, w: 232, gap: 13});
  }],
  /* 14 */ [19, 'What is still open', (g, s) => {
    g.say(on(s, .2), 320, 36, 'Where it stands', {tone: 'big', size: 23, w: 500});
    K.list(g, s, [[['n − 1 cells,', 'for every large n'], true], [['n − 1 cells,', 'for every n'], false], [['n cells,', 'for every odd n'], false]], {x: 56, y: 112, gap: 98, from: 1.2, each: 3, size: 20});
    g.say(on(s, 1.6), 480, 112, 'Montgomery, preprint 2023', {w: 270, tone: 'green'}); g.say(on(s, 4.6), 480, 210, 'open for the sizes in between', {w: 270, tone: 'gold'}); g.say(on(s, 7.6), 480, 308, 'Ryser’s question from 1967, open', {w: 270, tone: 'red'});
    g.say(on(s, 11.5), 320, 388, 'After more than fifty years: in large squares, only the last cell is missing.', {w: 580, tone: 'blue'});
  }]
]};
});
