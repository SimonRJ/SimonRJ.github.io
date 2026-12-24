longFilms.add('other-13-solution', K => {
const {span, sum, C, go, mix, on, card, chip, HUES} = K;
/* ---- words and columns ---- */
const kind = col => { const n = new Set(col).size; return n === 1 ? 'same' : n === col.length ? 'different' : 'spoiled'; }, columns = rows => span(rows[0].length).map(j => rows.map(r => r[j])), good = rows => columns(rows).every(c => kind(c) !== 'spoiled');
const COLOURINGS = span(27).map(i => [Math.floor(i / 9), Math.floor(i / 3) % 3, i % 3]), RAINBOW = COLOURINGS.filter(c => new Set(c).size === 3).length;
const SETS = [[4, 1, 7], [5, 1, 8], [6, 1, 9], [6, 1, 8]], WORDS = ['11', '12', '21', '22'], TRIPLES = span(64).map(i => [i >> 4, i >> 2 & 3, i & 3]), LEFT = TRIPLES.map(t => good(t.map(i => [...WORDS[i]])));
/* ---- half the length of a rubber band around some points ---- */
const hull = P => { const p = [...P].sort((a, b) => a[0] - b[0] || a[1] - b[1]), turn = (o, a, b) => (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0]), half = q => { const h = []; q.forEach(v => { while (h.length > 1 && turn(h.at(-2), h.at(-1), v) <= 0) h.pop(); h.push(v); }); h.pop(); return h; }; return p.length < 2 ? p : [...half(p), ...half([...p].reverse())]; }, band = P => { const h = hull(P); return h.length < 2 ? 0 : sum(h.map((a, i) => { const b = h[(i + 1) % h.length]; return Math.hypot(a[0] - b[0], a[1] - b[1]); })) / 2; };
// The placement of the paper for r groups: two anchors A and B on upright segments, and r − 2 single sites.
const place = (r, t = 1 / 2 / (r - 1), eta = t * t / 4) => { const Y = span(r - 2).map(i => 1 - (i + 1) / (r - 1)); return {t, eta, A: [[0, 0], [0, 1], ...Y.map(y => [0, y])], B: [[1 + eta, 0], [1 + eta, 1], ...Y.map(y => [1 + eta, y])], Z: Y.map(y => [t, y])}; };
const xor = (x, y) => x ^ y, NAMES = span(8).map(i => i.toString(2).padStart(3, '0')), hits = (x, y) => span(7).map(p => p + 1).filter(p => xor(x, p) === y);
/* ---- drawing ---- */
const G = [C.gold, C.brown], B = [C.sky, C.blue], P = [C.lilac, C.plum], T = [C.mint, C.teal], TRIO = [[C.sand, C.rust], B, P], BAD = [C.blush, C.red];
const rubber = (g, pts, k, colour) => { const h = hull(pts); if (h.length === 1) return; if (h.length === 2) g.grow(h, k, colour, 5); else { g.fade(k * .22, () => g.area(h, colour)); g.grow([...h, h[0]], k, colour, 4); } };
const table = (g, rows, x, y, w, h, k = () => 1, marks = 0, size = 24) => { const cols = columns(rows); cols.forEach((c, j) => { const d = kind(c), l = d === 'same' ? G : d === 'different' ? T : BAD; if (marks) g.fade(marks, () => g.box(x + j * w - w * .42, y - h * .5, w * .84, rows.length * h, ...l, 9, 2.4)); }); rows.forEach((r, i) => r.forEach((v, j) => g.fade(k(i, j), () => g.text(x + j * w, y + i * h, v, size)))); };
return {name: 'The sunflower conjecture: the solution', poster: 104, logic: {kind, good, RAINBOW, SETS, WORDS, TRIPLES, LEFT, band, place, NAMES, hits}, scenes: [
  /* 1 */ [18, 'The answer', (g, s) => {
    g.say(on(s, .2), 320, 36, 'Yes, a fixed base is enough', {tone: 'big', size: 24, w: 560});
    g.say(on(s, 1.4), 320, 104, 'more than $\\ B_r^{\\,k}\\ $ sets of size $k$\n$\\Rightarrow\\ $ a sunflower with $r$ petals', {w: 580, size: 21, tone: 'green'});
    const X = k => 60 + k * 52, Y = v => 330 - v; g.fade(on(s, 3), () => { g.line([[60, 170], [60, 330], [600, 330]], C.line, 3); g.text(330, 350, 'the size k', 17, C.soft, 'center', 500); }); g.grow(span(41).map(i => i / 4).filter(k => k * k * 2.9 < 160).map(k => [X(k), Y(k * k * 2.9)]), go(s, 3.4, 5), C.red, 4); g.grow([[X(0), Y(0)], [X(10), Y(104)]], go(s, 5, 6.6), C.deep, 6); g.fade(go(s, 4.6, 5), () => g.text(X(5.6), Y(134), '1960', 19, C.red)); g.fade(go(s, 6.4, 7), () => g.text(X(8.6), Y(48), 'Bᵣ to the power k', 19, C.deep)); g.fade(on(s, 6.4), () => g.text(500, 178, 'a sketch', 16.5, C.soft, 'center', 500));
    g.say(on(s, 8), 320, 392, 'OpenAI posted the proof in November 2026. It is a preprint.', {w: 580, size: 19});
  }],
  /* 2 */ [25.5, 'Step 1: turn sets into words', (g, s) => {
    COLOURINGS.forEach((c, i) => { const keep = new Set(c).size === 3, x = 44 + i % 9 * 42, y = 98 + Math.floor(i / 9) * 62; g.fade(go(s, 3 + i * .08, 3.4 + i * .08) * (keep ? 1 : 1 - .75 * go(s, 8, 9)), () => { g.box(x - 18, y - 27, 36, 54, keep && s > 8 ? C.sand : C.paper, keep && s > 8 ? C.brown : C.line, 6, keep && s > 8 ? 2.8 : 1.4); c.forEach((v, j) => g.disc(x, y + (j - 1) * 16, 6.5, TRIO[v][1])); }); });
    g.say(on(s, .3), 320, 36, 'Give every element one of $k$ colours, at random.', {w: 600, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'For a set of size 3 there are $3^3=27$ ways.'], [8, 'In ' + RAINBOW + ' of them the set gets **all** 3 colours.', {tone: 'gold'}], [12.4, 'In general the share is $\\dfrac{k!}{k^k}$. It is bigger than $\\dfrac1{e^k}$, with $e\\approx2.718$.', {tone: 'blue'}]], {x: 526, top: 70, w: 212, gap: 13});
    g.say(on(s, 17), 208, 330, 'So some colouring keeps that share of the family. We lose only a factor $e$ for each step of $k$. That is allowed!', {w: 370, tone: 'green'});
  }],
  /* 3 */ [21, 'Step 1: turn sets into words', (g, s) => {
    SETS.slice(0, 3).forEach((A, i) => { const y = 122 + i * 62; g.fade(go(s, 1 + i * .4, 1.5 + i * .4), () => A.forEach((v, j) => { const m = go(s, 4, 6), a = [68 + [1, 0, 2][(j + i) % 3] * 50, y], b = [70 + j * 86, y]; chip(g, mix(a[0], b[0], m), mix(a[1], b[1], m), 21, v, ...TRIO[j], C.ink); })); }); if (s > 6) [0, 1, 2].forEach(j => g.fade(go(s, 6, 6.6), () => g.text(70 + j * 86, 80, 'colour ' + (j + 1), 16.5, TRIO[j][1])));
    g.say(on(s, .3), 320, 36, 'Now every set has one element of each colour.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'Write the elements in the order of the colours.'], [6, 'Each set becomes a **word** with $k$ letters.', {tone: 'gold'}], [10, 'The sets share element $1$. In the words the whole second column is $1$.', {tone: 'blue'}], [15, 'So we can look at words, column by column.', {tone: 'green'}]], {x: 478, top: 76, w: 288, gap: 14});
  }],
  /* 4 */ [23, 'Step 1: turn sets into words', (g, s) => {
    const a = SETS.slice(0, 3), b = [SETS[0], SETS[1], SETS[3]]; table(g, a, 48, 118, 58, 46, () => go(s, .6, 1), go(s, 2, 2.6)); g.fade(go(s, 5.6, 6.2), () => { g.tick(48, 262, 10); g.text(132, 262, 'sunflower', 19, C.deep); }); table(g, b, 252, 118, 58, 46, () => go(s, 7.4, 8), go(s, 9, 9.6)); g.fade(go(s, 11, 11.6), () => { g.cross(276, 262, 9); g.text(320, 262, 'none', 19, C.red); });
    g.say(on(s, .3), 320, 36, 'When do 3 different words form a sunflower?', {w: 600, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'Gold column: all letters the **same**. That is the core.', {tone: 'gold'}], [5, 'Green column: all **different**. These are the petals.', {tone: 'green'}], [9, 'Red column: two agree and one doesn’t. This **spoils** the sunflower.', {tone: 'red'}]], {x: 526, top: 74, w: 212, gap: 14});
    g.say(on(s, 14), 206, 322, 'No sunflower means: any $r$ different words have a **spoiled column**.', {w: 376, tone: 'blue', size: 19}); g.say(on(s, 18.4), 206, 392, 'We want at most $M_r^{\\,k}$ such words, for any number of letters.', {w: 370, size: 19, tone: 'bare'});
  }],
  /* 5 */ [26, 'Step 2: a counting game', (g, s) => {
    const z = 22, wipe = go(s, 9, 12); span(4).forEach(a => span(4).forEach(b => span(4).forEach(c => { const i = a * 16 + b * 4 + c, x = 42 + a * 96 + c * z, y = 96 + b * z * 1.05, keep = LEFT[i], k = go(s, 2.4 + (a + b + c) * .15, 2.8 + (a + b + c) * .15) * (keep ? 1 : 1 - .86 * go(wipe * 9, b + c, b + c + 2)); g.fade(k, () => g.box(x, y, z - 3, z - 3, ...(keep && s > 11.6 ? G : T), 4, 1.6)); }))); span(4).forEach(a => g.fade(go(s, 2.4, 3), () => g.text(42 + a * 96 + 42, 202, 'player 1: ' + WORDS[a], 16.5, C.soft, 'center', 500)));
    g.say(on(s, .3), 320, 36, '3 players. Each one secretly picks a word: $11, 12, 21$ or $22$.', {w: 620, size: 19.5, tone: 'bare'});
    g.say(on(s, 3), 536, 110, 'That makes $4^3=64$ combinations.', {w: 190}); g.say(on(s, 7.4), 536, 210, 'Now **erase** every combination with a spoiled column.', {w: 190, tone: 'red'});
    g.say(on(s, 12.6), 214, 266, 'Only ' + LEFT.filter(Boolean).length + ' are left. There all players hold the **same** word!', {w: 370, tone: 'gold'}); g.say(on(s, 17), 320, 352, 'In every family of $N$ words without a sunflower, $N^r$ free choices shrink to $N$ shared choices. That is a lot of agreement.', {w: 590, tone: 'green'});
  }],
  /* 6 */ [25.5, 'Step 2: a counting game', (g, s) => {
    g.say(on(s, .3), 320, 36, 'Agreement between players has a price.', {w: 600, size: 20.5, tone: 'bare'});
    const at = [[90, 128], [170, 128], [250, 128]], u = go(s, 3, 4.4); at.forEach((p, i) => { chip(g, ...p, 25, 'P' + (i + 1), ...T, C.ink); }); g.fade(u, () => { g.line([[90, 168], [90, 196], [250, 196], [250, 168]], C.rust, 5); g.line([[170, 168], [170, 196]], C.rust, 5); }); g.fade(go(s, 4, 4.6), () => g.text(170, 222, 'one shared word', 19, C.brown));
    g.say(on(s, 2), 480, 106, 'Say that every bit of shared information costs $\\rho$ (rho).', {w: 280, tone: 'gold'}); g.say(on(s, 6.4), 480, 196, 'The erasing tests must pay for it. In each column they cost at most $f$.', {w: 280, tone: 'blue'});
    g.say(on(s, 11), 320, 290, '$\\rho\\cdot\\log_2N\\ \\le\\ k\\cdot f\\qquad\\Rightarrow\\qquad N\\ \\le\\ \\left(2^{f/\\rho}\\right)^k$', {w: 580, size: 23, tone: 'green'});
    g.say(on(s, 16), 320, 382, 'This has the right form: a fixed base to the power $k$. But we need tests whose cost $f$ does **not** grow with the number of letters.', {w: 600, size: 18.5});
  }],
  /* 7 */ [23, 'Step 3: a price list', (g, s) => {
    const N = 6, z = 30, x = 58, y = 86; span(N).forEach(i => span(N).forEach(j => g.fade(go(s, 1 + (i + j) * .1, 1.4 + (i + j) * .1), () => card(g, x + (j + .5) * z, y + (i + .5) * z, z - 3, i === j ? 1 : 0, ...(i === j ? G : [C.paper, C.line]), i === j ? C.ink : C.soft, 16)))); g.text(x + N * z / 2, y + N * z + 20, 'the choice of player 1', 16.5, C.soft, 'center', 500);
    g.say(on(s, .3), 320, 36, 'What exactly gets a price? Tables of numbers, called **tensors**.', {w: 620, size: 19.5, tone: 'bare'});
    g.stack(s, [[2, 'One direction for each player. Here are two players with 6 letters.'], [6, 'The gold diagonal says: both hold the same letter.', {tone: 'gold'}], [10, 'Each player may change only their own direction.', {tone: 'blue'}]], {x: 470, top: 74, w: 310, gap: 14});
    g.say(on(s, 14), 320, 374, 'A fair price must never go up by such moves, and for two tables side by side the prices must add. Such price lists really exist.', {w: 590, tone: 'green'});
  }],
  /* 8 */ [23, 'Step 3: a price list', (g, s) => {
    const pts = [[90, 118], [170, 118], [90, 230], [250, 230]], sets = [[[72, 126]], [[150, 90], [150, 170]], [[250, 90], [250, 170], [340, 130]]], cap = ['0', 'length', 'half of the way around']; sets.forEach((S, i) => { const t = 6 + i * 2.6; rubber(g, S, go(s, t + .4, t + 1.6), C.rust); S.forEach(p => g.fade(go(s, t, t + .5), () => g.disc(...p, 10, ...B, 2.6))); g.fade(go(s, t + 1.4, t + 1.9), () => g.text([72, 150, 290][i], 206, cap[i], 17, C.brown)); });
    g.say(on(s, .3), 320, 36, 'The surprise: geometry gives such a price list.', {w: 600, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'Draw every player as one or more points in the plane.'], [6, 'Put a rubber band around a group. The price follows **half its length**.', {tone: 'gold'}], [14.4, 'One point costs nothing. A point inside the band costs nothing extra.', {tone: 'blue'}]], {x: 512, top: 72, w: 240, gap: 14});
    g.say(on(s, 18.4), 190, 326, 'So we can design the prices by moving points around.', {w: 320, tone: 'green'});
  }],
  /* 9 */ [24, 'Step 4: the drawing', (g, s) => {
    const D = place(5, .13, .16), o = [70, 316], u = 216, Q = p => [o[0] + p[0] * u, o[1] - p[1] * u], A = D.A.map(Q), E = D.B.map(Q), Z = D.Z.map(Q); if (s > 9) rubber(g, [...A, ...E], go(s, 9, 11), C.teal); rubber(g, A, go(s, 3, 3.8), C.rust); rubber(g, E, go(s, 3.4, 4.2), C.blue); A.forEach(p => g.fade(go(s, 2, 2.5), () => g.disc(...p, 8, C.sand, C.rust, 2.6))); E.forEach(p => g.fade(go(s, 2.4, 2.9), () => g.disc(...p, 8, ...B, 2.6))); Z.forEach((p, i) => g.fade(go(s, 5.4 + i * .3, 5.8 + i * .3), () => { g.disc(...p, 9, ...P, 2.6); g.text(p[0] + 25, p[1], 'Z' + '₁₂₃'[i], 18, C.plum); })); g.fade(go(s, 2, 2.6), () => g.text(o[0], 82, 'A', 22, C.brown)); g.fade(go(s, 2.4, 3), () => g.text(E[0][0], 82, 'B', 22, C.blue)); g.span(on(s, 11.4), [o[0], 342], [E[0][0], 342]); g.fade(go(s, 11.6, 12.2), () => g.text((o[0] + E[0][0]) / 2, 364, '1 + a little (drawn bigger here)', 16.5, C.brown));
    g.say(on(s, .3), 320, 36, 'The drawing for 5 petals, so for 5 players', {w: 600, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'Two players, $A$ and $B$, are sticks of length 1.', {tone: 'gold'}], [5.4, 'The others are single points between them.', {size: 18}], [9, '**Apart** they cost $1+1=2$, because points are free.', {tone: 'blue'}], [13, '**Together** the band costs a little more than 2.', {tone: 'green'}], [17, 'This small extra is the price $\\rho>0$ of full agreement.', {tone: 'gold'}]], {x: 502, top: 68, w: 258, gap: 11});
  }],
  /* 10 */ [23, 'Step 4: the drawing', (g, s) => {
    const D = place(5, .13, .16), o = [70, 300], u = 206, Q = p => [o[0] + p[0] * u, o[1] - p[1] * u], A = D.A.map(Q), E = D.B.map(Q), Z = D.Z.map(Q), step = s < 6.6 ? 0 : s < 11 ? 1 : 2; g.line([A[0], A[1]], C.rust, 5); g.line([E[0], E[1]], C.blue, 5); if (step === 0 && s > 2) A.slice(2).forEach((p, i) => { g.grow([p, E[i + 2]], go(s, 3, 4.4), C.gold, 6); }); if (step === 1) { rubber(g, [Z[0], Z[2], A[2], A[4]], go(s, 7, 8.6), C.plum); } if (step === 2) rubber(g, [...A, ...E], go(s, 11, 12.6), C.teal); [...A.map(p => [p, C.sand, C.rust]), ...E.map(p => [p, ...B]), ...Z.map(p => [p, ...P])].forEach(([p, f, e]) => g.disc(...p, 8.5, f, e, 2.6)); g.text(o[0], 74, 'A', 21, C.brown); g.text(E[0][0], 74, 'B', 21, C.blue);
    g.say(on(s, .3), 320, 34, 'Now the tests: if two players agree, **all** must agree.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'If $A$ and $B$ agree, they can tell the points between them. Inside the band this is cheap.', {tone: 'gold'}], [6.6, 'If two points agree, they check it with $A$.', {tone: 'blue'}], [11, 'Then $B$ follows, and then everybody.', {tone: 'green'}], [14, 'So a spoiled column never passes: two agree there, but not all.', {tone: 'red'}]], {x: 502, top: 66, w: 258, gap: 12});
    g.say(on(s, 18.4), 196, 360, 'Each test compares letters of at most 5 points.', {w: 330});
  }],
  /* 11 */ [25, 'Step 5: any number of letters', (g, s) => {
    const X = i => 58 + (i % 4) * 88, Y = i => 112 + Math.floor(i / 4) * 116, p = s < 8 ? 0 : 1 + Math.floor(Math.min(6, (s - 8) * .75)), a = 1, b = 6; if (p) span(8).filter(x => x < xor(x, p)).forEach(x => { const y = xor(x, p), hit = x === Math.min(a, b) && y === Math.max(a, b), A = [X(x), Y(x)], E = [X(y), Y(y)], m = Math.abs(x - y) > 1 && Math.floor(x / 4) === Math.floor(y / 4) ? 34 : 0; g.line(m ? [A, [(A[0] + E[0]) / 2, A[1] + (x < 4 ? -m : m)], E] : [A, E], hit ? C.red : C.line, hit ? 6 : 4); }); NAMES.forEach((n, i) => g.fade(go(s, .8 + i * .1, 1.2 + i * .1), () => chip(g, X(i), Y(i), 23, n, ...(i === a || i === b ? G : T), C.ink))); if (p) g.text(190, 286, 'pairing ' + p + ' of 7' + (hits(a, b).includes(p) ? ': they meet!' : ''), 19, hits(a, b).includes(p) ? C.red : C.soft);
    g.say(on(s, .3), 320, 34, 'Last problem: long names of letters make the tests expensive.', {w: 620, size: 19.5, tone: 'bare'});
    g.stack(s, [[2, 'Write each letter as bits. 8 letters need 3 bits.'], [5.4, 'Put the letters in pairs, and compare only the pairs. That saves **one bit**.', {tone: 'blue'}], [11, 'Two different letters fall into the same pair in exactly **one** of the 7 pairings.', {tone: 'red'}], [16, 'So we know the single mistake, and can **subtract** it again.', {tone: 'green'}]], {x: 512, top: 64, w: 242, gap: 10, bottom: 400});
    g.say(on(s, 20), 196, 356, 'Repeat with fewer bits. The mistakes cost less each time.', {w: 340, tone: 'gold'});
  }],
  /* 12 */ [20, 'Step 5: any number of letters', (g, s) => {
    let x = 40; span(9).forEach(i => { const w = 190 * .66 ** i; g.fade(go(s, 1.6 + i * .5, 2 + i * .5), () => g.box(x, 98, w - 3, 56, ...HUES[[1, 2, 3, 0][i % 4]], 4, 2)); x += w; }); g.fade(on(s, 6), () => g.line([[40 + 190 / .34, 84], [40 + 190 / .34, 168]], C.red, 5)); g.fade(on(s, 6.4), () => g.text(40 + 190 / .34 - 6, 186, 'never beyond this line', 17, C.red, 'right'));
    g.say(on(s, .3), 320, 36, 'The extra costs shrink by a fixed factor each time.', {w: 610, size: 20.5, tone: 'bare'});
    g.say(on(s, 5.6), 320, 232, 'So the whole sum stays bounded, however many bits there are.', {w: 590, tone: 'gold', size: 19}); g.say(on(s, 9.6), 320, 304, 'This works because every group in a test has a little room in the drawing.', {w: 590, tone: 'blue', size: 18}); g.say(on(s, 13.6), 320, 378, 'The cost $f$ of a column depends only on the number of petals $r$. **That was the missing piece.**', {w: 580, tone: 'green'});
  }],
  /* 13 */ [21, 'Step 5: any number of letters', (g, s) => {
    g.say(on(s, .3), 320, 36, 'Now put everything together.', {w: 600, size: 20.5, tone: 'bare'});
    g.say(on(s, 1.6), 320, 96, 'words: $\\ N\\le\\left(2^{f/\\rho}\\right)^k\\qquad$ sets: one more factor $e^k$', {w: 580, size: 20, tone: 'blue'});
    g.say(on(s, 6), 320, 176, '$B_r=e\\cdot2^{f/\\rho}\\ $ is a fixed number for each $r$.', {w: 560, size: 22, tone: 'green'});
    g.say(on(s, 10), 166, 276, 'This first proof makes $\\log B_r$ about as big as $r^5$.', {w: 280}); g.say(on(s, 13.4), 476, 276, 'A second, longer part brings it down to about $(\\log r)^4$, with small extra factors.', {w: 286, tone: 'gold'});
    g.say(on(s, 17.4), 320, 372, 'For the conjecture itself, the first proof is already enough.', {w: 580, size: 19, tone: 'bare'});
  }],
  /* 14 */ [25, 'What is certain', (g, s) => {
    g.say(on(s, .2), 320, 34, 'What is certain, and what isn’t', {tone: 'big', size: 23, w: 560});
    [[1.2, 'A fixed base $B_r$ is enough for every number of petals.', 'green', ''], [4.6, 'The computer program Lean 4 has checked this for sets of equal size, in OpenAI’s own files.', 'green', ''], [10, 'The paper is a preprint, not refereed yet. This site has not run the Lean files itself.', '', '!'], [15.6, 'Still open: how big is the smallest base? It is at least $r-1$. Could a multiple of $r$ be enough?', 'gold', '?']].forEach(([a, t, tone, m], i) => { const y = 94 + i * 80; g.fade(on(s, a), () => { g.disc(48, y, 21, m ? C.sand : C.mint, m ? C.rust : C.teal, 3); if (m) g.text(48, y, m, 25, C.brown, 'center', 700); else g.tick(48, y, 10); }); g.say(on(s, a), 352, y, t, {w: 540, size: 18.5, tone}); });
    g.say(on(s, 21), 320, 404, 'Rubber bands in the plane count sunflowers.', {w: 560, size: 19.5, tone: 'green'});
  }]
]};
});
