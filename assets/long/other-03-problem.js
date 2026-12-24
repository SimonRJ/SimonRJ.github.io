longFilms.add('other-03-problem', K => {
const {span, sum, C, go, mix, on, years, partitions, character, peels, strip, centred, minus, card, chip} = K;
/* ---- the table for 4 squares ---- */
const PART = partitions(4), COLS = [...PART].reverse(), T = PART.map(r => COLS.map(m => character(r, m))), WAYS = peels([2, 2], [2, 2]), CORNER = peels([3, 1], [4])[0][0], ones = m => m.filter(v => v === 1).length;
const count = n => { const p = [1, ...Array(n).fill(0)]; for (let k = 1; k <= n; k++) for (let i = k; i <= n; i++) p[i] += p[i - k]; return p; }, P = count(100);
// partitions into different odd parts: the sign row has (p - q)/2 minus signs
const odd = (n => { const q = [1, ...Array(n).fill(0)]; for (let k = 1; k <= n; k += 2) for (let i = n; i >= k; i--) q[i] += q[i - k]; return q; })(100), SIGN = span(41).map(i => [i + 4, (P[i + 4] - odd[i + 4]) / 2 / P[i + 4]]);
const ZERO = [2, 4, 7, 9, 16, 19, 34, 39, 55, 75, 113, 153, 199, 245, 318, 426, 499, 733, 866, 1110, 1347, 1794, 2099, 2667, 3559, 4087].map((z, i) => [i + 4, z]).concat([[30, 5219], [36, 17503], [40, 36084], [44, 71514]]), HOOK = [112, 39, 73, 380871566, 761002156], LIMIT = 1 - Math.exp(-16 * Math.PI / (25 * Math.sqrt(6)));
const less = r => r.filter(v => v < 0).length, none = r => r.filter(v => !v).length, thin = n => String(n).replace(/\B(?=(\d{3})+$)/g, ' '), pc = (v, d = 1) => (100 * v).toFixed(d) + '%';
/* ---- drawing ---- */
const label = (g, m, x, y, size = 16.5, colour = C.soft) => { const t = m.length > 2 ? [m.slice(0, Math.ceil(m.length / 2)).join('+'), '+' + m.slice(Math.ceil(m.length / 2)).join('+')] : [m.join('+')]; t.forEach((v, i) => g.text(x, y + (i - (t.length - 1)) * 17, v, size, colour, 'center', 600)); };
const tint = v => v < 0 ? [C.gold, C.brown] : v ? [C.mint, C.teal] : [C.paper, C.line];
const table = (g, k, look = tint, x = 96, y = 112, w = 57, h = 49) => { T.forEach((r, i) => { g.fade(k(i, -1), () => centred(g, PART[i], x - 42, y + i * h + h / 2, 11)); r.forEach((v, j) => g.fade(k(i, j), () => { const [f, e] = look(v, i, j); g.box(x + j * w + 2, y + i * h + 2, w - 4, h - 4, f, e, 6, 1.8); g.text(x + (j + .5) * w, y + (i + .5) * h, minus(v), 21, v ? C.ink : C.soft); })); }); COLS.forEach((m, j) => g.fade(k(-1, j), () => label(g, m, x + (j + .5) * w, y - 14))); };
const cells = (g, rows, x, y, z) => rows.forEach((v, i) => span(v).forEach(j => g.box(x + j * z + 1, y + i * z + 1, z - 2, z - 2, C.mint, C.teal, 5, 1.8)));
const YEARS = ['2022', '2025', '2026'], axes = (g, x0, x1, y0, y1) => { g.arrow([x0, y0 + 6], [x0, y1], C.line, 3); g.arrow([x0 - 6, y0], [x1, y0], C.line, 3); };
return {name: 'Minus signs and zeros in a character table: the problem', poster: 34, logic: {T, COLS, PART, SIGN, ZERO, HOOK, LIMIT, P, WAYS: WAYS.map(w => w.map(t => t.sign)), CORNER: CORNER.sign, ones}, scenes: [
  /* 1 */ [20, 'Shapes and a table', (g, s) => {
    PART.forEach((m, i) => g.fade(go(s, 1.2 + i * .9, 1.8 + i * .9), () => { const x = 74 + i * 123; centred(g, m, x, 146, 26); g.text(x, 222, m.join('+'), 20, C.ink); }));
    g.say(on(s, .3), 320, 36, 'Write 4 as a sum. Draw each part as a row of squares.', {w: 610, size: 20, tone: 'bare'});
    g.say(on(s, 6.4), 320, 284, 'Such a sum is called a **partition**. The Greek letter $\\lambda$ (lambda) stands for any one of these shapes.', {w: 540, tone: 'blue'});
    g.say(on(s, 12.4), 320, 366, 'The number 4 has 5 partitions. We write $p(4)=5$.', {w: 540, tone: 'gold', size: 19.5});
  }],
  /* 2 */ [23, 'Shapes and a table', (g, s) => {
    table(g, (i, j) => i < 0 ? go(s, 5 + j * .3, 5.4 + j * .3) : j < 0 ? go(s, 1.4 + i * .4, 1.8 + i * .4) : go(s, 8 + i * .5 + j * .1, 8.5 + i * .5 + j * .1)); g.glow(on(s, 15.6), 96 + 2 * 57 + 2, 112 + 2 * 49 + 2, 53, 45, s);
    g.say(on(s, .3), 320, 36, 'There is a famous table of numbers for these shapes.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[1.5, 'Each shape $\\lambda$ gets a **row**.', {tone: 'green'}], [5, 'Each partition also gets a **column**. There we call it $\\mu$ (mu).', {tone: 'blue'}], [9.5, 'For the number $n$ the table has $p(n)$ rows and $p(n)$ columns.'], [15.5, 'The number in row $\\lambda$ and column $\\mu$ is written $\\chi^{\\lambda}(\\mu)$. Here it is $2$.', {tone: 'gold'}]], {x: 512, top: 72, w: 236, gap: 13});
  }],
  /* 3 */ [26, 'How to fill the table', (g, s) => {
    WAYS.forEach((way, q) => { const x = 48 + q * 178, z = 68, a = 3 + q * 1; g.fade(go(s, .6, 1.1), () => cells(g, [2, 2], x, 82, z)); way.forEach((t, i) => { const k = go(s, a + i * 1.4, a + 1 + i * 1.4); if (k > 0) strip(g, t, x, 82, z, k, i + 1); }); g.fade(go(s, 13 + q * .6, 13.5 + q * .6), () => g.text(x + z, 246, way.map(t => t.sign < 0 ? '(−1)' : '(+1)').join(' · ') + ' = +1', 18, C.ink)); });
    g.fade(go(s, 16.4, 17), () => { g.text(196, 306, '1 + 1  =', 27, C.ink, 'right'); card(g, 238, 305, 52, 2, C.mint, C.teal, C.ink, 27); });
    g.say(on(s, .3), 320, 36, 'Take the shape $2+2$ and the column $2+2$.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[1.5, 'Peel off a strip of 2 squares, then another strip of 2. There are 2 ways.', {tone: 'blue'}], [7.5, 'A strip inside **one row** counts $+1$.', {tone: 'green'}], [10, 'A strip over **two rows** counts $-1$. Each further row flips the sign again.', {tone: 'gold'}], [15, 'Multiply along each way. Then add up all the ways.'], [20, 'That is the entry: $\\chi^{\\lambda}(\\mu)=2$.', {tone: 'green'}]], {x: 512, top: 70, w: 236, gap: 11});
  }],
  /* 4 */ [24, 'How to fill the table', (g, s) => {
    const z = 48; g.fade(go(s, .6, 1.1), () => cells(g, [3, 1], 50, 90, z)); const k = go(s, 4, 6); if (k > 0) strip(g, CORNER, 50, 90, z, k, 1); g.fade(go(s, 6.4, 7), () => { g.arrow([214, 138], [262, 138], C.rust, 4); card(g, 302, 138, 58, '−1', C.gold, C.brown, C.ink, 27); });
    g.fade(go(s, 9.6, 10.2), () => cells(g, [2, 2], 74, 254, z)); g.line(span(Math.floor(3 * go(s, 11, 13.4)) + 1).map(i => [[98, 326], [98, 278], [146, 278], [146, 326]][i]), s > 11 ? C.red : 'rgba(0,0,0,0)', 8); g.fade(go(s, 15.6, 16.2), () => { g.arrow([214, 302], [262, 302], C.rust, 4); card(g, 302, 302, 58, 0, C.sky, C.blue, C.ink, 27); });
    g.say(on(s, .3), 320, 36, 'Now the column $4$: it asks for one strip of 4 squares.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[4, 'Here one strip runs around the corner. It covers two rows, so the entry is $-1$.', {tone: 'gold'}], [10, 'The square shape is different. A strip may never fill a block of $2\\times2$ squares.', {tone: 'red'}], [15.5, 'No strip fits at all. Then the entry is $0$.', {tone: 'blue'}], [19.5, 'So an entry can be positive, negative or zero.', {tone: 'green'}]], {x: 512, top: 74, w: 236, gap: 13});
  }],
  /* 5 */ [23, 'Where it comes from', (g, s) => {
    const loop = (cx, cy, pts, a) => { pts.forEach((c, q) => c.forEach((p, i) => { const b = c[(i + 1) % c.length]; if (c.length > 1) { const d = Math.hypot(b[0] - p[0], b[1] - p[1]), u = [(b[0] - p[0]) / d, (b[1] - p[1]) / d]; g.hop([p[0] + u[0] * 26, p[1] + u[1] * 26 - (c.length === 2 ? (i ? -10 : 10) : 0)], [b[0] - u[0] * 26, b[1] - u[1] * 26 - (c.length === 2 ? (i ? -10 : 10) : 0)], c.length === 2 ? 11 : 12, go(s, a + i * .5 + q * .8, a + .7 + i * .5 + q * .8), C.rust, 3.4); } })); };
    const A = [[[62, 130], [152, 130]], [[242, 130], [332, 130]]], B = [[[62, 312], [107, 240], [152, 312]], [[262, 282]]]; [A, B].forEach((G, q) => g.fade(go(s, q ? 9.6 : .8, q ? 10.2 : 1.4), () => { let n = 0; G.forEach(c => c.forEach(p => chip(g, ...p, 22, ++n, C.mint, C.teal, C.ink))); })); loop(0, 0, A, 4.6); loop(0, 0, B, 10.6); if (s > 13) g.fade(go(s, 13, 13.5), () => g.text(262, 324, 'stays', 17, C.soft));
    g.say(on(s, .3), 320, 36, 'The table is about **shuffles** of $n$ cards.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.5, 'Shuffle 4 cards. An arrow shows where each card goes.'], [5, 'Here two pairs swap. The loops have lengths $2+2$.', {tone: 'blue'}], [10.5, 'Here three cards go round and one stays: $3+1$.', {tone: 'blue'}], [15.5, 'So every shuffle belongs to one **column** of the table.', {tone: 'green'}]], {x: 514, top: 78, w: 232, gap: 15});
  }],
  /* 6 */ [23, 'Where it comes from', (g, s) => {
    const x = j => 44 + j * 76; centred(g, [3, 1], 196, 104, 25); COLS.forEach((m, j) => { g.fade(go(s, 2 + j * .4, 2.5 + j * .4), () => { label(g, m, x(j), 178, 17); }); g.fade(go(s, 6 + j * .5, 6.5 + j * .5), () => g.text(x(j), 212, ones(m) + ' − 1', 20, C.brown)); g.fade(go(s, 6.3 + j * .5, 6.8 + j * .5), () => { const v = T[1][j], [f, e] = tint(v); card(g, x(j), 262, 56, minus(v), f, e, C.ink, 26); }); });
    g.say(on(s, .3), 320, 36, 'A row is called a **character** of the shuffles.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.5, 'Look at the row of the shape $3+1$.'], [5.5, 'Count the cards that stay in place, then take away 1.', {tone: 'gold'}], [11, 'The other rows are more hidden.', {tone: 'blue'}]], {x: 524, top: 84, w: 214, gap: 15});
    g.say(on(s, 16), 320, 372, '**Georg Frobenius** worked out all these characters in 1900. They are used in algebra, in counting and in physics.', {w: 580, tone: 'green'});
  }],
  /* 7 */ [23, 'Where it comes from', (g, s) => {
    const list = [4, 10, 20, 44], x = i => 64 + i * 84, Y = v => 344 - v * 280; g.fade(go(s, .6, 1.1), () => { centred(g, [1, 1, 1, 1], 34, 112, 16); COLS.forEach((m, j) => { const v = T[4][j], [f, e] = tint(v); label(g, m, 90 + j * 62, 84, 16.5); card(g, 90 + j * 62, 118, 42, minus(v), f, e, C.ink, 22); }); });
    g.fade(go(s, 11, 11.6), () => { g.line([[24, 344], [376, 344]], C.line, 3); g.line([[24, Y(.5)], [376, Y(.5)]], C.red, 2.5, [5, 8]); g.text(376, Y(.5) - 13, 'one half', 17, C.red, 'right'); }); list.forEach((n, i) => { const v = SIGN.find(q => q[0] === n)[1], k = go(s, 11.6 + i * .7, 12.3 + i * .7); if (k > .01) g.box(x(i) - 29, mix(344, Y(v), k), 58, 344 - mix(344, Y(v), k), C.gold, C.brown, 4, 2); g.fade(k, () => { g.text(x(i), 322, pc(v, n > 40 ? 2 : 1), 16.5, C.ink, 'center', 700); g.text(x(i), 364, 'n = ' + n, 17, C.soft); }); });
    g.say(on(s, .3), 320, 36, 'The tall, thin shape has the simplest row with minus signs.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[1.5, 'Its entries are only $+1$ and $-1$.'], [5, 'It says whether a shuffle needs an even or an odd number of **swaps**. So it is called the **sign row**.', {tone: 'blue'}], [11.5, 'For larger $n$ the share of minus signs creeps up to one half, but stays just below it.', {tone: 'gold'}]], {x: 512, top: 84, w: 236, gap: 15});
  }],
  /* 8 */ [24, 'Where it comes from', (g, s) => {
    const now = s < 7 ? 0 : s < 11 ? 1 : 2; years(g, on(s, .2), YEARS, now); const meter = (y, v, words, a, f, e) => g.fade(go(s, a, a + .5), () => { g.text(36, y - 16, words, 17.5, C.ink, 'left'); g.box(36, y, 330, 30, C.paper, C.line, 6, 2); g.box(36, y, 330 * v * go(s, a, a + 1.4), 30, f, e, 6, 2); });
    meter(110, .5, 'sign row: just under 50%', 2.4, C.sand, C.rust); meter(190, LIMIT, 'new rows: about 56%', 11.6, C.gold, C.brown); g.fade(go(s, 17.4, 18), () => { g.text(36, 254, 'the best row: ?', 17.5, C.ink, 'left'); g.box(36, 270, 330, 30, C.paper, C.red, 6, 2.5); g.text(201, 286, '?', 24, C.red); });
    g.say(on(s, .3), 320, 36, 'Which row has the most minus signs?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.5, '**Sam Hopkins** asked this in 2022: is it always the sign row, when $n$ is large?', {tone: 'blue'}], [7, 'In 2025 the question went on a list of open problems.'], [11.5, 'In December 2026 a preprint by **Simon Watts** said no: other rows reach about 56%.', {tone: 'gold'}], [17, 'Then Hopkins asked: **how far can it go?** And what about zeros?', {tone: 'green'}]], {x: 512, top: 68, w: 240, gap: 11, bottom: 372});
  }],
  /* 9 */ [24, 'The question', (g, s) => {
    const zero = go(s, 13, 13.6); table(g, () => 1, v => zero < .5 ? (v < 0 ? [C.gold, C.brown] : [C.paper, C.faint]) : v ? [C.paper, C.faint] : [C.sky, C.blue], 68); T.forEach((r, i) => { const y = 112 + (i + .5) * 49, a = less(r), b = none(r), hot = (zero < .5 ? a : b) === 2; g.fade(zero < .5 ? go(s, 2 + i * .4, 2.5 + i * .4) * (1 - zero * 2) : zero * 2 - 1, () => chip(g, 370, y, hot ? 18 : 15, zero < .5 ? a : b, hot ? (zero < .5 ? C.gold : C.sky) : C.paper, hot ? (zero < .5 ? C.brown : C.blue) : C.line, C.ink)); });
    g.say(on(s, .3), 320, 32, 'Now the exact question. First count in every row.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[1.5, '$N_-(\\lambda)$ is the number of **negative** entries in row $\\lambda$.', {tone: 'gold'}], [6.5, 'Take the best row, and divide by the number of columns:\n$M_-(n)=\\max_{\\lambda} N_-(\\lambda)/p(n)$', {tone: 'green', size: 16.5}], [13, 'The same with the **zeros**:\n$M_0(n)=\\max_{\\lambda} N_0(\\lambda)/p(n)$', {tone: 'blue', size: 16.5}], [18, 'For $n=4$ both are $2/5$.']], {x: 513, top: 72, w: 244, gap: 13});
  }],
  /* 10 */ [23, 'The question', (g, s) => {
    g.say(on(s, .3), 320, 40, 'The question of Sam Hopkins', {tone: 'big', size: 24, w: 560});
    g.say(on(s, 1.4), 320, 112, 'What happens to $\\ M_-(n)\\ $ and $\\ M_0(n)\\ $\nwhen $\\ n\\to\\infty\\,$?', {w: 580, size: 22, tone: 'green'});
    g.say(on(s, 6), 164, 224, '$n\\to\\infty$ means: let $n$ grow without end.', {w: 280, to: [272, 152], bend: 10, tone: 'blue'}); g.say(on(s, 9.4), 476, 224, 'Every column counts **once**, whether it holds many shuffles or few.', {w: 290});
    g.say(on(s, 13), 320, 314, 'Can the share come close to $1$? Then almost the whole row would be negative, or almost the whole row would be zero.', {w: 560, tone: 'gold'});
    g.say(on(s, 17.6), 320, 390, 'Exactly $1$ is impossible: in the column $1+1+\\cdots+1$ every entry is positive.', {w: 560, size: 18.5, tone: 'bare'});
  }],
  /* 11 */ [24, 'What the tables show', (g, s) => {
    const X = n => 62 + (n - 4) * 2.86, Y = v => 340 - (v - .38) * 1900, h = HOOK[3] / HOOK[4]; axes(g, 58, 392, 340, 80); g.text(224, 364, 'n', 18, C.soft); [.4, .45, .5].forEach(v => { g.line([[58, Y(v)], [384, Y(v)]], v === .5 ? C.red : C.faint, v === .5 ? 2.5 : 1.6, v === .5 ? [5, 8] : undefined); g.text(50, Y(v), pc(v, 0), 16.5, C.soft, 'right'); }); [4, 44, 112].forEach(n => g.text(X(n), 358, n, 16.5, C.soft));
    SIGN.forEach(([n, v], i) => g.fade(go(s, 2 + i * .08, 2.4 + i * .08), () => g.disc(X(n), Y(v), 4.2, C.gold, C.brown, 1.6))); g.fade(go(s, 13, 13.6), () => { g.disc(X(112), Y(h), 7, C.deep, '#fff', 2); g.halo(1, X(112), Y(h), 9, s, C.deep); g.text(X(112) + 2, Y(h) - 26, pc(h, 2), 19, C.deep, 'right', 700); });
    g.say(on(s, .3), 320, 32, 'The largest share of minus signs, table by table.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[2, 'All tables up to $n=44$ were computed for this site.'], [6.5, 'The sign row always comes first there, sometimes tied.', {tone: 'gold'}], [12, 'But at $n=112$ a row in the shape of a **hook** gets just over one half.', {tone: 'green'}], [18, 'It has $380\\,871\\,566$ minus signs in $761\\,002\\,156$ columns.']], {x: 520, top: 74, w: 222, gap: 13});
    g.fade(go(s, 14.6, 15.2), () => { g.box(214, 210, 78, 7, C.mint, C.teal, 1, 1.4); g.box(214, 217, 4, 100, C.mint, C.teal, 1, 1.4); g.text(256, 194, '39', 17, C.ink); g.text(238, 268, '73', 17, C.ink); });
  }],
  /* 12 */ [23, 'What the tables show', (g, s) => {
    const X = n => 62 + (n - 4) * 7.7, Y = v => 340 - (v - .3) * 340; axes(g, 58, 392, 340, 80); [.4, .6, .8, 1].forEach(v => { g.line([[58, Y(v)], [384, Y(v)]], v === 1 ? C.red : C.faint, v === 1 ? 2.5 : 1.6, v === 1 ? [5, 8] : undefined); g.text(50, Y(v), pc(v, 0), 16.5, C.soft, 'right'); }); const pts = ZERO.map(([n, z]) => [X(n), Y(z / P[n]), n]); g.grow(pts.filter(p => p[2] < 31).map(p => p.slice(0, 2)), go(s, 2, 6), C.blue, 2.5); pts.forEach((p, i) => g.fade(go(s, 2 + i * .14, 2.4 + i * .14), () => { const stair = [10, 15, 21, 28, 36].includes(p[2]) && s > 11; g.disc(p[0], p[1], stair ? 7.5 : 4, stair ? C.gold : C.sky, stair ? C.brown : C.blue, 2); g.text(p[0], 358, [4, 10, 15, 21, 28, 36, 44].includes(p[2]) ? p[2] : '', 16.5, C.soft); }));
    g.fade(go(s, 11.4, 12), () => centred(g, [4, 3, 2, 1], 330, 272, 22, C.gold, C.brown));
    g.say(on(s, .3), 320, 32, 'And the largest share of zeros?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'It climbs much faster, but it jumps up and down.', {tone: 'blue'}], [6.5, 'At $n=36$ one row has $97.4\\%$ zeros. At $n=44$ the best is $95.1\\%$.'], [11.5, 'High points are at $10, 15, 21, 28, \\dots$ There a perfect **staircase** exists.', {tone: 'gold'}], [17.5, 'Does the share really go to $100\\%$?', {tone: 'green'}]], {x: 520, top: 74, w: 222, gap: 13});
  }],
  /* 13 */ [23, 'Why it is hard', (g, s) => {
    [[10, 2], [44, 75], [100, 0]].forEach(([n], i) => g.fade(go(s, 1.6 + i * 1.3, 2.1 + i * 1.3), () => { const y = 104 + i * 74, z = 14 + i * 20, big = i === 2 ? '≈ 3.6 · 10¹⁶' : thin(P[n] ** 2); g.box(66 - z / 2 - 4, y - z / 2 - 4, z + 8, z + 8, C.mint, C.teal, 3, 2); span(3).forEach(q => { g.line([[66 - z / 2 - 4, y - z / 2 - 4 + (q + 1) * (z + 8) / 4], [66 + z / 2 + 4, y - z / 2 - 4 + (q + 1) * (z + 8) / 4]], C.teal, 1.2); g.line([[66 - z / 2 - 4 + (q + 1) * (z + 8) / 4, y - z / 2 - 4], [66 - z / 2 - 4 + (q + 1) * (z + 8) / 4, y + z / 2 + 4]], C.teal, 1.2); }); g.text(114, y - 11, 'n = ' + n, 19, C.soft, 'left'); g.text(114, y + 14, big + ' entries', 20, C.ink, 'left'); }));
    g.say(on(s, .3), 320, 36, 'Why not simply compute more tables?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'The tables become far too big, very quickly.', {tone: 'red'}], [7, 'An entry adds up $+1$ and $-1$ over all the ways to peel. Most of it cancels, so the sign is hard to foresee.', {tone: 'blue'}], [14, 'And small tables mislead: up to $44$ the sign row looks like the winner for ever.', {tone: 'gold'}]], {x: 508, top: 76, w: 244, gap: 14});
    g.say(on(s, 18.4), 196, 344, 'An answer needs an idea that works for **every** large $n$.', {w: 330, tone: 'green'});
  }],
  /* 14 */ [19, 'Why it is hard', (g, s) => {
    g.say(on(s, .2), 320, 34, 'The problem in one picture', {tone: 'big', size: 23, w: 500});
    table(g, () => go(s, .5, 1.1), v => v < 0 ? [C.gold, C.brown] : v ? [C.paper, C.line] : [C.sky, C.blue], 84);
    g.stack(s, [[1.8, 'A shape has a row of numbers, one for each type of shuffle.'], [5, 'How large can the share of **minus signs** get?', {tone: 'gold', size: 19.5}], [8, 'How large can the share of **zeros** get?', {tone: 'blue', size: 19.5}], [11.5, 'One half is answered and the other is open. **The next film shows both.**', {tone: 'green'}]], {x: 508, top: 74, w: 244, gap: 15});
  }]
]};
});
