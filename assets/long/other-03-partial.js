longFilms.add('other-03-partial', K => {
const {span, sum, C, go, mix, on, partitions, character, centred, minus, card, chip} = K;
/* ---- counting ---- */
const ways = (n, skip) => { const a = [1, ...Array(n).fill(0)]; for (let k = 1; k <= n; k++) if (!skip || k % skip) for (let i = k; i <= n; i++) a[i] += a[i - k]; return a; }, P = ways(1000), NOFOUR = ways(1000, 4), SIZES = [10, 20, 50, 100, 200], WITH4 = SIZES.map(n => 1 - NOFOUR[n] / P[n]);
const hooks = L => L.map((v, i) => span(v).map(j => v - j + L.filter((w, q) => q > i && w > j).length)), isCore = (L, t) => hooks(L).flat().every(h => h % t), STAIR = [3, 2, 1], HOOKS = hooks(STAIR), first = (n, t) => partitions(n).find(L => isCore(L, t)), GALLERY = span(12).map(i => first(i + 1, 4)), NOCORE = [[2, 2], [3, 3]].map(([n, t]) => [n, t, !!first(n, t)]);
const COL6 = partitions(6).reverse(), ROW6 = COL6.map(m => character(STAIR, m)), PLAIN = [...partitions(4)].reverse(), ONE = PLAIN.map(m => character([3, 1], m)), ones = m => m.filter(v => v === 1).length;
// the share of the columns for n = 1000 with exactly j ones
const N = 1000, CUT = 16 / 25 * Math.sqrt(N), BARS = span(91).map(j => (P[N - j] - P[N - j - 1]) / P[N]), CAUGHT = sum(BARS.filter((_, j) => j < CUT)), LIMIT = 1 - Math.exp(-16 * Math.PI / (25 * Math.sqrt(6))), EDGE = 1 - Math.exp(-1), HOOK = [112, 39, 73, 380871566, 761002156];
const pc = (v, d = 1) => (100 * v).toFixed(d) + '%', thin = n => String(n).replace(/\B(?=(\d{3})+$)/g, ' ');
/* ---- drawing ---- */
const label = (g, m, x, y, size = 16.5, colour = C.soft) => { const t = m.length > 2 ? [m.slice(0, Math.ceil(m.length / 2)).join('+'), '+' + m.slice(Math.ceil(m.length / 2)).join('+')] : [m.join('+')]; t.forEach((v, i) => g.text(x, y + (i - (t.length - 1)) * 17, v, size, colour, 'center', 600)); };
const squares = (g, rows, x, y, z, k = () => 1, look = () => [C.mint, C.teal], word) => rows.forEach((v, i) => span(v).forEach(j => { const [f, e] = look(i, j); card(g, x + (j + .5) * z, y + (i + .5) * z, z - 3, '', f, e); if (word) g.fade(k(i, j), () => g.text(x + (j + .5) * z, y + (i + .5) * z, word(i, j), z * .42)); }));
const meter = (g, y, words, v, f, e, k = 1, x = 36, w = 330) => { g.text(x, y - 17, words, 18, C.ink, 'left'); g.box(x, y, w, 32, C.paper, C.line, 6, 2); if (v * k > .01) g.box(x, y, w * v * k, 32, f, e, 6, 2); };
const chart = (g, k, line, words) => { const X = j => 34 + j * 3.95, top = Math.max(...BARS); BARS.forEach((v, j) => { const h = 200 * v / top * k, hit = j < line; g.box(X(j), 316 - h, 3.5, h, hit ? C.gold : C.mint, hit ? C.brown : C.teal, 0, .7); }); g.line([[28, 317], [396, 317]], C.line, 2.5); [0, 20, 40, 60, 80].forEach(j => g.text(X(j) + 2, 334, j, 16.5, C.soft, 'center', 500)); g.text(210, 358, words, 17, C.soft, 'center', 500); if (line > .5) g.line([[X(Math.ceil(line)) - .3, 92], [X(Math.ceil(line)) - .3, 316]], C.red, 3); return X; };
const tower = (g, k, x = 30, y = 84, z = 11) => { let row = 0; [[4, 27], [3, 20], [2, 14], [2, 9]].forEach(([n, w], b) => { span(n).forEach(i => { const a = k(row); g.fade(a, () => g.box(x, y + row * (z + 9) + b * 5, w * z * a, z + 6, b % 2 ? C.mint : C.gold, b % 2 ? C.teal : C.brown, 3, 1.6)); row++; }); }); g.fade(k(row), () => g.box(x, y + row * (z + 9) + 20, z, z + 6, C.deep, C.deep, 3)); };
return {name: 'Minus signs and zeros in a character table: what is known', poster: 33, logic: {STAIR, HOOKS, GALLERY, NOCORE, COL6, ROW6, ONE, PLAIN, SIZES, WITH4, BARS, CUT, CAUGHT, LIMIT, EDGE, HOOK, DIAL: 16 * Math.PI / (25 * Math.sqrt(6))}, scenes: [
  /* 1 */ [19, 'What is known', (g, s) => {
    meter(g, 128, 'zeros: as close to 100% as you like', 1, C.sky, C.blue, go(s, 2, 4)); g.fade(go(s, 4, 4.5), () => g.tick(346, 144, 10)); meter(g, 232, 'minus signs: at least about 56%', LIMIT, C.gold, C.brown, go(s, 7.4, 9.4)); g.fade(go(s, 9.4, 10), () => g.text(36 + 330 * (LIMIT + 1) / 2, 249, '?', 26, C.red, 'center', 700));
    g.say(on(s, .3), 320, 36, 'How much of a row can be zero? How much can be negative?', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[2, 'The question about **zeros** is answered. Known theorems are enough.', {tone: 'blue'}], [7.4, 'For **minus signs** we only know that the best share is at least about $56\\%$.', {tone: 'gold'}], [12, 'This film shows the idea behind both bars.', {tone: 'green'}]], {x: 512, top: 88, w: 236, gap: 16});
  }],
  /* 2 */ [24, 'Zeros, step 1: a stubborn shape', (g, s) => {
    const hot = s > 5 && s < 11, z = 74; squares(g, STAIR, 52, 88, z, (i, j) => i + j === 0 ? go(s, 7, 7.5) : go(s, 11 + (i * 3 + j) * .3, 11.4 + (i * 3 + j) * .3), (i, j) => hot && (i === 0 || j === 0) ? (i + j ? [C.sky, C.blue] : [C.gold, C.brown]) : [C.mint, C.teal], (i, j) => HOOKS[i][j]);
    g.say(on(s, .3), 320, 36, 'Look at the staircase shape $3+2+1$.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.5, 'Remember: the entry is $0$ when no strip of the right length comes off.'], [5, 'The **hook** of a square: the square, all squares to its right and all below it. Here 5 in total.', {tone: 'blue'}], [11, 'Write every hook size into its square.'], [14.5, 'A strip of length $t$ comes off exactly when some hook has size $t$.', {tone: 'gold'}], [19.5, 'There is no $4$ here. So a strip of 4 **never** comes off.', {tone: 'green'}]], {x: 512, top: 70, w: 240, gap: 11});
  }],
  /* 3 */ [24, 'Zeros, step 1: a stubborn shape', (g, s) => {
    COL6.forEach((m, i) => { const x = 50 + i % 4 * 100, y = 104 + Math.floor(i / 4) * 100, four = m.some(v => v % 4 === 0), v = ROW6[i], show = go(s, 1.6 + i * .3, 2 + i * .3); g.fade(show, () => { label(g, m, x, y - 2, 16.5, four && s > 5 ? C.blue : C.soft); card(g, x, y + 34, 44, minus(v), ...(four && s > 5.5 ? [C.sky, C.blue] : !v && s > 14 ? [C.sky, C.blue] : v < 0 ? [C.gold, C.brown] : [C.paper, C.line]), C.ink, 21); if (four && s > 5.5) g.glow(on(s, 5.5, 13.5), x - 22, y + 12, 44, 44, s, C.blue); }); });
    g.say(on(s, .3), 320, 32, 'The whole row of the staircase, for $n=6$.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[1.5, 'You may peel the strips in **any order**. The entry stays the same.'], [5.5, 'If the column has a $4$, start with it. Nothing fits: the entry is $0$.', {tone: 'blue'}], [10, 'No hook here is a multiple of 4. Such a shape is called a **4-core**.', {tone: 'gold'}], [14.5, 'This staircase is even better: it has 7 zeros in 11 columns.', {tone: 'green'}], [18.5, 'For a 4-core: a zero for **every** column with a multiple of 4.']], {x: 526, top: 62, w: 222, gap: 10});
  }],
  /* 4 */ [23, 'Zeros, step 1: a stubborn shape', (g, s) => {
    GALLERY.forEach((L, i) => g.fade(go(s, 1.4 + i * .35, 1.9 + i * .35), () => { const x = 60 + i % 4 * 96, y = 106 + Math.floor(i / 4) * 108; centred(g, L, x, y, 13); g.text(x, y + 49, 'n = ' + (i + 1), 16.5, C.soft); }));
    g.say(on(s, .3), 320, 32, 'Is there a 4-core for every $n$?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'For small $n$ you can simply find one.'], [6, '**Andrew Granville** and **Ken Ono** completed a proof in 1996: for each $t\\ge4$, every $n$ has a $t$-core.', {tone: 'green'}], [13, 'For smaller $t$ this fails:\nno 2-core has 2 squares,\nno 3-core has 3 squares.', {tone: 'red'}], [18.5, 'So $4$ is the first good choice.', {tone: 'gold'}]], {x: 526, top: 66, w: 222, gap: 12});
  }],
  /* 5 */ [24, 'Zeros, step 2: count the columns', (g, s) => {
    WITH4.forEach((v, i) => { const k = go(s, 2 + i * .9, 2.8 + i * .9), x = 40 + i * 70; g.box(x, 92, 54, 236, C.paper, C.line, 5, 2); g.box(x, 328 - 236 * v * k, 54, 236 * v * k, C.sky, C.blue, 5, 2); g.fade(k, () => g.text(x + 27, 308, (Math.floor(1000 * v) / 10).toFixed(1) + '%', 16.5, C.blue, 'center', 700)); g.text(x + 27, 346, SIZES[i], 18, C.soft); }); g.text(207, 372, 'the number of squares n', 17, C.soft, 'center', 500);
    g.say(on(s, .3), 320, 36, 'How many columns contain a multiple of 4?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'Blue is the share of columns with at least one part $4, 8, 12, \\dots$', {tone: 'blue'}], [8, 'For $n=200$ only about 1 column in ' + Math.round(1 / (1 - WITH4[4])) + ' has none.'], [12.5, 'A large number is split into many parts. To avoid **all** multiples of 4 is very rare.', {tone: 'gold'}], [18.5, 'The share goes to $100\\%$.', {tone: 'green'}]], {x: 514, top: 76, w: 236, gap: 13});
  }],
  /* 6 */ [23, 'Zeros, step 2: count the columns', (g, s) => {
    g.say(on(s, .3), 320, 40, 'Put the two steps together', {tone: 'big', size: 24, w: 560});
    g.say(on(s, 1.6), 320, 116, '$\\dfrac{N_0(\\lambda)}{p(n)}\\ \\ge\\ 1-\\dfrac{\\text{columns without a multiple of 4}}{p(n)}\\ \\longrightarrow\\ 1$', {w: 600, size: 20, tone: 'green'});
    g.say(on(s, 5), 150, 212, '$\\lambda$ is a 4-core with $n$ squares.', {w: 230, to: [92, 152], bend: -6, tone: 'blue'}); g.say(on(s, 8.4), 440, 212, 'This part shrinks to zero.', {w: 260, to: [414, 154], bend: 6, tone: 'gold'});
    g.say(on(s, 12), 320, 290, 'So $M_0(n)\\to1$: in a large table some row is almost completely zero.', {w: 540, size: 20, tone: 'green'});
    g.say(on(s, 16.6), 320, 372, 'Each step was known before. This site didn’t find the whole argument written down as an answer to the question.', {w: 560});
  }],
  /* 7 */ [23, 'Minus signs, step 1: count the ones', (g, s) => {
    centred(g, [3, 1], 200, 104, 25); PLAIN.forEach((m, j) => g.fade(go(s, 1.6 + j * .4, 2.1 + j * .4), () => { const x = 48 + j * 76, v = ONE[j], [f, e] = v < 0 ? [C.gold, C.brown] : v ? [C.mint, C.teal] : [C.paper, C.line]; label(g, m, x, 182, 17); g.text(x, 214, ones(m) + ' − 1', 19, C.brown); card(g, x, 262, 54, minus(v), f, e, C.ink, 25); }));
    g.say(on(s, .3), 320, 36, 'Now the minus signs. Start with an easy row.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.5, 'In the row $3+1$ each entry is the number of **ones** in the column, minus 1.', {tone: 'blue'}], [7.5, 'No ones: the entry is negative.', {tone: 'gold'}], [11.5, 'But in a big table nearly every column has some ones. So this row is mostly positive.', {tone: 'red'}]], {x: 520, top: 80, w: 224, gap: 15});
    g.say(on(s, 17), 200, 352, 'Can we find rows where the limit is much **higher** than 1?', {w: 340, tone: 'green'});
  }],
  /* 8 */ [25, 'Minus signs, step 1: count the ones', (g, s) => {
    tower(g, i => go(s, .8 + i * .15, 1.3 + i * .15)); g.fade(go(s, 3, 3.5), () => g.text(56, 336, 'one last square', 17, C.soft, 'left'));
    g.say(on(s, .3), 320, 32, 'The rows of **Simon Watts**, in a preprint of December 2026', {w: 620, size: 20, tone: 'bare'});
    g.stack(s, [[2, 'A sketch: blocks of equally long rows, and one single square at the end.'], [6.5, '$\\mathcal D\\cdot\\chi^{\\lambda}(\\mu)=f_1\\,A-B$', {tone: 'green', size: 20}], [9, '$f_1$ is the number of ones in the column. $A$ and $B$ come from the other parts, and $\\mathcal D\\gt0$ is fixed.', {tone: 'blue'}], [15.5, 'If $A\\gt0$, the entry is negative when $f_1$ is below $B/A$.', {tone: 'gold'}], [20, 'So $B/A$ is the new limit.']], {x: 512, top: 62, w: 242, gap: 11});
  }],
  /* 9 */ [24, 'Minus signs, step 2: how many ones?', (g, s) => {
    chart(g, go(s, .8, 2.4), CUT * go(s, 9, 11.5), 'number of ones in the column (n = 1000)');
    g.fade(go(s, 13.5, 14), () => g.text(232, 118, pc(CAUGHT, 0) + ' of the columns', 19, C.brown, 'center', 700));
    g.say(on(s, .3), 320, 32, 'The hard part: how high is the limit?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'The bars show how common each number of ones is.'], [5.5, 'The preprint proves, for almost all columns and large $n$: $A\\gt0$ and\n$B/A\\approx16\\sqrt n/25$.', {tone: 'green'}], [11.5, 'For $n=1000$ that line would stand near $20$. Gold is below the line.', {tone: 'gold'}], [17, 'The proof is about very large $n$. This picture only shows the counting.', {tone: 'red'}]], {x: 520, top: 64, w: 222, gap: 11});
  }],
  /* 10 */ [23, 'Minus signs, step 2: how many ones?', (g, s) => {
    g.say(on(s, .3), 320, 40, 'What comes out', {tone: 'big', size: 24, w: 560});
    g.say(on(s, 1.6), 320, 106, '$\\dfrac{N_-(\\lambda_n)}{p(n)}\\ \\longrightarrow\\ 1-e^{-16\\pi/(25\\sqrt6)}=0.5599\\ldots$', {w: 600, size: 21, tone: 'green'});
    g.say(on(s, 5.5), 160, 208, 'For each large $n$ there is a row that is about **56%** negative.', {w: 286, tone: 'gold'}); g.say(on(s, 9.5), 480, 208, '$e=2.718\\ldots$ appears because long lists of ones get rarer and rarer.', {w: 286, tone: 'blue'});
    g.fade(go(s, 13.4, 13.9), () => g.tick(66, 304, 13)); g.say(on(s, 13.4), 330, 304, 'This theorem was checked by a computer, line by line, in the language **Lean 4**.', {w: 470});
    g.say(on(s, 17.6), 320, 380, 'The paper is a preprint. It has not been reviewed by a journal yet.', {w: 590, tone: 'red', size: 18.5});
  }],
  /* 11 */ [22, 'What is still open', (g, s) => {
    const X = v => 40 + (v - .5) * 1120; g.line([[40, 210], [600, 210]], C.line, 6); g.fade(go(s, 1, 1.6), () => { g.line([[40, 210], [mix(40, X(LIMIT), go(s, 1, 2.4)), 210]], C.gold, 12); g.disc(X(LIMIT), 210, 11, C.gold, C.brown, 3); g.text(X(LIMIT), 178, '56.0%', 20, C.brown); }); g.fade(go(s, 6, 6.6), () => { g.disc(X(EDGE), 210, 11, C.paper, C.blue, 3); g.text(X(EDGE), 178, pc(EDGE), 20, C.blue); }); g.fade(go(s, 11.5, 12), () => { g.text(440, 176, '?', 34, C.red, 'center', 700); g.disc(600, 210, 9, C.paper, C.red, 3); }); [[40, '50%'], [600, '100%']].forEach(([x, t]) => g.text(x, 240, t, 17, C.soft));
    g.say(on(s, .3), 320, 40, 'Where could the true limit for minus signs be?', {w: 610, size: 20.5, tone: 'bare'});
    g.say(on(s, 2.5), 106, 104, 'reached, with proof', {w: 200, to: [104, 164], bend: 4, tone: 'gold'});
    g.say(on(s, 6.5), 214, 316, 'A stronger claim in the same paper would give $1-1/e$. That part is **not settled**. It is Other-04 on this site.', {w: 320, to: [190, 224], bend: 8, tone: 'blue'});
    g.say(on(s, 12), 498, 316, 'This site knows of no proof that rules out **any** share below $100\\%$.', {w: 230, to: [448, 222], bend: 8, tone: 'red'});
  }],
  /* 12 */ [23, 'What is still open', (g, s) => {
    const cx = 60, z = 3; g.fade(go(s, .8, 1.4), () => { g.box(cx, 92, 39 * 5, 9, C.mint, C.teal, 1, 1.6); g.box(cx, 101, 9, 73 * 2.9, C.mint, C.teal, 1, 1.6); g.span(1, [cx, 82], [cx + 195, 82]); g.text(cx + 98, 68, '39 squares', 17, C.ink); g.text(cx + 20, 262, '73 below', 17, C.ink, 'left'); }); g.fade(go(s, 5, 5.6), () => { g.text(248, 176, thin(HOOK[3]), 21, C.brown, 'center', 700); g.text(248, 202, 'minus signs in', 17, C.soft); g.text(248, 228, thin(HOOK[4]) + ' columns', 19, C.ink); });
    g.say(on(s, .3), 320, 32, 'Do simpler rows also beat one half?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.5, 'A hook shape with $n=112$ is already $50.05\\%$ negative. This site counted it exactly.', {tone: 'gold'}], [8, 'Another preprint by Watts found hooks that beat the sign row for 15 values of $n$.', {tone: 'blue'}], [13.5, 'But samples up to $n=601$ stay very close to one half.', {tone: 'red'}], [18, 'So hooks don’t seem to explain the $56\\%$.']], {x: 512, top: 66, w: 240, gap: 12});
    g.say(on(s, 15), 206, 360, 'It is a sample, not a proof.', {w: 320, size: 18});
  }],
  /* 13 */ [22, 'What is still open', (g, s) => {
    const X = c => 62 + c * 300, Y = v => 330 - v * 340, f = c => 1 - Math.exp(-c), at = 16 * Math.PI / (25 * Math.sqrt(6)); g.arrow([62, 336], [62, 88], C.line, 3); g.arrow([56, 330], [392, 330], C.line, 3); g.text(214, 354, 'height of the limit', 17, C.soft, 'center', 500); g.text(72, 82, 'share of minus signs', 17, C.soft, 'left', 500);
    const pts = span(41).map(i => [X(i / 40), Y(f(i / 40))]); g.fade(go(s, 1.4, 2.2), () => g.line(pts, C.blue, 3, [3, 8])); g.fade(go(s, 2.4, 3), () => { g.disc(X(at), Y(f(at)), 9, C.gold, C.brown, 3); g.text(X(at) - 14, Y(f(at)) - 14, '56.0%', 19, C.brown, 'right'); g.text(X(at) - 14, Y(f(at)) + 60, 'proved', 17, C.brown, 'right'); g.line([[X(at), Y(f(at)) + 12], [X(at), 330]], C.brown, 2, [4, 7]); }); g.fade(go(s, 12, 12.6), () => { g.line([[X(1), 330], [X(1), Y(f(1)) + 10]], C.red, 3); g.disc(X(1), Y(f(1)), 9, C.paper, C.red, 3); g.text(X(1) + 10, Y(f(1)) - 26, pc(EDGE), 19, C.red); });
    g.say(on(s, .3), 320, 36, 'Why does the method stop?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'A higher limit for the ones catches more columns.'], [5.5, 'The preprint has a written argument for the whole dotted curve. But it calls this part still open.', {tone: 'blue'}], [12, 'Even then these rows would stop at $63.2\\%$.', {tone: 'red'}], [16.5, 'To go further, or to prove a cap, needs a **new idea**.', {tone: 'gold'}]], {x: 512, top: 76, w: 240, gap: 13});
  }],
  /* 14 */ [19, 'What is still open', (g, s) => {
    g.say(on(s, .2), 320, 34, 'Where it stands', {tone: 'big', size: 23, w: 500});
    meter(g, 110, 'zeros', 1, C.sky, C.blue, go(s, .5, 1.6)); g.fade(go(s, 1.6, 2), () => g.tick(346, 126, 10)); meter(g, 200, 'minus signs', LIMIT, C.gold, C.brown, go(s, 4, 5)); g.fade(go(s, 5, 5.5), () => g.text(36 + 330 * (LIMIT + 1) / 2, 217, '?', 26, C.red, 'center', 700));
    g.stack(s, [[1.6, '**Solved:** the best share of zeros goes to $100\\%$.', {tone: 'green'}], [4.5, '**Proved in a preprint:** some row is about $56\\%$ negative, for each large $n$.', {tone: 'gold'}], [9, '**Open:** the true limit for minus signs. It could be anywhere from $56\\%$ to $100\\%$.', {tone: 'red'}]], {x: 512, top: 74, w: 240, gap: 15});
    g.say(on(s, 13), 201, 312, 'Half of this question is still waiting for an answer.', {w: 330});
  }]
]};
});
