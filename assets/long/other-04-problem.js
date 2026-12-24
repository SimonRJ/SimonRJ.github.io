longFilms.add('other-04-problem', K => {
const {span, sum, C, go, mix, on, years, partitions, character, centred, minus, card, chip} = K;
/* ---- counting columns ---- */
const count = n => { const p = [1, ...Array(n).fill(0)]; for (let k = 1; k <= n; k++) for (let i = k; i <= n; i++) p[i] += p[i - k]; return p; }, N = 1000, P = count(N), S = Math.sqrt(6 * N) / Math.PI, BARS = span(91).map(j => (P[N - j] - P[N - j - 1]) / P[N]), under = L => sum(BARS.filter((_, j) => j < L)), DIALS = [.2, .4, .6, .8, 1], DOTS = DIALS.map(c => [c, under(c * S)]), f = c => 1 - Math.exp(-c);
const PART = partitions(4), COLS = [...PART].reverse(), T = PART.map(r => COLS.map(m => character(r, m))), ones = m => m.filter(v => v === 1).length, FIVE = [...partitions(5)].reverse(), ROW41 = FIVE.map(m => character([4, 1], m)), SIX = partitions(6).filter(m => ones(m) > 1), CUT = SIX.map(m => m.slice(0, -2));
// the row (2, 2, 1): columns with a one, then A, B and the entry (A and B are worked out again in the check file)
const SMALL = [[[4, 1], 0, -2], [[3, 1, 1], -2, -2], [[2, 2, 1], 4, 2], [[2, 1, 1, 1], 0, 2], [[1, 1, 1, 1, 1], 4, 10]], ENTRY = SMALL.map(([m]) => character([2, 2, 1], m)), POLY = [-1, 2, -3, 4, -3, 2, -1];
// for every n: all pairs of a block row and a column with a one, and how many of them have A > 0. Then the number of terms for 2, 3, 4, 5 variables.
const PLUS = [[5, 7, 10], [6, 11, 14], [7, 26, 44], [8, 35, 60], [9, 75, 154], [10, 107, 240], [11, 226, 504]], TERMS = [[2, 7], [3, 82], [4, 1367], [5, 29841]];
const pc = (v, d = 1) => (100 * v).toFixed(d) + '%', thin = n => String(n).replace(/\B(?=(\d{3})+$)/g, ' ');
/* ---- drawing ---- */
const label = (g, m, x, y, size = 16.5, colour = C.soft) => { const t = m.length > 2 ? [m.slice(0, Math.ceil(m.length / 2)).join('+'), '+' + m.slice(Math.ceil(m.length / 2)).join('+')] : [m.join('+')]; t.forEach((v, i) => g.text(x, y + (i - (t.length - 1)) * 17, v, size, colour, 'center', 600)); };
const tint = v => v < 0 ? [C.gold, C.brown] : v ? [C.mint, C.teal] : [C.paper, C.line];
const chart = (g, k, line, base = 316) => { const X = j => 34 + j * 3.95, top = Math.max(...BARS); BARS.forEach((v, j) => { const h = 196 * v / top * k, hit = j < line; g.box(X(j), base - h, 3.5, h, hit ? C.gold : C.mint, hit ? C.brown : C.teal, 0, .7); }); g.line([[28, base + 1], [396, base + 1]], C.line, 2.5); [0, 20, 40, 60, 80].forEach(j => g.text(X(j) + 2, base + 18, j, 16.5, C.soft, 'center', 500)); g.text(210, base + 42, 'number of ones in the column (n = 1000)', 17, C.soft, 'center', 500); if (line > .5) g.line([[X(Math.ceil(line)) - .3, base - 214], [X(Math.ceil(line)) - .3, base]], C.red, 3); return X; };
const BLOCKS = [[4, 27], [3, 20], [2, 14], [2, 9]], tower = (g, k, x = 30, y = 84, z = 11) => { let row = 0; BLOCKS.forEach(([n, w], b) => { span(n).forEach(() => { const a = k(row, b); g.fade(a, () => g.box(x, y + row * 20 + b * 5, w * z * a, 17, b % 2 ? C.mint : C.gold, b % 2 ? C.teal : C.brown, 3, 1.6)); row++; }); }); g.fade(k(row, 4), () => g.box(x, y + row * 20 + 20, z, 17, C.deep, C.deep, 3)); };
const YEARS = ['2022', '2025', '2026'];
return {name: 'Do Watts’ block rows reach 63.2% minus signs? The problem', poster: 88, logic: {T, COLS, PART, FIVE, ROW41, SIX, CUT, BARS, S, DOTS, SMALL, ENTRY, POLY, PLUS, TERMS, f}, scenes: [
  /* 1 */ [22, 'Signs in a table', (g, s) => {
    const x = 96, y = 112, w = 57, h = 49; T.forEach((r, i) => { g.fade(go(s, 1 + i * .3, 1.5 + i * .3), () => centred(g, PART[i], x - 42, y + i * h + h / 2, 11)); r.forEach((v, j) => g.fade(go(s, 6 + i * .4 + j * .1, 6.5 + i * .4 + j * .1), () => { const gold = s > 12.5 && v < 0, [a, b] = gold ? tint(v) : [C.paper, C.line]; g.box(x + j * w + 2, y + i * h + 2, w - 4, h - 4, a, b, 6, 1.8); g.text(x + (j + .5) * w, y + (i + .5) * h, minus(v), 21); })); }); COLS.forEach((m, j) => g.fade(go(s, 5 + j * .2, 5.5 + j * .2), () => label(g, m, x + (j + .5) * w, y - 14)));
    g.say(on(s, .3), 320, 36, 'Every shape made of $n$ squares has a row of numbers.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[1.5, 'A shape $\\lambda$ is a **partition** of $n$: a way to write $n$ as a sum.', {tone: 'blue'}], [6, 'Its row has one entry $\\chi^{\\lambda}(\\mu)$ for each partition $\\mu$ of $n$. These are the columns.', {tone: 'green'}], [12.5, 'Gold marks the **negative** entries. This is the table for $n=4$.', {tone: 'gold'}], [17, 'It describes how shuffles of $n$ cards act.']], {x: 512, top: 72, w: 238, gap: 12});
  }],
  /* 2 */ [22, 'Signs in a table', (g, s) => {
    centred(g, [4, 1], 200, 102, 24); FIVE.forEach((m, j) => g.fade(go(s, 1.4 + j * .35, 1.9 + j * .35), () => { const x = 34 + j * 57, v = ROW41[j], [a, b] = tint(v); label(g, m, x, 180, 16.5); g.fade(go(s, 5 + j * .3, 5.5 + j * .3), () => { g.text(x, 214, ones(m), 20, C.blue); card(g, x, 262, 46, minus(v), a, b, C.ink, 22); }); }));
    g.say(on(s, .3), 320, 36, 'One row is very easy: the shape $4+1$, for $n=5$.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[1.5, 'Count the ones in the column. This number is called $f_1$.', {tone: 'blue'}], [6, 'The entry is always $f_1-1$.', {tone: 'green', size: 19.5}], [10, 'So it is negative only when the column has **no** ones at all.', {tone: 'gold'}]], {x: 528, top: 84, w: 212, gap: 15});
    g.say(on(s, 15), 200, 350, 'Big idea: let the number of ones decide the sign, but with a higher limit!', {w: 350, tone: 'green'});
  }],
  /* 3 */ [23, 'Where it comes from', (g, s) => {
    const now = s < 7 ? 0 : 2; years(g, on(s, .2), YEARS, now); const meter = (y, v, words, a, e, r) => g.fade(go(s, a, a + .5), () => { g.text(36, y - 16, words, 17.5, C.ink, 'left'); g.box(36, y, 330, 30, C.paper, C.line, 6, 2); g.box(36, y, 330 * v * go(s, a, a + 1.4), 30, e, r, 6, 2); });
    meter(110, .5, 'sign row: just under 50%', 2.4, C.sand, C.rust); meter(190, f(16 * Math.PI / 25 / Math.sqrt(6)), 'proved for large n: about 56%', 8.6, C.gold, C.brown); meter(270, f(1), 'the hope: about 63.2%', 15, C.sky, C.blue);
    g.say(on(s, .3), 320, 36, 'Which row has the most minus signs?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.5, '**Sam Hopkins** asked in 2022. The sign row, made of $+1$ and $-1$, seemed to be the answer.', {tone: 'blue'}], [7.5, 'In December 2026 **Simon Watts** posted a preprint with rows that are about $56\\%$ negative.', {tone: 'gold'}], [14.5, 'Its Proposition 2 is a stronger statement. That is the problem of this film.', {tone: 'green'}]], {x: 512, top: 68, w: 240, gap: 12, bottom: 372});
  }],
  /* 4 */ [23, 'How common are ones?', (g, s) => {
    const L = s < 9 ? 1 : mix(1, 24.7, go(s, 9, 14)); chart(g, go(s, .8, 2.4), s > 4.5 ? L : 0); if (s > 4.5) g.fade(go(s, 5, 5.5), () => g.text(262, 122, 'below the line: ' + pc(under(L), 0), 20, C.brown, 'center', 700));
    g.say(on(s, .3), 320, 36, 'How many ones does a column have?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.5, 'The bars count all columns for $n=1000$ by their number of ones.'], [5, 'Limit 1: only the first bar is below it. That is very little.', {tone: 'red'}], [9, 'Push the limit up, and it catches more and more columns.', {tone: 'gold'}], [15.5, 'If all of these entries were negative, the row would beat the sign row by far.', {tone: 'green'}]], {x: 524, top: 72, w: 216, gap: 12});
  }],
  /* 5 */ [24, 'How common are ones?', (g, s) => {
    SIX.forEach((m, i) => { const y = 104 + i * 50, k = go(s, 1.6 + i * .5, 2.1 + i * .5), x0 = 40; g.fade(k, () => { m.forEach((v, j) => { const last = j >= m.length - 2, gone = last ? go(s, 7, 8.5) : 0; g.fade(1 - gone * .8, () => card(g, x0 + j * 32 - 0, y, 28, v, last ? C.gold : C.mint, last ? C.brown : C.teal, C.ink, 17)); }); }); g.fade(go(s, 9 + i * .4, 9.5 + i * .4), () => { g.arrow([232, y], [264, y], C.rust, 3.4); CUT[i].forEach((v, j) => card(g, 292 + j * 32, y, 28, v, C.sky, C.blue, C.ink, 17)); }); });
    g.say(on(s, .3), 320, 36, 'A neat trick counts the columns with many ones.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[1.5, 'Take $n=6$. These 5 columns have at least 2 ones.'], [6, 'Remove two ones from each. You get **every** partition of 4, once each.', {tone: 'gold'}], [12, 'So their number is $p(4)=5$. Here $p(n)$ counts the partitions of $n$.', {tone: 'blue'}], [17.5, 'In general, at least $j$ ones:\n$p(n-j)$ columns.', {tone: 'green'}]], {x: 526, top: 72, w: 214, gap: 12});
  }],
  /* 6 */ [24, 'How common are ones?', (g, s) => {
    const X = c => 62 + c * 290, Y = v => 326 - v * 330; g.arrow([62, 332], [62, 88], C.line, 3); g.arrow([56, 326], [392, 326], C.line, 3); g.text(210, 372, 'the dial γ', 17.5, C.soft, 'center', 500); g.text(72, 80, 'share of the columns below the limit', 17, C.soft, 'left', 500); [0, .5, 1].forEach(c => g.text(X(c), 346, c, 16.5, C.soft, 'center', 500));
    g.grow(span(61).map(i => [X(i / 60), Y(f(i / 60))]), go(s, 2, 5), C.teal, 4.5); DOTS.forEach(([c, v], i) => g.fade(go(s, 9.5 + i * .4, 10 + i * .4), () => g.disc(X(c), Y(v), 6.5, C.gold, C.brown, 2.5))); g.fade(go(s, 15, 15.6), () => { g.line([[X(1), Y(f(1))], [X(1), 326]], C.red, 2.5, [4, 7]); g.halo(1, X(1), Y(f(1)), 10, s, C.red); g.text(X(1) - 12, 176, pc(f(1)), 21, C.red, 'right', 700); });
    g.say(on(s, .3), 320, 36, 'For huge $n$ the shares follow one smooth curve.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[2, 'Put the limit at $\\gamma\\cdot s$, where $s=\\sqrt{6n}/\\pi$. The Greek letter $\\gamma$ (gamma) is a dial from 0 to 1.', {tone: 'blue'}], [8.5, 'The share below it tends to $1-e^{-\\gamma}$. The dots show $n=1000$.', {tone: 'green'}], [15, 'At the end of the dial: $1-1/e$, about $63.2\\%$.', {tone: 'red'}]], {x: 514, top: 72, w: 234, gap: 14});
  }],
  /* 7 */ [25, 'The block rows', (g, s) => {
    tower(g, (r, b) => go(s, [2, 6, 7, 8, 11][b] + r * .08, [2.6, 6.6, 7.6, 8.6, 11.6][b] + r * .08)); g.fade(go(s, 12, 12.5), () => g.text(52, 337, 'one last square', 17, C.soft, 'left')); g.fade(go(s, 15, 15.6), () => { g.span(1, [346, 84], [346, 314]); g.text(366, 200, 'r', 24, C.rust); });
    g.say(on(s, .3), 320, 34, 'Now build a row where the ones decide. A sketch:', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[2, 'Start with a **block** of equally long rows.', {tone: 'gold'}], [6, 'Add thinner blocks. Each new block has only a small part of the rows so far.'], [11, 'End with one single square.', {tone: 'green'}], [15, 'Let $r$ be the number of rows before it. Stop when $r^2$ reaches $\\gamma\\cdot s$.', {tone: 'blue'}], [19.5, 'Exact rules in the preprint fix **one** shape $\\lambda_n$ for each large $n$.']], {x: 514, top: 64, w: 238, gap: 11});
  }],
  /* 8 */ [25, 'The block rows', (g, s) => {
    const x = j => 122 + j * 62, rows = [['f₁', m => ones(m[0])], ['A', m => m[1]], ['B', m => m[2]]]; centred(g, [2, 2, 1], 44, 116, 17); SMALL.forEach((m, j) => g.fade(go(s, 1.6 + j * .3, 2.1 + j * .3), () => label(g, m[0], x(j), 126, 16.5))); rows.forEach(([t, v], i) => { const y = 164 + i * 40; g.fade(go(s, 6 + i * .8, 6.5 + i * .8), () => { g.text(60, y, t, 21, C.blue); SMALL.forEach((m, j) => g.text(x(j), y, minus(v(m)), 21, C.ink)); }); }); g.fade(go(s, 11.5, 12), () => { g.line([[36, 266], [398, 266]], C.line, 2.5); g.text(60, 292, 'entry', 18, C.blue); }); SMALL.forEach((m, j) => g.fade(go(s, 12 + j * .4, 12.5 + j * .4), () => { const [a, b] = tint(ENTRY[j]); card(g, x(j), 294, 42, minus(ENTRY[j]), a, b, C.ink, 21); }));
    g.say(on(s, .3), 320, 34, 'A formula for such rows. Try the small shape $2+2+1$.', {w: 610, size: 20, tone: 'bare'});
    g.say(on(s, 2), 216, 366, '$\\mathcal D\\cdot\\chi^{\\lambda}(\\mu)=f_1\\,A-B$', {w: 320, tone: 'green', size: 21});
    g.stack(s, [[5.5, '$A$ and $B$ are whole numbers. They come from the shape and from the other parts of $\\mu$.', {tone: 'blue'}], [11.5, 'Here $\\mathcal D=2$. Last column: $\\ 5\\cdot4-10=10$, and half of it is $5$.', {tone: 'gold'}], [17, 'It works for all block rows and all columns with a one.']], {x: 522, top: 64, w: 226, gap: 12});
  }],
  /* 9 */ [25, 'The block rows', (g, s) => {
    g.say(on(s, .3), 320, 36, 'What are the numbers $A$ and $B$? They are **constant terms**.', {w: 610, size: 20, tone: 'bare'});
    g.say(on(s, 1.8), 320, 92, 'For the shape $2+2+1$ and the column $2+2+1$ you multiply out:', {w: 600, size: 18.5, tone: 'bare'});
    g.say(on(s, 4), 320, 144, '$\\left(w+\\tfrac1w\\right)^{\\!2}\\ (1-w)\\left(1-\\tfrac1w\\right)$', {w: 500, size: 21, tone: 'blue'});
    POLY.forEach((c, i) => g.fade(go(s, 7.5 + i * .35, 8 + i * .35), () => { const x = 76 + i * 81, mid = i === 3; g.box(x - 36, 200, 72, 58, mid ? C.gold : c < 0 ? C.blush : C.mint, mid ? C.brown : c < 0 ? C.red : C.teal, 7, 2); const e = 3 - i, name = e === 0 ? '' : e === 1 ? 'w' : e > 0 ? 'w' + ['', '', '²', '³'][e] : '/w' + ['', '', '²', '³'][-e]; g.text(x, 229, (c < 0 ? '−' : '+') + (Math.abs(c) === 1 && e > 0 ? '' : Math.abs(c)) + name, 21); }));
    g.halo(0, 0, 0, 1); g.glow(on(s, 12), 76 + 3 * 81 - 36, 200, 72, 58, s);
    g.say(on(s, 12), 320, 306, 'The term without any $w$ is the constant term. So $A=4$.', {w: 520, tone: 'gold'});
    g.say(on(s, 16.6), 320, 384, 'With $r$ rows before the last square there are $r$ variables $z_1,\\dots,z_r$. For $B$ you first multiply by $(z_1+\\cdots+z_r)\\left(1/z_1+\\cdots+1/z_r\\right)$.', {w: 590, size: 18});
  }],
  /* 10 */ [26, 'The conjecture', (g, s) => {
    g.say(on(s, .3), 320, 34, 'The statement (Watts, 2026, Proposition 2)', {tone: 'big', size: 23, w: 600});
    g.say(on(s, 1.6), 320, 80, 'Fix $\\ 0\\lt\\gamma\\lt1$. For the block rows $\\lambda_n$ and almost all columns:', {w: 600, size: 19, tone: 'bare'});
    g.say(on(s, 4.4), 320, 138, '$A=(1+o(1))\\,\\mathcal M\\qquad\\qquad B-r^2A=o(\\sqrt n)\\,\\mathcal M$', {w: 600, size: 21, tone: 'green'});
    g.say(on(s, 8), 160, 226, '$\\mathcal M$ is a positive number. So $A$ is positive.', {w: 280, to: [196, 170], bend: 6, tone: 'gold'}); g.say(on(s, 11.4), 480, 226, 'So $B/A$ is very close to $r^2$.', {w: 270, to: [448, 170], bend: -6, tone: 'gold'});
    g.say(on(s, 14.8), 320, 296, '$o(1)$ is an error that shrinks to $0$ when $n$ grows. $o(\\sqrt n)$ is much smaller than $\\sqrt n$.', {w: 580, tone: 'blue'});
    g.say(on(s, 19.4), 320, 376, 'In words: the entry is negative when $\\mu$ has clearly fewer than $r^2$ ones, and positive when it has clearly more.', {w: 580, size: 19, tone: 'green'});
  }],
  /* 11 */ [23, 'The conjecture', (g, s) => {
    const L = 24.7 * mix(.3, .97, go(s, 5, 12)); chart(g, 1, L, 306); const X = j => 34 + j * 3.95; g.fade(go(s, 1.4, 2), () => { g.text(X(L / 2) - 2, 92, '−', 40, C.brown, 'center', 700); g.text(X(L) + 40, 92, '+', 34, C.deep, 'center', 700); }); g.fade(go(s, 5, 5.5), () => { const c = mix(.3, .97, go(s, 5, 12)); g.text(296, 150, 'γ = ' + c.toFixed(2), 21, C.blue, 'center', 700); g.text(296, 182, pc(f(c)), 25, C.brown, 'center', 700); });
    g.say(on(s, .3), 320, 34, 'What would follow from it?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.5, 'The sign changes at $r^2\\approx\\gamma\\cdot s$ ones.'], [5, 'So the negative share tends to $1-e^{-\\gamma}$, for every fixed $\\gamma$ below 1.', {tone: 'green'}], [11.5, 'Let $\\gamma$ come close to 1. Then rows exist with nearly $63.2\\%$ minus signs.', {tone: 'gold'}], [17.5, 'That would beat the $56\\%$ known today.', {tone: 'blue'}]], {x: 524, top: 72, w: 216, gap: 13});
  }],
  /* 12 */ [23, 'Why it is hard', (g, s) => {
    PLUS.forEach(([n, a, b], i) => { const x = 58 + i * 50, k = go(s, 2 + i * .5, 2.7 + i * .5), h = 220 * a / b * k; g.box(x - 20, 330 - h, 40, h, a / b > .5 ? C.mint : C.blush, a / b > .5 ? C.teal : C.red, 4, 2); g.fade(k, () => g.text(x, 316, Math.round(100 * a / b) + '%', 16.5, C.ink, 'center', 700)); g.text(x, 348, n, 17, C.soft); }); g.line([[30, 331], [388, 331]], C.line, 3); g.line([[30, 110], [388, 110]], C.deep, 2.5, [5, 8]); g.text(388, 95, '100%: what the claim says for huge n', 16.5, C.deep, 'right'); g.text(208, 372, 'the number of squares n', 17, C.soft, 'center', 500);
    g.say(on(s, .3), 320, 36, 'Is $A$ positive in small tables? Often not!', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'The bars show how often $A\\gt0$, over all small block rows and columns with a one.', {tone: 'blue'}], [8, 'For $n=11$ it is fewer than half.', {tone: 'red'}], [12, 'That is no contradiction. The claim is about **huge** $n$, and it names no starting point.', {tone: 'gold'}], [18, 'So small examples can’t test it.']], {x: 518, top: 72, w: 226, gap: 13});
  }],
  /* 13 */ [22, 'Why it is hard', (g, s) => {
    TERMS.forEach(([r, t], i) => g.fade(go(s, 1.6 + i * 1, 2.1 + i * 1), () => { const y = 96 + i * 58; g.text(40, y, 'r = ' + r, 20, C.blue, 'left'); const w = [14, 50, 96, 138][i]; g.box(112, y - 16, w, 32, C.mint, C.teal, 5, 2); span(Math.floor(w / 9)).forEach(q => q % 2 && g.box(112 + q * 9, y - 16, 9, 32, C.blush, null, 0)); g.box(112, y - 16, w, 32, null, C.teal, 5, 2); g.text(112 + w + 12, y, thin(t) + ' terms', 19, C.ink, 'left'); })); g.fade(go(s, 5, 5.5), () => g.text(200, 318, 'shape 2+2+⋯+2+1, column 1+1+⋯+1', 17, C.soft, 'center', 500));
    g.say(on(s, .3), 320, 36, 'The products explode.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Multiplying out gives more and more terms. Plus and minus signs are mixed.', {tone: 'red', until: 12}], [7, 'You must find the one constant term in this crowd, and show that it is positive.', {tone: 'blue'}], [12.5, 'And that for almost **all** columns.', {tone: 'gold'}]], {x: 512, top: 66, w: 244, gap: 10});
    g.say(on(s, 16.6), 320, 394, 'So a proof has to estimate the sum without ever writing it down.', {w: 580, tone: 'green'});
  }],
  /* 14 */ [20, 'Why it is hard', (g, s) => {
    g.say(on(s, .2), 320, 34, 'The problem in one picture', {tone: 'big', size: 23, w: 500}); tower(g, () => go(s, .5, 1), 30, 76);
    g.stack(s, [[1.8, 'A shape made of blocks, and one last square.'], [4.6, 'Few ones in the column: is the entry **negative**?', {tone: 'gold', size: 19}], [8, 'If yes for every dial setting below 1, the share comes as close to $63.2\\%$ as you like.', {tone: 'green'}], [13, 'The preprint has a written argument. It isn’t confirmed, so the question is **open**. The next film shows what is known.', {tone: 'red'}]], {x: 508, top: 72, w: 246, gap: 13});
  }]
]};
});
