longFilms.add('other-18-problem', K => {
const {span, sum, C, go, mix, on, years, dice} = K;
/* ---- a colouring is a list: 1 is red, 0 is blue (2 is gold); place i holds the number i + 1 ---- */
const steps = (n, k) => span(n).flatMap(a => span(n).slice(1).map(d => span(k).map(i => a + i * d))).filter(r => r[k - 1] < n), single = (c, k) => steps(c.length, k).filter(r => r.every(i => c[i] === c[r[0]]));
const all = n => span(1 << n).map(v => span(n).map(i => v >> (n - 1 - i) & 1)), BAD = [1, 1, 0, 0, 1, 0, 0, 1], GOOD = [1, 1, 0, 0, 1, 1, 0, 0], EIGHT = all(8), LEFT = EIGHT.filter(c => !single(c, 3).length), HIT = [1, 4, 7], TWELVE = steps(8, 3);
const KNOWN = [[3, 9], [4, 35], [5, 178], [6, 1132]], THREE = [...'00110012122020010112022121'].map(Number);
// Blocks of five numbers: 33 blocks can’t all look different.
const BLOCKS = (() => { const r = dice(7); return span(33).map(() => span(5).map(() => r() < .5 ? 1 : 0)); })(), TWIN = (() => { for (const i of span(33)) for (const j of span(33)) if (i < j && String(BLOCKS[i]) === String(BLOCKS[j])) return [i, j]; })(), PATTERN = [1, 1, 0, 1, 0], REDWAY = [0, 6, 12], BLUEWAY = [2, 7, 12];
// Red: the remainder after division by p is the remainder of a square number.
const squares = p => [...new Set(span(p - 1).map(i => (i + 1) ** 2 % p))].sort((a, b) => a - b), bySquares = (p, n) => { const S = new Set(squares(p)); return span(n).map(i => i % p ? S.has(i % p) ? 1 : 0 : i / p % 2); };
const SMALL = [11, 34], BIG = [617, 3703], TINY = bySquares(...SMALL), LONG = bySquares(...BIG), WAYS = (2n ** 3704n).toString(), TOWER = [16, 65536, (2n ** 65536n).toString().length], LOWER = [4, 5, 6, 7].map(k => [k, k * 2 ** (k - 1)]), DAYS = 253;
/* ---- drawing ---- */
const ink = v => [C.blue, C.red, C.gold][v], row = (g, c, x, y, z, {k = () => 1, names = 1, r = .42, from = 1} = {}) => c.forEach((v, i) => g.fade(k(i), () => { g.disc(x + i * z, y, z * r, v === null ? C.paper : ink(v), v === null ? C.line : '#fff', 2); if (names) g.text(x + i * z, y + 1, i + from, names === 1 ? 19 : names, v === 2 || v === null ? C.ink : '#fff'); }));
const jumps = (g, r, x, y, z, k, colour, up = 1) => r.slice(1).forEach((q, i) => g.hop([x + r[i] * z, y - up * z * .46], [x + q * z, y - up * z * .46], up * (12 + 9 * (r[1] - r[0])), go(k, i * .5, i * .5 + .5), colour, 4)), thin = n => String(n).replace(/\B(?=(\d{3})+$)/g, ' ');
return {name: 'Van der Waerden numbers', poster: 32, logic: {steps, single, BAD, GOOD, EIGHT, LEFT, HIT, TWELVE, KNOWN, THREE, BLOCKS, TWIN, PATTERN, REDWAY, BLUEWAY, squares, SMALL, BIG, TINY, LONG, WAYS, TOWER, LOWER, DAYS}, scenes: [
  /* 1 */ [21, 'Equal steps', (g, s) => {
    row(g, BAD, 46, 216, 46, {k: i => go(s, .8 + i * .2, 1.1 + i * .2)}); if (s > 6) { jumps(g, HIT, 46, 216, 46, go(s, 6, 8), C.brown); HIT.forEach((i, j) => g.halo(go(s, 6 + j * .8, 6.4 + j * .8), 46 + i * 46, 216, 24, s, C.brown)); } g.fade(go(s, 8.4, 8.8), () => { g.text(161, 142, '+ 3', 20, C.brown); g.text(299, 142, '+ 3', 20, C.brown); g.text(207, 288, '2, 5, 8: all red', 22, C.red); });
    g.say(on(s, .3), 320, 36, 'Colour the numbers $1$ to $8$ red or blue.', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'Search for three numbers of one colour with **equal steps** between them.', {tone: 'blue'}], [6, 'Here are some: $2$, $5$, $8$. Each step is $3$.', {tone: 'red'}], [11.5, 'Such a list $a$, $a+d$, $a+2d$, … is an **arithmetic progression**.', {tone: 'gold'}], [17, '$d$ is the size of the step.', {tone: ''}]], {x: 522, top: 82, w: 226, gap: 13});
  }],
  /* 2 */ [21, 'Equal steps', (g, s) => {
    const i = Math.floor((s - 3) / .85), r = i >= 0 && i < 12 ? TWELVE[i] : null; row(g, GOOD, 46, 216, 46); if (r) { jumps(g, r, 46, 216, 46, 1, C.brown); r.forEach(j => g.disc(46 + j * 46, 216, 22, null, C.gold, 4.5)); } if (s > 3) g.text(207, 288, 'group ' + Math.min(12, i + 1) + ' of 12: ' + (r ? 'two colours' : 'all fine'), 20, i > 11 ? C.deep : C.soft); g.fade(go(s, 13.6, 14), () => g.tick(207, 330, 17));
    g.say(on(s, .3), 320, 36, 'Can you avoid it? Yes, here!', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'Two red, two blue, two red, two blue.', {tone: 'blue'}], [4.5, 'There are $12$ groups of three with equal steps. Test them all.', {tone: 'gold'}], [13.6, 'Each group has both colours. So $8$ numbers can escape.', {tone: 'green'}]], {x: 522, top: 88, w: 224, gap: 16});
  }],
  /* 3 */ [21, 'Equal steps', (g, s) => {
    const k = go(s, 5, 7); EIGHT.forEach((c, i) => { const ok = !single(c, 3).length; g.fade(ok ? 1 : 1 - .85 * k, () => g.disc(34 + (i % 32) * 11.2, 92 + Math.floor(i / 32) * 13, ok && k > .5 ? 6.5 : 4, ok && k > .5 ? C.gold : C.sky, ok && k > .5 ? C.brown : C.blue, 1.4)); }); LEFT.forEach((c, i) => row(g, c, 40 + (i % 2) * 190, 236 + Math.floor(i / 2) * 46, 20.5, {names: 0, k: () => go(s, 8 + i * .4, 8.5 + i * .4)}));
    g.say(on(s, .3), 320, 36, 'All colourings of eight numbers', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Each number has two choices. So there are $2^8=256$ colourings.', {tone: 'blue'}], [7.5, 'Only $6$ of them have no progression of three in one colour.', {tone: 'gold'}], [13.5, 'Now add the number $9$. What happens?', {tone: 'green'}]], {x: 522, top: 88, w: 224, gap: 16});
  }],
  /* 4 */ [23, 'Equal steps', (g, s) => {
    const t = s < 9 ? s - 1.5 : s - 9, v = s < 9 ? 1 : 0; LEFT.forEach((c, i) => { const y = 98 + i * 47, x = 40, z = 36, f = [...c, v], r = single(f, 3).find(q => q[2] === 8); row(g, c, x, y, z, {names: 0}); g.fade(go(t, .4, .8), () => g.disc(x + 8 * z, y, z * .42, ink(v), '#fff', 2)); g.fade(go(t, 1.4 + i * .5, 1.8 + i * .5), () => { r.forEach(q => g.disc(x + q * z, y, z * .48, null, C.gold, 5)); g.cross(368, y, 9, C.red, 4.5); }); }); g.text(328, 370, '9', 19, C.soft);
    g.say(on(s, .3), 320, 36, 'The ninth number always spoils it.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Take the six good colourings. Colour the $9$ red: each time a red progression appears.', {tone: 'red'}], [9, 'Colour it blue: the same trouble!', {tone: 'blue'}], [14.5, 'So with $9$ numbers nobody can escape.', {tone: 'green'}], [18.5, 'We write $W(2,3)=9$.', {tone: 'gold'}]], {x: 522, top: 80, w: 224, gap: 14});
  }],
  /* 5 */ [24, 'Where it comes from', (g, s) => {
    const w = s < 9.5 ? 0 : s < 14 ? 1 : s < 19 ? 2 : 3; years(g, on(s, .2), ['1927', '1970s', '2008', '2026'], w); [...KNOWN, [7, '?']].forEach(([k, v], i) => { const t = [2, 10, 10.6, 14.5, 19.3][i]; g.fade(go(s, t, t + .5), () => { const x = 56 + i * 74, q = v === '?'; g.box(x - 33, 134, 66, 96, q ? C.blush : i === 3 ? C.gold : C.mint, q ? C.red : i === 3 ? C.brown : C.teal, 7, 2.5); g.text(x, 162, 'k = ' + k, 18, C.soft); g.text(x, 202, v, q ? 28 : 23, q ? C.red : C.ink); }); }); g.fade(go(s, 2, 2.5), () => g.text(204, 104, 'progression of length k, two colours', 18, C.soft));
    g.say(on(s, .3), 320, 36, 'A theorem from 1927', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, '1927: **B. L. van der Waerden** proves a guess of the Dutch mathematician **Baudet**: enough numbers always force it.', {tone: 'blue'}], [9.5, 'By 1979 the values $35$ and $178$ are known.', {tone: 'green'}], [14, '2008: **Michal Kouril** and **Jerome Paul** find $1132$.', {tone: 'gold'}], [19, 'For $k=7$ it is still open.', {tone: 'red'}]], {x: 512, top: 72, w: 240, gap: 10, bottom: 374});
  }],
  /* 6 */ [21, 'Where it comes from', (g, s) => {
    const at = i => [48 + (i % 9) * 39, 132 + Math.floor(i / 9) * 62]; THREE.forEach((v, i) => g.fade(go(s, 1.4 + i * .1, 1.8 + i * .1), () => { const [x, y] = at(i); g.disc(x, y, 17, ink(v), '#fff', 2); g.text(x, y + 1, i + 1, 17.5, v === 2 ? C.ink : '#fff'); })); g.fade(go(s, 9, 9.5), () => { const [x, y] = at(26); g.disc(x, y, 17, C.paper, C.red, 3); g.text(x, y + 1, 27, 17.5, C.red); });
    g.say(on(s, .3), 320, 36, 'You can also use more colours.', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'With three colours, $26$ numbers can escape. Here is one way.', {tone: 'blue'}], [9, 'With $27$ numbers it is over: $W(3,3)=27$.', {tone: 'red'}], [13.5, 'In $W(r,k)$ the first number $r$ counts the **colours**, and $k$ is the **length** of the progression.', {tone: 'gold'}]], {x: 522, top: 84, w: 228, gap: 16});
  }],
  /* 7 */ [21, 'Why there is no escape', (g, s) => {
    const k = go(s, 12, 12.5); BLOCKS.forEach((b, i) => { const x = 42 + (i % 3) * 124, y = 92 + Math.floor(i / 3) * 27.5, hit = TWIN.includes(i); g.fade(go(s, 1.4 + i * .1, 1.8 + i * .1) * (hit ? 1 : 1 - .65 * k), () => row(g, b, x, y, 20, {names: 0, r: .43})); if (hit) g.fade(k, () => g.box(x - 13, y - 13, 106, 26, null, C.brown, 8, 3.5)); });
    g.say(on(s, .3), 320, 36, 'Cut the numbers into blocks of five.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'A block of $5$ can be coloured in $2^5=32$ ways.', {tone: 'blue'}], [6.5, 'Now take $33$ blocks. That is one more than the number of ways.', {tone: 'gold'}], [12, 'So two blocks must look **exactly the same**!', {tone: 'green'}], [16.5, 'This idea is called the **pigeonhole principle**.', {tone: ''}]], {x: 522, top: 78, w: 226, gap: 13});
  }],
  /* 8 */ [25, 'Why there is no escape', (g, s) => {
    const X = i => 32 + (i % 5) * 22 + Math.floor(i / 5) * 128, y = 222, v = s < 9 ? null : s < 15 ? 1 : s < 20 ? 0 : Math.floor(s / 1.2) % 2; span(3).forEach(b => { g.box(X(b * 5) - 15, y - 17, 118, 34, null, b < 2 ? C.brown : C.line, 9, 2.5); span(5).forEach(i => { const t = b === 2 && i === 2, col = b < 2 ? PATTERN[i] : t ? v : null; g.disc(X(b * 5 + i), y, 9.5, col === null ? t ? C.gold : C.paper : ink(col), t ? C.ink : col === null ? C.line : '#fff', t ? 3 : 1.5); }); }); g.fade(go(s, 1.6, 2), () => { g.text(X(2), 266, 'block', 18, C.soft); g.text(X(7), 266, 'same block', 18, C.soft); g.text(X(12), 266, 'one jump on', 18, C.soft); });
    const way = (W, colour, up, t) => W.slice(1).forEach((q, i) => g.hop([X(W[i]), y - up * 18], [X(q), y - up * 18], up * 52, go(s, t + i * .7, t + .7 + i * .7), colour, 4.5)); if (v === 1 || s > 20) g.fade(v === 1 ? 1 : .2, () => way(REDWAY, C.red, 1, 9.5)); if (s > 15) g.fade(v === 0 ? 1 : .2, () => way(BLUEWAY, C.blue, 1, 15.5));
    g.say(on(s, .3), 320, 36, 'The trap closes on the gold number.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Two equal blocks. Jump the same distance once more. Say in each the first two are red and the third is blue.', {tone: ''}], [9, 'Gold becomes red? Three red ones with equal steps!', {tone: 'red'}], [15, 'Gold becomes blue? Three blue ones!', {tone: 'blue'}], [20, 'This needs at most $65$ blocks: $325$ numbers. Safe, but far above $9$.', {tone: 'gold'}]], {x: 520, top: 68, w: 236, gap: 10});
  }],
  /* 9 */ [23, 'The question', (g, s) => {
    g.say(on(s, .3), 320, 42, 'What we want to know', {tone: 'big', size: 23, w: 600});
    g.say(on(s, 1.6), 320, 116, '$W(r,k)$: the smallest $N$ so that every colouring of $1,2,\\dots,N$ with $r$ colours has $k$ numbers of one colour with equal steps.', {tone: 'blue', size: 19.5, w: 594});
    g.say(on(s, 10), 320, 212, 'What is $W(2,7)$?', {tone: 'gold', size: 22, w: 400});
    g.say(on(s, 13.5), 320, 286, 'And what is $W(r,k)$ for all other $r$ and $k$?', {tone: '', size: 20, w: 590});
    g.say(on(s, 18), 320, 360, 'Both are **open**.', {tone: 'red', size: 20, w: 400});
  }],
  /* 10 */ [25, 'What we know about seven', (g, s) => {
    const p = SMALL[0], S = squares(p), n = s < 7 ? 11 : 34; TINY.slice(0, n).forEach((v, i) => { const x = 36 + (i % 11) * 33.4, y = 118 + Math.floor(i / 11) * 62, t = i < 11 ? 1.4 + i * .3 : 7.4 + (i - 11) * .12; g.fade(go(s, t, t + .4), () => { g.disc(x, y, 14.5, i % p ? ink(v) : C.paper, i % p ? '#fff' : ink(v), i % p ? 2 : 4); g.text(x, y + 1, i, 17, i % p ? '#fff' : C.ink); }); }); if (s > 3 && s < 7) g.text(206, 176, 'red: ' + S.join(', '), 20, C.red);
    g.say(on(s, .3), 320, 36, 'Good colourings from square numbers', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Divide the squares $1,4,9,16,25$ by $11$. The remainders are $1,4,9,5,3$. Colour these red.', {tone: 'red'}], [7.4, 'Repeat the pattern three times. Only the multiples of $11$ (rings) take turns.', {tone: 'blue'}], [14, 'These $34$ numbers have no progression of **four** in one colour.', {tone: 'green'}], [20, 'And $W(2,4)=35$. A perfect fit!', {tone: 'gold'}]], {x: 522, top: 70, w: 230, gap: 11});
  }],
  /* 11 */ [24, 'What we know about seven', (g, s) => {
    const [p] = BIG, w = 352 / p, n = Math.floor(BIG[1] * go(s, 2, 8)); span(6).forEach(r => { const y = 96 + r * 38, to = Math.min(p, n - r * p); if (to > 0) { g.box(30, y, to * w, 26, C.blue, null, 0); span(to).forEach(i => { if (LONG[r * p + i]) g.box(30 + i * w, y, w + .15, 26, C.red, null, 0); }); } }); g.text(206, 346, thin(n) + ' numbers', 24, C.deep);
    g.say(on(s, .3), 320, 36, 'The same recipe with the prime $617$', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Now use remainders after division by $617$. Repeat six times.', {tone: 'blue'}], [8, 'One stripe is one number. These $3703$ numbers have no progression of seven in one colour!', {tone: 'green'}], [14.5, '**John Rabung** published this bound in 1979: $W(2,7)\\ge3704$.', {tone: 'gold'}], [20, 'Is it the exact value? Nobody knows.', {tone: 'red'}]], {x: 520, top: 74, w: 230, gap: 12});
  }],
  /* 12 */ [23, 'What we know about seven', (g, s) => {
    g.say(on(s, 1.6), 206, 136, '$2^{2^{2^{2^{2^{16}}}}}$', {size: 40, w: 300, tone: 'bare'}); [[7.5, '2¹⁶ = 65 536', C.mint, C.teal], [10.5, '2 to this power: ' + thin(TOWER[2]) + ' digits', C.gold, C.brown], [14, 'and then three times more!', C.blush, C.red]].forEach(([t, w, f, e], i) => g.fade(go(s, t, t + .5), () => { g.box(56, 228 + i * 48, 300, 38, f, e, 7, 2.2); g.text(206, 248 + i * 48, w, 20, C.ink); }));
    g.say(on(s, .3), 320, 36, 'From above: a tower of powers', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'In 2001 **Timothy Gowers** proved a limit for all $k$. For $W(2,7)$ it is this number.', {tone: 'blue'}], [7.5, 'Read it from the top. Every floor is the power of the floor below.', {tone: 'gold'}], [14, 'You could never write this number down.', {tone: 'red'}], [18.5, 'The answer is somewhere between $3704$ and this tower.', {tone: 'green'}]], {x: 522, top: 76, w: 228, gap: 12});
  }],
  /* 13 */ [22, 'Why it is hard', (g, s) => {
    g.fade(go(s, 1.2, 1.7), () => { g.text(70, 104, 'k', 21, C.soft); g.text(190, 104, 'k · 2ᵏ⁻¹', 21, C.brown); g.text(320, 104, 'W(2, k)', 21, C.deep); g.line([[36, 124], [384, 124]], C.line, 2.5); }); LOWER.forEach(([k, v], i) => g.fade(go(s, 2 + i, 2.5 + i), () => { const y = 156 + i * 52, last = i === 3; g.text(70, y, k, 23, C.ink); g.text(190, y, v, 23, C.brown); g.text(320, y, last ? '≥ 3704' : KNOWN.find(q => q[0] === k)[1], 23, last ? C.red : C.deep); }));
    g.say(on(s, .3), 320, 36, 'How fast do the numbers grow?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, '1968: **Elwyn Berlekamp** finds a growing lower limit, but only if $k-1$ is prime.', {tone: 'blue'}], [8, 'August 2026: a **preprint** by Campos, Fox and Schildkraut gives about $k\\,2^{k-1}$ for every large $k$.', {tone: 'gold'}], [16, 'The true growth is unknown. The gap to the tower is gigantic.', {tone: 'red'}]], {x: 520, top: 76, w: 234, gap: 13});
  }],
  /* 14 */ [22, 'Why it is hard', (g, s) => {
    const k = Math.floor(8 * go(s, 1.6, 6) + .001); span(k).forEach(r => span(26).forEach(i => g.text(40 + i * 13.2, 134 + r * 25, WAYS[r * 26 + i], 19, C.brown))); g.fade(go(s, 1, 1.5), () => g.text(34, 94, '2 × 2 × 2 × … (3704 times) =', 20, C.ink, 'left')); g.fade(go(s, 6, 6.5), () => g.text(206, 346, '… and many more digits', 19, C.soft));
    g.say(on(s, .3), 320, 36, 'Why not try all colourings?', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'For $3704$ numbers the count of colourings has $1116$ digits.', {tone: 'blue'}], [7, 'For $W(2,6)$ clever tricks were enough. Still, over $200$ processors were used, for about $253$ days.', {tone: 'gold'}], [15.5, 'For $W(2,7)$ the same search would be far too big.', {tone: 'red'}]], {x: 522, top: 82, w: 228, gap: 15});
  }],
  /* 15 */ [19, 'Why it is hard', (g, s) => {
    const i = Math.floor(s / 1.1) % 12, r = TWELVE[i]; row(g, GOOD, 46, 216, 46); jumps(g, r, 46, 216, 46, 1, C.brown); r.forEach(j => g.disc(46 + j * 46, 216, 22, null, C.gold, 4.5)); g.text(207, 290, 'no progression of three in one colour', 19, C.soft);
    g.say(on(s, .3), 320, 36, 'The problem in one picture', {tone: 'big', size: 22, w: 610});
    g.stack(s, [[1.4, 'Colour the numbers. Avoid progressions in one colour.', {tone: ''}], [5, 'Escape ends at $9$, $35$, $178$, $1132$ for $k=3,4,5,6$.', {tone: 'green'}], [9, '$W(2,7)\\ge3704$', {tone: 'gold'}], [12, 'The exact value is open.', {tone: 'red'}]], {x: 520, top: 86, w: 226, gap: 15});
  }]
]};
});
