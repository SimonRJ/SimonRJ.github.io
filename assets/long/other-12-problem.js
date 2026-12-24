longFilms.add('other-12-problem', K => {
const {span, sum, C, go, mix, on, card, years, spot, HUES} = K;
/* ---- squares in lists with equal steps ---- */
const square = v => v >= 0 && Number.isInteger(Math.sqrt(v)), list = (a, q, n) => span(n).map(j => a + q * j), count = (a, q, n) => list(a, q, n).filter(square).length, climb = (a, q, n) => { let c = 0; return list(a, q, n).map(v => c += square(v)); };
const JUMP = list(1, 24, 6), ROWS = [[1, 1], [4, 3], [1, 24]], LONG = 60, A = climb(1, 1, LONG), B = climb(1, 24, LONG), SHARE = [10, 100, 1000, 10000].map(n => [n, count(1, 24, n)]), UPS = climb(1, 24, 60).map((v, i, c) => i && v > c[i - 1] ? i + 1 : 0).filter(n => n > 6 && n < 53);
const roots = (a, q) => span(q).filter(x => x * x % q === a % q), CLOCK = roots(1, 24), CLOCKS = [5, 24, 120, 840].map(q => [q, roots(1, q).length]), PAST = [2 / 3, 3 / 5, 1 / 2].map(e => Math.round(1e6 ** e));
/* ---- drawing ---- */
const G = [C.gold, C.brown], DRY = [C.paper, C.line], thin = n => String(n).replace(/\B(?=(\d{3})+$)/g, ' '), tile = (g, x, y, z, v, lit, size = z * .38) => card(g, x, y, z, v, ...(lit ? G : DRY), C.ink, size);
const X0 = 58, Y0 = 356, X = n => X0 + n * 5.2, Y = v => Y0 - v * 20, stairs = (g, c, k, colour) => { const n = Math.floor(c.length * k), p = []; c.slice(0, n).forEach((v, i) => p.push([X(i + 1), Y(v)], [X(i + 2), Y(v)])); if (n) g.line(p, colour, 5); }, axes = (g, k = 1) => g.fade(k, () => { g.arrow([X0, Y0 + 6], [X0, 84], C.line, 3); g.arrow([X0 - 6, Y0], [X(LONG) + 26, Y0], C.line, 3); g.text(X(30), Y0 + 20, 'length of the list, N', 17, C.soft, 'center', 500); g.text(X0 - 26, 92, 'Q', 19, C.soft); }), curve = (g, c, k, colour, w = 4) => g.grow(span(61).map(i => i * LONG / 60).filter(n => c * Math.sqrt(n) < 13.6).map(n => [X(n), Y(c * Math.sqrt(n))]), k, colour, w);
const YEARS = ['1960', '1992', '2002', '2026'];
return {name: 'Squares in equal steps: the problem', poster: 139, logic: {square, count, JUMP, ROWS, SHARE, UPS, CLOCK, CLOCKS, PAST, A, B}, scenes: [
  /* 1 */ [19, 'Squares in equal steps', (g, s) => {
    const z = 37, x = 40, y = 92; span(50).forEach(i => { const v = i + 1, lit = square(v) && s > 1.4 + v * .06; tile(g, x + (i % 10 + .5) * z, y + (Math.floor(i / 10) + .5) * z, z - 3, v, lit, 15.5); });
    g.say(on(s, .3), 320, 38, 'Square numbers: $1, 4, 9, 16, 25, \\dots$', {w: 600, size: 21, tone: 'bare'});
    [[1, 1], [2, 4], [3, 9], [4, 16]].forEach(([n, v], i) => g.fade(go(s, 5 + i * .5, 5.4 + i * .5), () => { const X = 74 + i * 88; span(v).forEach(q => g.box(X + (q % n) * 13 - n * 6.5, 398 - n * 13 + Math.floor(q / n) * 13, 12, 12, C.gold, C.brown, 1.5, 1)); }));
    g.stack(s, [[2, 'They come from square patterns of tiles.'], [8, 'The gaps between them keep growing: $3, 5, 7, 9, 11, \\dots$', {tone: 'blue'}], [13, 'So in a long list $1,2,3,\\dots$ squares get **rare**.', {tone: 'gold'}]], {x: 528, top: 92, w: 204, gap: 14});
  }],
  /* 2 */ [20, 'Squares in equal steps', (g, s) => {
    JUMP.forEach((v, i) => { const x = 62 + i * 102; g.fade(go(s, 1 + i * .7, 1.4 + i * .7), () => { if (i) { g.hop([x - 96, 128], [x - 8, 128], 14, 1, C.rust, 3); g.text(x - 51, 90, '+24', 18, C.rust); } tile(g, x, 172, 76, v, square(v) && s > 7, 27); }); if (square(v)) g.fade(go(s, 7.4, 8), () => g.text(x, 230, Math.sqrt(v) + '²', 24, C.brown)); });
    g.say(on(s, .3), 320, 38, 'Now start at 1 and take equal steps of 24.', {w: 600, size: 20.5, tone: 'bare'});
    g.say(on(s, 5.4), 320, 292, 'A list with equal steps is an **arithmetic progression**: $\\ a,\\ a+q,\\ a+2q,\\ \\dots$', {w: 570, tone: 'blue', size: 19}); g.say(on(s, 9.6), 170, 366, 'It starts at $a$. Its step is $q$. Here $a=1$ and $q=24$.', {w: 280}); g.say(on(s, 13.4), 470, 366, 'Four of these six numbers are squares!', {w: 270, tone: 'gold'});
  }],
  /* 3 */ [21, 'Squares in equal steps', (g, s) => {
    ROWS.forEach(([a, q], r) => { const y = 108 + r * 72, t = 3.5 + r * 3; list(a, q, 6).forEach((v, i) => g.fade(go(s, t + i * .15, t + .4 + i * .15), () => tile(g, 48 + i * 57, y, 52, v, square(v), 20))); g.say(on(s, t + 1.2), 490, y, '$Q(6;' + q + ',' + a + ')=' + count(a, q, 6) + '$', {w: 240, size: 20.5, tone: r === 2 ? 'gold' : ''}); });
    g.say(on(s, .3), 320, 38, 'Let $Q(N;q,a)$ count the squares in such a list.', {w: 610, size: 20.5, tone: 'bare'});
    g.say(on(s, 1.6), 320, 318, '$N$: how many numbers $\\qquad q$: the step $\\qquad a$: the first number', {w: 590, size: 19, tone: 'blue'}); g.say(on(s, 14), 320, 386, 'For lists of the same length, the best choice of $a$ and $q$ sets the **record** $Q(N)$.', {w: 580, tone: 'green'});
  }],
  /* 4 */ [19, 'Squares in equal steps', (g, s) => {
    list(1, 24, 4).forEach((v, i) => g.fade(go(s, 1 + i * .8, 1.4 + i * .8), () => { tile(g, 118 + i * 132, 150, 94, v, square(v), 32); if (i === 3) g.fade(go(s, 4.4, 4.8), () => g.cross(118 + i * 132, 222, 11)); else g.tick(118 + i * 132, 222, 11); }));
    g.say(on(s, .3), 320, 38, 'Could every number in the list be a square?', {w: 600, size: 20.5, tone: 'bare'});
    g.say(on(s, 2.4), 180, 298, 'Three squares in a row are possible: $1, 25, 49$.', {w: 290, tone: 'green'}); g.say(on(s, 6), 486, 298, 'Four in a row never happen. **Pierre de Fermat** already knew that.', {w: 270, tone: 'red'});
    g.say(on(s, 11.4), 320, 386, 'So a list must have gaps. But how many squares can it hold in the long run?', {w: 580, tone: 'gold', size: 19});
  }],
  /* 5 */ [23, 'Where it comes from', (g, s) => {
    years(g, on(s, .2), YEARS, 0); const wave = (f, y, h, c, k, w = 3) => g.grow(span(181).map(i => [34 + i * 1.86, y - h * f(i / 180 * 2 * Math.PI)]), k, c, w); [1, 2, 3].forEach((n, i) => { wave(t => Math.cos(n * n * t), 104 + i * 58, 20, HUES[[0, 2, 3][i]][1], go(s, 1.2 + i * .8, 2.4 + i * .8)); g.fade(go(s, 1.2 + i * .8, 1.8 + i * .8), () => g.text(392, 104 + i * 58, 'cos ' + (n * n > 1 ? n * n : '') + 't', 17, C.soft)); }); wave(t => sum([1, 2, 3].map(n => Math.cos(n * n * t))), 306, 17, C.rust, go(s, 5, 7), 4); g.fade(go(s, 5, 5.6), () => g.text(392, 306, 'sum', 17, C.brown));
    g.say(on(s, .3), 320, 36, 'In 1960 **Walter Rudin** studied sums of waves.', {w: 600, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'Here the waves have the speeds $1, 4, 9$: the **squares**.'], [7, 'Lists of speeds with equal steps are special for such sums.', {tone: 'blue'}], [12, 'So Rudin asked how many squares can lie in **one** list with equal steps.', {tone: 'gold'}]], {x: 534, top: 72, w: 192, gap: 12, bottom: 374});
  }],
  /* 6 */ [20, 'Where it comes from', (g, s) => {
    SHARE.forEach(([n, c], i) => g.fade(go(s, 1.4 + i * 1.2, 1.8 + i * 1.2), () => { const y = 100 + i * 52, w = 276 * go(s, 1.6 + i * 1.2, 2.4 + i * 1.2); g.text(104, y, 'N = ' + thin(n), 18, C.ink, 'right'); g.box(116, y - 16, w, 32, C.paper, C.line, 4); g.box(116, y - 16, w * c / n, 32, C.gold, C.brown, 4); g.text(w + 126, y, (100 * c / n).toFixed(1) + ' %', 18, C.brown, 'left'); }));
    g.say(on(s, .3), 320, 38, 'Longer lists have a smaller share of squares.', {w: 600, size: 20.5, tone: 'bare'}); g.text(250, 300, 'the lists 1, 25, 49, 73, …', 17, C.soft, 'center', 500);
    g.say(on(s, 6.4), 562, 178, 'Paul Erdős guessed: in **every** such list the share sinks to 0.', {w: 146, size: 17.5, tone: 'blue'}); g.say(on(s, 11), 320, 344, 'In the 1970s **Endre Szemerédi** proved it.', {w: 560, tone: 'green', size: 19}); g.say(on(s, 14.4), 320, 396, 'Rudin’s question is sharper: exactly **how fast** does it sink?', {w: 580, size: 19, tone: 'gold'});
  }],
  /* 7 */ [21, 'How fast?', (g, s) => {
    axes(g, on(s, .3)); stairs(g, A, go(s, 1.4, 4.4), C.teal); stairs(g, B, go(s, 6, 9), C.rust); g.fade(go(s, 4, 4.5), () => g.text(X(55), Y(A.at(-1)) + 30, 'step 1', 19, C.deep)); g.fade(go(s, 8.6, 9.1), () => g.text(X(28), Y(11), 'step 24', 19, C.brown));
    curve(g, 1, go(s, 11, 13), C.blue, 3); curve(g, 1.633, go(s, 12, 14), C.blue, 3);
    g.say(on(s, .3), 320, 36, 'Count the squares while the list grows.', {w: 600, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'The list $1,2,3,\\dots$ climbs one stair at each square.'], [6, 'The list $1,25,49,\\dots$ climbs faster: ' + B.at(-1) + ' against ' + A.at(-1) + '.', {tone: 'gold'}], [11, 'Both stairs follow a curve like $\\sqrt N$, the **square root** of $N$.', {tone: 'blue'}]], {x: 520, top: 80, w: 216, gap: 14});
  }],
  /* 8 */ [21, 'How fast?', (g, s) => {
    const V = [5, 7, 11, 13, 17]; V.forEach((r, i) => g.fade(go(s, 2 + i * .9, 2.5 + i * .9), () => { const y = 88 + i * 46; g.text(60, y, r + '²', 24, C.brown); g.text(112, y, '=', 22, C.soft); g.text(166, y, r * r, 24, C.ink); g.text(220, y, '=', 22, C.soft); g.text(306, y, '24 · ' + (r * r - 1) / 24 + ' + 1', 23, C.deep); }));
    g.say(on(s, .3), 320, 36, 'Why is the step 24 so good?', {w: 600, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'Take any number that 2 and 3 don’t divide. Square it.'], [6.6, 'You always get a multiple of 24, plus 1.', {tone: 'gold'}], [10.6, 'So all these squares land in **one** list: $24j+1$.', {tone: 'green'}]], {x: 512, top: 72, w: 236, gap: 14});
    g.say(on(s, 14.4), 320, 366, 'One third of all numbers have this property. That is a lot of squares for one list.', {w: 580, size: 19, tone: 'blue'});
  }],
  /* 9 */ [19, 'How fast?', (g, s) => {
    UPS.forEach((n, i) => { const x = 58 + i * 75; g.fade(go(s, 2 + i * .4, 2.4 + i * .4), () => { tile(g, x, 112, 60, n, true, 23); g.arrow([x, 146], [x, 172], C.line, 3); g.text(x, 194, count(1, 24, n), 26, C.deep); }); }); g.text(320, 224, 'at these lengths N the list 1, 25, 49, … gains one more square', 17, C.soft, 'center', 500);
    g.say(on(s, .3), 320, 40, 'Is the list $1,25,49,\\dots$ always the record holder?', {w: 610, size: 20.5, tone: 'bare'});
    g.say(on(s, 5.6), 320, 280, 'Enrique González-Jiménez and Xavier Xarles proved it for every length from 6 to 52.', {w: 580, tone: 'green'}); g.say(on(s, 11), 320, 360, 'For longer lists nobody knows. Rudin’s main question asks for less: only the **size** of the record, not its holder.', {w: 590, tone: 'gold'});
  }],
  /* 10 */ [23, 'The question', (g, s) => {
    g.say(on(s, .3), 320, 40, '**Rudin’s conjecture** (1960)', {tone: 'big', size: 24, w: 560});
    g.say(on(s, 1.4), 320, 94, 'There is one fixed number $C$ so that always', {w: 600, size: 19.5, tone: 'bare'});
    g.say(on(s, 3.6), 320, 158, '$Q(N;q,a)\\ \\le\\ C\\,\\sqrt N$', {w: 420, size: 28, tone: 'green'});
    g.say(on(s, 6.4), 136, 266, 'the number of squares in the list', {w: 220, to: [250, 194], bend: 10, tone: 'blue'}); g.say(on(s, 9.4), 498, 266, 'a constant times the square root of the length', {w: 240, to: [400, 194], bend: -10, tone: 'gold'});
    g.say(on(s, 13.4), 320, 356, 'The same $C$ must work for **every** length $N\\ge1$, every start $a$ and every step $q\\ne0$.', {w: 570, size: 19}); g.say(on(s, 19), 320, 411, 'Even for steps with a million digits.', {w: 500, size: 18.5, tone: 'bare'});
  }],
  /* 11 */ [20, 'The question', (g, s) => {
    axes(g); stairs(g, A, 1, C.teal); stairs(g, B, 1, C.rust); const c = s < 6.5 ? 1 : mix(1, 1.86, go(s, 7, 9.5)); curve(g, c, go(s, 1.6, 3.2), C.plum, 5); g.fade(go(s, 3, 3.5), () => g.text(X(17), Y(12), 'C = ' + c.toFixed(2), 22, C.plum));
    g.say(on(s, .3), 320, 36, 'Picture it as a roof over all the stairs.', {w: 600, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'With $C=1$ the roof $C\\sqrt N$ is too low for the step 24.', {tone: 'red'}], [7, 'With a bigger $C$ it covers both lists.', {tone: 'green'}], [11, 'But there are endlessly many lists. Can **one** roof cover them all?', {tone: 'gold'}]], {x: 520, top: 80, w: 216, gap: 14});
  }],
  /* 12 */ [18, 'The question', (g, s) => {
    g.say(on(s, .3), 320, 38, 'Two small remarks before we go on', {w: 600, size: 20.5, tone: 'bare'});
    span(100).forEach(i => g.fade(go(s, 1 + i * .015, 1.4 + i * .015), () => g.box(62 + i % 10 * 20, 80 + Math.floor(i / 10) * 20, 18, 18, square(i + 1) ? C.gold : C.paper, square(i + 1) ? C.brown : C.line, 3, 1.2))); g.text(162, 298, '1 to 100', 18, C.soft);
    g.say(on(s, 2.6), 162, 362, 'Here $\\sqrt{100}=10$ squares appear. So nothing smaller than $\\sqrt N$ can work.', {w: 290, tone: 'blue'});
    span(6).forEach(i => g.fade(go(s, 8 + i * .2, 8.4 + i * .2), () => tile(g, 394 + (i % 3) * 78, 122 + Math.floor(i / 3) * 78, 68, 9, true, 27))); g.fade(go(s, 9, 9.5), () => g.text(472, 252, 'step 0', 18, C.soft)); g.say(on(s, 9.4), 472, 350, 'The step 0 is not allowed. Otherwise the list $9,9,9,\\dots$ would hold only squares.', {w: 280, tone: 'red'});
  }],
  /* 13 */ [23, 'Why it is hard', (g, s) => {
    const cx = 150, cy = 206, r = 108; g.disc(cx, cy, r, null, C.line, 3); span(24).forEach(h => { const lit = CLOCK.includes(h), k = lit ? go(s, 2.4 + CLOCK.indexOf(h) * .25, 2.8 + CLOCK.indexOf(h) * .25) : 0, p = spot(cx, cy, r, h, 24); g.disc(...p, 13, k > .5 ? C.gold : C.paper, k > .5 ? C.brown : C.line, 2); g.text(...p, h, 13.5, C.ink); }); g.text(cx, cy - 8, 'x² = 1', 21, C.brown); g.text(cx, cy + 18, 'on this clock', 16.5, C.soft, 'center', 500);
    g.say(on(s, .3), 320, 36, 'Which $x$ can have $x^2$ in the list? Look at the remainders.', {w: 620, size: 19.5, tone: 'bare'});
    g.say(on(s, 2), 456, 100, 'Divide $x$ by 24. Only **' + CLOCK.length + '** of the 24 remainders give a square in $24j+1$.', {w: 316, tone: 'gold'});
    CLOCKS.forEach(([q, c], i) => g.fade(go(s, 7.4 + i * .8, 7.9 + i * .8), () => { const x = 336 + i * 80; g.box(x - 35, 160, 70, 84, i === 1 ? C.sand : C.mint, i === 1 ? C.rust : C.teal, 8, 2); g.text(x, 184, 'q = ' + q, 16, C.soft); g.text(x, 218, c, 27, C.deep, 'center', 700); }));
    g.say(on(s, 10.6), 456, 296, 'A step with many prime factors has **many** good remainders.', {w: 316, tone: 'blue'}); g.say(on(s, 15.4), 320, 378, 'So a huge, clever step might pack in too many squares. How can we rule out all of them at once?', {w: 590, tone: 'red'});
  }],
  /* 14 */ [22, 'Why it is hard', (g, s) => {
    const now = s < 7 ? 1 : 2; years(g, on(s, .2), YEARS, now); g.say(on(s, .3), 320, 36, 'The record for lists with a million numbers: what was proved?', {w: 620, size: 19.5, tone: 'bare'});
    [[1, '1992: Bombieri, Granville, Pintz', '$N^{2/3}$', C.gold, C.brown], [7, '2002: Bombieri, Zannier', '$N^{3/5}$', C.sky, C.blue], [12, 'Rudin’s goal', '$N^{1/2}$', C.mint, C.teal]].forEach(([t, n, f, a, b], i) => { const y = 112 + i * 76, w = 400 * PAST[i] / PAST[0] * go(s, t + .6, t + 1.8); g.fade(go(s, t, t + .5), () => { g.text(40, y - 26, n, 18, C.soft, 'left', 500); g.box(40, y - 12, w, 32, a, b, 5, 2); g.text(w + 52, y + 4, thin(PAST[i]), 20, C.ink, 'left'); }); g.say(on(s, t + .4), 586, y, f, {w: 90, size: 20}); });
    g.say(on(s, 15.6), 320, 340, 'Up to small extra factors. The last step, from $\\frac35$ down to $\\frac12$, stayed out of reach.', {w: 590, tone: 'gold'});
  }],
  /* 15 */ [19, 'Why it is hard', (g, s) => {
    g.say(on(s, .2), 320, 36, 'The problem in one picture', {tone: 'big', size: 23, w: 500});
    axes(g); stairs(g, A, go(s, .5, 1.5), C.teal); stairs(g, B, go(s, 1, 2), C.rust); curve(g, 1.86, go(s, 3, 4.6), C.plum, 5);
    g.stack(s, [[1.6, 'Lists with equal steps', {tone: ''}], [3.4, 'Count their squares.'], [5.6, 'Is there one roof $C\\sqrt N$ over **all** lists?', {tone: 'gold'}], [10, 'In 2026 a proof appeared. It goes through a famous rule about primes. **The next film shows it.**', {tone: 'green'}]], {x: 520, top: 76, w: 216, gap: 12});
  }]
]};
});
