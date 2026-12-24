longFilms.add('opac-001-problem', K => {
const {mod, minus, span, sum, partitions, C, go, mix, on, spot, centred, shape, card, chip, bars, years, HUES} = K;
const rank = p => p[0] - p.length, hour = (p, m = 5) => mod(rank(p), m), NINE = partitions(9), FOUR = partitions(4);
const plain = p => p.join('+'), P = span(25).map(n => partitions(n).length), YEARS = ['1919', '1944', '1954', '2019'];
// One circle at size 9 and the circle at size 5, both from the rule in the paper that answers the question.
const RING = [[7, 2], [8, 1], [6, 1, 1, 1], [3, 2, 2, 1, 1], [4, 2, 1, 1, 1]], SEVEN = [[3, 1, 1], [3, 2], [4, 1], [1, 1, 1, 1, 1], [5], [2, 1, 1, 1], [2, 2, 1]];
function dial(g, cx, cy, r, m, hand, lit = () => 0, size = 17) {
  g.disc(cx, cy, r, C.paper, C.line, 2.4); if (hand !== null) { g.line([[cx, cy], spot(cx, cy, r - size * 1.5, hand, m)], C.rust, size / 4); g.disc(cx, cy, size / 4, C.deep); }
  span(m).forEach(h => { const l = lit(h); g.disc(...spot(cx, cy, r, h, m), size, l ? C.deep : C.paper, l ? C.deep : C.line); g.text(...spot(cx, cy, r, h, m), h, size * 1.05, l ? '#fff' : C.ink); });
}
const grid = k => [50 + k % 10 * 60, 104 + Math.floor(k / 10) * 82], CORNER = [[320, 48], [556, 152], [478, 352], [162, 352], [84, 152]];
const home = (() => { const seen = [0, 0, 0, 0, 0]; return NINE.map(p => { const h = hour(p), n = seen[h]++; return [CORNER[h][0] + (n % 3 - 1) * 54, CORNER[h][1] + (Math.floor(n / 3) - .5) * 48]; }); })();
const wheel = (g, cx, cy, r, list, z, k = () => 1, look = () => 0) => list.forEach((p, i) => g.fade(k(i), () => centred(g, p, ...spot(cx, cy, r, i, list.length), z, look(i) ? C.gold : C.mint, look(i) ? C.brown : C.teal)));
const A0 = NINE.filter(p => hour(p) === 0), A1 = NINE.filter(p => hour(p) === 1);
const PAIRINGS = [[0, 1, 2, 3, 4, 5], [2, 0, 1, 5, 3, 4], [5, 3, 4, 0, 2, 1], [1, 4, 0, 2, 5, 3], [3, 5, 2, 4, 1, 0]];
return {name: 'Ranks on a clock: the problem', poster: 131, logic: {P, rank, hour, NINE, FOUR, RING, SEVEN, A0, A1}, scenes: [
  /* 1 */ [14, 'Splitting a number', (g, s) => {
    g.say(on(s, .3), 320, 50, 'How many ways can you split 4 into whole numbers?', {w: 520, size: 23, tone: 'big'});
    FOUR.forEach((p, i) => { const x = 82 + i * 119, k = go(s, 2 + i * 1.5, 2.6 + i * 1.5); g.fade(k, () => centred(g, p, x, 180, 25, ...HUES[s > 9.8 ? 0 : i === Math.floor((s - 2) / 1.5) ? 1 : 0])); g.say(k, x, 268, '$' + plain(p) + '$', {tone: 'bare', size: 18.5}); });
    g.say(on(s, 9.8), 320, 352, '**Five ways.** The order doesn’t matter, so $3+1$ and $1+3$ count once.', {w: 440, size: 20});
  }],
  /* 2 */ [18, 'Splitting a number', (g, s) => {
    const x = 74, y = 112, z = 42, L = [5, 3, 1]; shape(g, L, x, y, z);
    g.say(on(s, .3), 320, 50, 'Each way is called a **partition**. We draw one row of squares for each number.', {w: 470, size: 20, tone: 'bare'});
    L.forEach((v, i) => { const a = 3.2 + i * 1.7, X = x + v * z; g.glow(on(s, a, a + 1.7), x, y + i * z, v * z, z, s); g.say(on(s, a), X + [170, 130, 130][i], y + (i + .5) * z, ['$\\lambda_1=5$, the longest row', '$\\lambda_2=3$', '$\\lambda_3=1$'][i], {to: [X + 5, y + (i + .5) * z], w: 260}); });
    g.say(on(s, 9), 440, 296, 'Together: $\\lambda=(5,3,1)$', {size: 20, tone: 'green'});
    g.span(on(s, 11.5), [54, y], [54, y + 3 * z]);
    g.say(on(s, 11.5), 150, 330, 'Three rows, so its **length** is $\\ell(\\lambda)=3$', {w: 220, to: [54, y + 3 * z + 8], bend: 14});
    g.say(on(s, 14), 440, 352, '$\\lambda\\vdash 9$ says it is a partition of 9', {w: 340, tone: 'blue'});
  }],
  /* 3 */ [18, 'Ramanujan’s surprise', (g, s) => {
    g.say(on(s, .3), 320, 40, 'Let $p(n)$ be the number of partitions of $n$.', {w: 560, size: 21, tone: 'bare'});
    span(15).forEach(n => g.fade(go(s, 1.6 + n * .33, 2 + n * .33), () => { const c = n % 5, x = 88 + c * 116, y = 122 + Math.floor(n / 5) * 86, last = c === 4 && s > 8.5; g.box(x - 50, y - 34, 100, 68, last ? C.gold : C.mint, last ? C.brown : C.line, 9, 1.8); g.text(x, y - 19, 'n = ' + n, 15, last ? C.ink : C.soft, 'center', 500); g.text(x, y + 9, P[n], 29); }));
    g.glow(on(s, 8.5), 498, 84, 108, 248, s); g.say(on(s, 8.5, 12.6), 330, 392, 'Look down the last column.', {to: [548, 342], bend: -14, size: 20, w: 330});
    g.say(on(s, 13), 300, 384, '$5,\\ 30$ and $135$ all divide by 5. Is that luck?', {w: 460, size: 21, tone: 'gold'});
  }],
  /* 4 */ [21, 'Ramanujan’s surprise', (g, s) => {
    years(g, on(s, .2), YEARS, 0);
    g.say(on(s, .3), 320, 42, 'It never fails. **Srinivasa Ramanujan** proved it in 1919.', {w: 560, size: 21, tone: 'bare'});
    g.say(on(s, 2.6), 320, 112, '$p(5n+4)\\equiv 0 \\pmod 5$', {size: 31, tone: 'green', w: 460});
    g.say(on(s, 4.6, 11.4), 135, 206, '$n=0,1,2,\\dots$ picks the sizes $4, 9, 14, \\dots$', {to: [222, 136], w: 215, bend: -8});
    g.say(on(s, 7.4, 11.4), 470, 206, '$\\equiv 0 \\pmod 5$ means “divides by 5 with nothing left over”', {to: [405, 136], w: 250, bend: 8, tone: 'blue'});
    g.say(on(s, 12), 320, 178, '$30 = 5\\times 6\\qquad 135=5\\times 27\\qquad 490=5\\times 98$', {tone: 'bare', w: 560, size: 20});
    g.say(on(s, 14.4), 320, 256, '$p(7n+5)\\equiv 0 \\pmod 7$', {size: 31, tone: 'green', w: 460});
    g.say(on(s, 16.4), 320, 322, 'The same thing happens with 7: $\\ p(5)=7,\\ \\ p(12)=77,\\ \\ p(19)=490$', {tone: 'bare', w: 580, size: 19});
  }],
  /* 5 */ [13, 'Ramanujan’s surprise', (g, s) => {
    NINE.forEach((p, k) => g.fade(go(s, .3 + .07 * k, .7 + .07 * k), () => centred(g, p, ...grid(k), 5.6, ...HUES[s > 8 ? (k * 7 + Math.floor(s * 2.5) * 3) % 5 : 0])));
    g.say(on(s, .3), 320, 42, 'Here are all 30 partitions of 9.', {tone: 'bare', size: 21, w: 500});
    g.say(on(s, 3.4), 320, 372, 'If 30 always splits into five equal groups, **what decides the group?** Ramanujan’s formulas don’t say.', {w: 480, size: 20, tone: 'gold'});
  }],
  /* 6 */ [20, 'Dyson’s score', (g, s) => {
    const x = 92, y = 142, z = 40; years(g, on(s, .2), YEARS, 1); shape(g, [7, 2], x, y, z);
    if (s > 4) g.fade(on(s, 4), () => shape(g, [7], x, y, z, C.gold, C.brown));
    g.say(on(s, .3), 320, 44, 'In 1944 **Freeman Dyson** gave every partition a score, its **rank**.', {w: 590, size: 20.5, tone: 'bare'});
    g.span(on(s, 4), [x, y - 14], [x + 7 * z, y - 14]); g.say(on(s, 4), 490, 118, 'longest row\n$\\lambda_1=7$', {to: [x + 7 * z + 8, y - 12], w: 160, tone: 'gold'});
    g.span(on(s, 7.2), [x - 18, y], [x - 18, y + 2 * z]); g.say(on(s, 7.2), 118, 292, 'number of rows\n$\\ell(\\lambda)=2$', {to: [x - 18, y + 2 * z + 8], w: 170, tone: 'blue'});
    g.say(on(s, 10.6), 424, 226, '$\\operatorname{rank}(\\lambda)=\\lambda_1-\\ell(\\lambda)$', {size: 25, tone: 'green', w: 340});
    g.say(on(s, 14), 424, 292, '$=7-2=5$', {size: 27, tone: 'big'});
    g.say(on(s, 16), 424, 338, 'Wide shapes score high. Tall shapes score low.', {tone: 'bare', w: 380, size: 17.5});
  }],
  /* 7 */ [20, 'Dyson’s score', (g, s) => {
    const T = [2, 2, 2, 1, 1, 1], turn = -4 * go(s, 9.6, 13.2); shape(g, T, 74, 96, 34);
    g.say(on(s, .3), 320, 40, 'This tall shape has a rank below zero.', {tone: 'bare', size: 21, w: 500});
    g.say(on(s, 2.2), 246, 180, '$2-6=-4$', {size: 24, tone: 'green'});
    g.fade(on(s, 5), () => dial(g, 460, 212, 98, 5, turn, h => s > 13.2 && h === 1, 21));
    g.say(on(s, 5, 9.2), 300, 366, 'Put the rank on a clock with five hours, numbered 0 to 4.', {to: [388, 296], w: 270, bend: 12});
    g.say(on(s, 9.6, 13.8), 300, 366, 'Going back 4 hours from 0 lands on 1.', {w: 300, tone: 'gold', to: [372, 262], bend: 12});
    g.halo(on(s, 13.4), ...spot(460, 212, 98, 1, 5), 23, s);
    g.say(on(s, 14.2), 250, 344, '$-4\\equiv 1 \\pmod 5$', {size: 27, tone: 'green', w: 300});
    g.say(on(s, 15.6), 268, 392, 'Numbers 5 apart share an hour.', {tone: 'bare', w: 340});
  }],
  /* 8 */ [19, 'Dyson’s score', (g, s) => {
    const fly = go(s, 2.4, 5.4), hot = s > 6.4 && s < 13.9 ? Math.floor((s - 6.4) / 1.5) : -1;
    g.fade(on(s, 3.4), () => dial(g, 320, 212, 56, 5, hot >= 0 ? hot : 0, h => h === hot, 16));
    NINE.forEach((p, k) => centred(g, p, mix(grid(k)[0], home[k][0], fly), mix(grid(k)[1], home[k][1], fly), 5.2, ...(hour(p) === hot ? [C.gold, C.brown] : [C.mint, C.teal])));
    g.say(on(s, .2, 2.2), 320, 42, 'Now send all 30 shapes to their hours.', {tone: 'bare', size: 21, w: 500});
    span(5).forEach(h => { const [x, y] = [[320, 112], [434, 178], [402, 288], [238, 288], [206, 178]][h]; g.say(on(s, 6.4 + h * 1.5), x, y, '$|A_' + h + '|=6$', {tone: hot === h ? 'gold' : 'bare', size: 16.5}); });
    g.say(on(s, 6.4, 9.6), 88, 40, '$A_0$ is the set of shapes at hour 0', {w: 165, size: 17, tone: 'blue', to: [226, 44]});
    g.say(on(s, 14.2), 108, 48, 'Six shapes at every hour. **Perfectly even.**', {w: 190, size: 18, tone: 'gold'});
  }],
  /* 9 */ [17, 'Dyson’s score', (g, s) => {
    const now = s < 7 ? 1 : 2; years(g, 1, YEARS, now);
    [[4, 1, 108], [9, 6, 320], [14, 27, 532]].forEach(([n, v, x], q) => g.fade(go(s, .6 + q * .8, 1.1 + q * .8), () => { const tall = [22, 66, 120][q] * go(s, .8 + q * .8, 1.8 + q * .8); span(5).forEach(i => { g.box(x - 80 + i * 32, 254 - tall, 28, tall, ...[HUES[i][0], HUES[i][1]], 3); g.text(x - 66 + i * 32, 254 - tall - 13, v, 17); g.text(x - 66 + i * 32, 268, i, 15, C.soft, 'center', 500); }); g.text(x, 292, 'size ' + n, 18, C.ink); }));
    g.say(on(s, .3), 320, 44, now === 1 ? 'Dyson predicted equal hours for **every** size $5n+4$, and seven equal hours for $7n+5$.' : '**Atkin and Swinnerton-Dyer** proved it in 1954, ten years later.', {w: 540, size: 20, tone: 'bare'});
    g.say(on(s, 9), 320, 340, '$|A_0|=|A_1|=|A_2|=|A_3|=|A_4|=\\tfrac{1}{5}\\,p(5n+4)$', {w: 520, size: 22, tone: 'green'});
  }],
  /* 10 */ [17, 'Equal is not enough', (g, s) => {
    const five = span(5).map(h => FOUR.find(p => hour(p) === h)), step = Math.max(0, Math.min(5, (s - 7) / 1.4)), here = Math.floor(step) % 5;
    dial(g, 230, 222, 74, 5, s > 7 ? Math.floor(step) + go(step % 1, .2, .8) : null, h => s > 7 && h === here, 18);
    wheel(g, 230, 222, 142, five, 19, i => go(s, .6 + i * .5, 1.1 + i * .5), i => s > 7 && i === here);
    g.say(on(s, .3), 516, 60, 'Size 4 has just one shape at each hour.', {w: 215, size: 20});
    g.say(on(s, 4), 516, 166, 'So we can turn the clock: each shape moves on to the next one.', {w: 215});
    span(5).forEach(i => { const r = rank(five[i]); g.say(on(s, 7 + i * 1.4, 7 + (i + 1) * 1.4 - .2, .3), 516, 268, 'rank $' + r + '$, hour $' + i + '$', {tone: 'gold', size: 21}); });
    g.say(on(s, 14), 516, 342, 'Five steps and it is **back home**.', {w: 230, tone: 'green', size: 20});
  }],
  /* 11 */ [20, 'Equal is not enough', (g, s) => {
    const Y = i => 82 + i * 57, q = s < 6 ? -1 : Math.min(PAIRINGS.length - 1, Math.floor((s - 6) / 1.7)), k = q < 0 ? 0 : go((s - 6) - q * 1.7, 0, .7);
    if (q >= 0) PAIRINGS[q].forEach((j, i) => g.grow([[122, Y(i)], [252, Y(j)]], k, HUES[i][1], 3.4));
    A0.forEach((p, i) => g.fade(go(s, .4 + i * .15, .9 + i * .15), () => centred(g, p, 72, Y(i), 7.2, ...HUES[i]))); A1.forEach((p, i) => g.fade(go(s, 1.4 + i * .15, 1.9 + i * .15), () => centred(g, p, 302, Y(i), 7.2)));
    g.say(on(s, .4), 72, 34, '$A_0$, hour 0', {tone: 'bare', size: 19}); g.say(on(s, 1.4), 302, 34, '$A_1$, hour 1', {tone: 'bare', size: 19});
    g.say(on(s, 2.8), 498, 82, 'At size 9 there are six shapes at each hour. Six match six.', {w: 250});
    g.say(on(s, 6), 498, 176, 'But **who goes with whom?** Any of these pairings fits the count.', {w: 250, tone: 'gold'});
    g.say(on(s, 11), 498, 262, '$6!=6\\cdot5\\cdot4\\cdot3\\cdot2\\cdot1=720$', {w: 270, size: 18, tone: 'green'});
    g.say(on(s, 14), 498, 350, 'The proof of 1954 says the numbers are equal. It doesn’t choose one pairing out of the 720.', {w: 250});
  }],
  /* 12 */ [25, 'Equal is not enough', (g, s) => {
    g.say(on(s, .3), 320, 38, 'Could algebra hand us the rule? Write each shape of 4 as a power of $z$.', {w: 580, size: 19.5, tone: 'bare'});
    const five = [...FOUR].sort((a, b) => rank(a) - rank(b)); five.forEach((p, i) => { const x = 120 + i * 100; g.fade(go(s, 1.4 + i * .6, 1.9 + i * .6), () => centred(g, p, x, 102, 15)); g.say(on(s, 1.8 + i * .6), x, 160, ['$z^{-3}$', '$z^{-1}$', '$z^0=1$', '$z$', '$z^3$'][i], {tone: 'bare', size: 21}); });
    g.say(on(s, 2, 6), 566, 208, 'The power is the rank.', {w: 120, size: 17, to: [532, 172], tone: 'blue'});
    g.say(on(s, 6.4), 320, 232, '$\\displaystyle z^{-3}+z^{-1}+1+z+z^{3}=\\frac{(1+z+z^2+z^3+z^4)\\,(1-z+z^2)}{z^3}$', {w: 620, size: 19.5, tone: 'green'});
    g.say(on(s, 10), 190, 322, '**One full turn of the clock:** hours 0, 1, 2, 3, 4', {w: 230, to: [366, 266], tone: 'gold'});
    g.say(on(s, 14.4), 480, 322, 'The rest has a **minus sign**. You can’t have $-1$ shapes.', {w: 250, to: [530, 266], tone: 'red'});
    g.say(on(s, 19.4), 320, 396, 'So the formula shows that a turn should exist, but not how to make it.', {w: 580, size: 19, tone: 'bare'});
  }],
  /* 13 */ [20, 'Stanton’s question', (g, s) => {
    years(g, 1, YEARS, 3); const k = go(s, 4.6, 5.8);
    g.say(on(s, .3), 320, 48, 'In 2019 **Dennis Stanton** asked for the missing rule. It opens the list of Open Problems in Algebraic Combinatorics, as OPAC-001.', {w: 590, size: 19, tone: 'bare'});
    centred(g, [7, 2], 130, 150, 21); g.hop([222, 148], [408, 148], 20, k, C.rust, 4); g.say(k, 315, 108, '$\\varphi$', {tone: 'bare', size: 28}); g.fade(go(s, 5.6, 6.2), () => { g.box(420, 112, 176, 74, C.sand, C.rust, 12, 2.4); g.text(508, 150, '?', 46, C.brown); });
    g.say(on(s, 6.6), 320, 232, '$\\operatorname{rank}(\\varphi(\\lambda))\\equiv\\operatorname{rank}(\\lambda)+1 \\pmod 5$', {w: 480, size: 23, tone: 'green'});
    g.say(on(s, 8.6), 320, 276, 'Every shape moves on by exactly one hour.', {w: 480, tone: 'bare', size: 18});
    g.say(on(s, 11.6), 320, 322, '$\\varphi(\\varphi(\\varphi(\\varphi(\\varphi(\\lambda)))))=\\lambda$', {w: 480, size: 23, tone: 'green'});
    g.say(on(s, 13.6), 320, 362, 'Five moves bring every shape home.', {w: 480, tone: 'bare', size: 18});
  }],
  /* 14 */ [20, 'Stanton’s question', (g, s) => {
    const step = Math.max(0, Math.min(5, (s - 3) / 2.4)), i = Math.min(4, Math.floor(step)), here = step >= 5 ? 0 : i, r = rank(RING[here]);
    dial(g, 172, 216, 78, 5, s > 3 ? Math.floor(step) + go(step % 1, .55, 1) : 0, h => h === here, 18);
    wheel(g, 172, 216, 150, RING, 11.5, j => go(s, .2 * j, .4 + .2 * j), j => j === here);
    g.say(on(s, .3), 500, 58, 'This is what one circle looks like at size 9.', {w: 240, size: 19.5});
    RING.forEach((p, j) => { const q = rank(p), last = j === 4; g.say(on(s, j ? 3 + j * 2.4 - .1 : 1.6, last ? 15 : 3 + (j + 1) * 2.4 - .3, .3), 500, 170, 'rank $' + p[0] + '-' + p.length + '=' + q + '$\nhour $' + mod(q, 5) + '$', {tone: 'gold', size: 22, w: 230}); });
    g.say(on(s, 15.2), 500, 176, 'Home again after five moves.', {tone: 'green', size: 21, w: 220});
    g.say(on(s, 7), 500, 278, 'The ranks jump about: $5,6,2,-2,-1$. Only the **hour** goes up by one each time.', {w: 240});
    g.say(on(s, 16.4), 500, 386, 'All 30 shapes must be sorted into circles like this.', {w: 270, tone: 'blue'});
  }],
  /* 15 */ [17, 'Stanton’s question', (g, s) => {
    g.say(on(s, .3), 320, 38, 'What makes a rule **explicit**?', {tone: 'big', size: 23, w: 500});
    g.fade(on(s, 1.5), () => { span(12).forEach(i => { g.box(52, 96 + i * 13, 74, 9, C.sky, C.blue, 2, 1.2); g.box(174, 96 + i * 13, 74, 9, C.sky, C.blue, 2, 1.2); g.line([[128, 100 + i * 13], [172, 100 + i * 13]], C.line, 1.8); }); });
    g.say(on(s, 1.8), 150, 326, 'Writing out both lists and pairing them off needs **both whole lists**. Size 100 has over 190 million shapes.', {w: 250, tone: 'red'}); g.fade(on(s, 5.4), () => g.cross(150, 172, 26, C.red, 7));
    const k = go(s, 8.2, 9), m = go(s, 10, 11); g.fade(on(s, 7.4), () => { centred(g, [7, 2], 384, 130, 13); });
    g.fade(k, () => { g.arrow([448, 130], [486, 130], C.rust, 4); g.box(494, 104, 86, 52, C.sand, C.rust, 10, 2.4); g.text(537, 131, 'rule', 21, C.brown); }); g.fade(m, () => { g.arrow([537, 160], [537, 190], C.rust, 4); centred(g, [8, 1], 520, 216, 13, C.gold, C.brown); g.tick(420, 206, 19, C.deep, 7); });
    g.say(on(s, 9), 470, 326, 'An explicit rule looks at **one shape** and tells you the next one, for every size, forwards and backwards.', {w: 260, tone: 'green'});
  }],
  /* 16 */ [15, 'Stanton’s question', (g, s) => {
    const step = Math.max(0, Math.min(7, (s - 4.6) / 1.15)), here = Math.floor(step) % 7;
    dial(g, 178, 216, 80, 7, s > 4.6 ? Math.floor(step) + go(step % 1, .3, .9) : 0, h => h === here, 16); wheel(g, 178, 216, 150, SEVEN, 13.5, j => go(s, .15 * j, .4 + .15 * j), j => j === here);
    g.say(on(s, .3), 500, 76, 'He asked for a second rule too, with **seven** hours, for the sizes $5, 12, 19,\\dots$', {w: 240, size: 19});
    g.say(on(s, 4), 500, 184, 'Size 5 has seven shapes: one for each hour.', {w: 200, tone: 'gold'});
    g.say(on(s, 8), 500, 292, '$\\operatorname{rank}(\\psi(\\lambda))\\equiv\\operatorname{rank}(\\lambda)+1$\n$\\pmod 7$', {w: 270, size: 18, tone: 'green'});
    g.say(on(s, 11), 500, 370, 'Seven moves bring it home.', {w: 240});
  }],
  /* 17 */ [16, 'Stanton’s question', (g, s) => {
    g.say(on(s, .2), 320, 40, 'The problem in one picture', {tone: 'big', size: 23, w: 500});
    [['1919', '$p(5n+4)$ divides by 5'], ['1944', 'The rank sorts the shapes into five hours'], ['1954', 'Every hour has equally many'], ['2019', '**Which shape follows which?**']].forEach(([y, t], i) => { const a = 1 + i * 2, Y = 96 + i * 58, last = i === 3; g.fade(on(s, a), () => { g.box(60, Y - 20, 78, 40, last ? C.gold : C.mint, last ? C.brown : C.teal, 10, 2); g.text(99, Y, y, 20); if (i) g.arrow([99, Y - 38], [99, Y - 22], C.line, 3); }); g.say(on(s, a), 372, Y, t, {w: 430, size: 20.5, tone: last ? 'gold' : 'bare'}); });
    g.say(on(s, 10), 320, 362, 'Simon Watts answered it in a preprint of December 2026. **The next film shows how.**', {w: 480, size: 20, tone: 'green'});
  }]
]};
});
