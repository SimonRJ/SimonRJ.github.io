longFilms.add('other-14-problem', K => {
const {span, sum, C, go, mix, on, years} = K;
/* ---- a set is a word of letters in order; '' is the empty set ---- */
const join = (a, b) => [...new Set([...a, ...b])].sort().join(''), closed = F => F.every(a => F.every(b => F.includes(join(a, b)))), count = (F, l) => F.filter(w => w.includes(l)).length, letters = F => [...new Set(F.join(''))].sort();
const FOUR = ['', 'ab', 'bc', 'abc'], PAIRS = FOUR.flatMap((a, i) => FOUR.slice(i + 1).map(b => [a, b])), POWER = ['', 'b', 'c', 'bc', 'a', 'ab', 'ac', 'abc'], START = ['a', 'b', 'c'], GROW = [['a', 'b'], ['a', 'c'], ['b', 'c'], ['ab', 'bc']];
const ONE = ['', 'b', 'bc', 'a', 'ab', 'abc', 'ac'], TWO = ['', 'c', 'cd', 'ab', 'abc', 'abcd', 'acd', 'bcd'];
// 19 sets from eight letters. The smallest nonempty one is abc, but a, b and c are each in only 9 of them.
const BIG = 'defgh', BASE = ['', BIG, 'efgh', 'dfgh', 'degh'], ROWS = [['none', BASE], ['a', [BIG, 'efgh']], ['b', [BIG, 'dfgh']], ['c', [BIG, 'degh']], ['ab', [BIG]], ['ac', [BIG]], ['bc', [BIG]], ['abc', BASE]], NINETEEN = ROWS.flatMap(([p, l]) => l.map(w => join(p === 'none' ? '' : p, w)));
const RARE = ['', 'a', 'abcdefgh'];
// All union-closed families from four letters, by the share of the commonest letter: exactly half, then up to 60, 70, 80, 90 percent, below 100, and all.
const BARS = [['50%', 51], ['to 60%', 124], ['to 70%', 1316], ['to 80%', 1777], ['to 90%', 1273], ['100%', 417]], ALL = sum(BARS.map(b => b[1]));
/* ---- drawing ---- */
const HUE = {a: C.rust, b: C.blue, c: C.plum, d: C.teal, e: '#7a8a2a', f: C.red, g: C.brown, h: '#546675'};
const bag = (g, x, y, r, w, k = 1, {fill = C.paper, edge = C.teal, wide = 2.5} = {}) => g.fade(k, () => { g.disc(x, y, r, fill, edge, wide); const n = w.length; [...w].forEach((l, i) => { const [u, v] = n === 1 ? [0, 0] : n === 2 ? [(i - .5) * r * .86, 0] : [r * (n > 5 ? .68 : .5) * Math.sin(2 * Math.PI * i / n), -r * (n > 5 ? .68 : .5) * Math.cos(2 * Math.PI * i / n)], q = r * (n < 4 ? .33 : n > 5 ? .22 : .29); g.disc(x + u, y + v, q, HUE[l]); if (r > 22) g.text(x + u, y + v, l, Math.max(16.5, q * 1.3), '#fff', 'center', 700); }); if (!n) g.text(x, y, '∅', Math.max(18, r * .7), C.soft); });
const thin = n => String(n).replace(/\B(?=(\d{3})+$)/g, ' '), LIT = {fill: C.sky, edge: C.blue, wide: 4.5}, NEW = {fill: C.sand, edge: C.rust, wide: 4.5};
return {name: 'Frankl’s union-closed sets conjecture', poster: 34, logic: {join, closed, count, letters, FOUR, PAIRS, POWER, START, GROW, ONE, TWO, ROWS, NINETEEN, RARE, BARS, ALL}, scenes: [
  /* 1 */ [21, 'Sets and unions', (g, s) => {
    bag(g, 110, 150, 58, 'ab', go(s, 1.2, 1.7)); bag(g, 306, 150, 58, 'bc', go(s, 1.2, 1.7)); const k = go(s, 7, 8.5); if (k > 0) { g.arrow([134, 212], [mix(134, 170, k), mix(212, 256, k)], C.rust, 4); g.arrow([282, 212], [mix(282, 246, k), mix(212, 256, k)], C.rust, 4); } bag(g, 208, 312, 66, 'abc', go(s, 8.2, 8.8), NEW); g.fade(go(s, 1.6, 2.1), () => { g.text(110, 78, 'A', 21, C.ink); g.text(306, 78, 'B', 21, C.ink); }); g.fade(go(s, 9, 9.5), () => g.text(324, 312, 'A ∪ B', 21, C.rust));
    g.say(on(s, .3), 320, 36, 'Pour two sets together.', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'A **set** is a bag of different letters. Here $A=\\{a,b\\}$ and $B=\\{b,c\\}$.', {tone: 'blue'}], [7, 'The **union** $A\\cup B$ holds every letter from either bag.', {tone: 'gold'}], [13.5, 'The $b$ is in both. We still write it only once.', {tone: 'green'}]], {x: 514, top: 88, w: 230, gap: 15});
  }],
  /* 2 */ [25, 'Sets and unions', (g, s) => {
    const at = [[90, 140], [230, 140], [90, 290], [230, 290]], i = Math.floor((s - 6) / 2.2), P = PAIRS[i], third = P && (s - 6) % 2.2 > .8 ? join(...P) : null; FOUR.forEach((w, j) => bag(g, ...at[j], 56, w, go(s, 1.2 + j * .5, 1.7 + j * .5), third === w ? NEW : P && P.includes(w) ? LIT : {})); if (P) { g.fade(1, () => { const show = w => w || '∅'; g.text(350, 200, show(P[0]) + ' ∪ ' + show(P[1]), 20, C.blue); if (third !== null) g.text(350, 234, '= ' + third, 20, C.rust); }); } if (s > 19.4) { g.tick(350, 200, 16); g.text(350, 236, '6 of 6', 19, C.deep); }
    g.say(on(s, .3), 320, 36, 'A family where nothing new comes out', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Four sets make a **family** $\\mathcal F$. The sign $\\varnothing$ means the empty set.', {tone: 'blue'}], [6, 'Test every pair: the union is always in the family already.', {tone: 'gold'}], [19, 'Such a family is called **union-closed**.', {tone: 'green'}]], {x: 526, top: 86, w: 212, gap: 15});
  }],
  /* 3 */ [23, 'Sets and unions', (g, s) => {
    const at = {a: [70, 120], b: [200, 120], c: [330, 120], ab: [100, 240], ac: [205, 240], bc: [310, 240], abc: [205, 350]}, i = Math.floor((s - 6) / 2.6), t = (s - 6) % 2.6, P = i >= 0 ? GROW[i] : null; START.forEach((w, j) => bag(g, ...at[w], 44, w, go(s, 1.2 + j * .4, 1.6 + j * .4), P && P.includes(w) ? LIT : {})); GROW.forEach((p, j) => { const w = join(...p); bag(g, ...at[w], 44, w, go(s, 6.8 + j * 2.6, 7.3 + j * 2.6), i === j ? NEW : P && P.includes(w) ? LIT : {}); if (i === j && t < 2.2) p.forEach(q => g.arrow([at[q][0], at[q][1] + 46], [mix(at[q][0], at[w][0], .62), mix(at[q][1] + 46, at[w][1] - 46, .78)], C.rust, 3)); });
    g.say(on(s, .3), 320, 36, 'Not closed? Then keep adding.', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'Start with $\\{a\\}$, $\\{b\\}$, $\\{c\\}$. This is not union-closed.', {tone: 'blue'}], [6, 'Every union that is missing must join the family.', {tone: 'gold'}], [16.5, 'Now it is closed: $7$ sets. Unions make **big** sets.', {tone: 'green'}]], {x: 518, top: 88, w: 224, gap: 16});
  }],
  /* 4 */ [23, 'A popular letter', (g, s) => {
    FOUR.forEach((w, j) => bag(g, 56 + j * 96, 120, 43, w, go(s, .6 + j * .2, 1 + j * .2), s > 6 && s < 12 ? w.includes('b') ? LIT : {} : {})); ['a', 'b', 'c'].forEach((l, i) => g.fade(go(s, [2, 6, 12][i], [2.5, 6.5, 12.5][i]), () => { const y = 214 + i * 60, n = count(FOUR, l); g.disc(48, y, 19, HUE[l]); g.text(48, y, l, 21, '#fff', 'center', 700); span(4).forEach(q => g.box(84 + q * 56, y - 18, 50, 36, q < n ? C.gold : C.paper, q < n ? C.brown : C.line, 5)); g.text(350, y, n + ' of 4', 21, n > 2 ? C.deep : C.soft); }));
    g.say(on(s, .3), 320, 36, 'How often does each letter appear?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'We write $d(x)$ for the number of sets that contain the letter $x$.', {tone: 'blue'}], [6, 'Here $d(b)=3$. So $b$ is in more than half of the sets.', {tone: 'gold'}], [12, 'And $d(a)=d(c)=2$: exactly half.', {tone: 'green'}], [17, 'Is there always such a popular letter?', {tone: 'blue'}]], {x: 520, top: 82, w: 222, gap: 13});
  }],
  /* 5 */ [24, 'A popular letter', (g, s) => {
    years(g, on(s, .2), ['1979', '1985', '2022', '2026'], s < 7.5 ? 0 : s < 13 ? 1 : s < 17.5 ? 2 : 3); const X = 60 + mix(0, 262, go(s, 2.4, 6)); g.fade(go(s, 1, 1.5), () => { g.line([[60, 210], [322, 210]], C.line, 3, [8, 8]); g.disc(60, 210, 7, C.teal); g.disc(322, 210, 7, C.teal); g.text(60, 238, 'Paris', 19, C.ink); g.text(322, 238, 'Montreal', 19, C.ink); }); bag(g, X, 156, 36, 'ab', go(s, 1.4, 1.9)); 
    g.say(on(s, .3), 320, 36, 'An idea on a journey', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, '1979: **Péter Frankl** states it while travelling from Paris to Montreal.', {tone: 'blue'}], [7.5, '1985: it appears in print. Some say it was known even before Frankl.', {tone: 'gold'}], [13, '2022: the first big step, by **Justin Gilmer**.', {tone: 'green'}], [17.5, '2026: it is still open.', {tone: 'red'}]], {x: 512, top: 72, w: 240, gap: 12, bottom: 374});
  }],
  /* 6 */ [23, 'A popular letter', (g, s) => {
    POWER.forEach((w, j) => { const top = j < 4, x = 54 + (j % 4) * 96, y = top ? 140 : 290; bag(g, x, y, 42, w, go(s, 1 + j * .3, 1.4 + j * .3), !top && s > 7 ? NEW : {}); if (!top) { const k = go(s, 7 + (j - 4) * .8, 7.6 + (j - 4) * .8); if (k > 0) g.arrow([x, 184], [x, mix(186, 244, k)], C.rust, 4); } }); g.fade(go(s, 8, 8.5), () => g.text(198, 216, '+ a', 20, C.rust)); 
    g.say(on(s, .3), 320, 36, 'More than half can’t be promised.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Take all $8$ sets that you can make from $a$, $b$, $c$.', {tone: 'blue'}], [7, 'Each set without $a$ has a partner with $a$. So $d(a)=4$.', {tone: 'gold'}], [12.5, 'The same works for $b$ and $c$: every letter is in **exactly** half.', {tone: 'green'}], [18, 'So “half” is the best we can hope for.', {tone: 'red'}]], {x: 520, top: 80, w: 222, gap: 12});
  }],
  /* 7 */ [25, 'The question', (g, s) => {
    g.say(on(s, .3), 320, 42, 'What we want to know', {tone: 'big', size: 23, w: 600});
    g.say(on(s, 1.6), 320, 108, 'Take a finite union-closed family $\\mathcal F$ with at least one nonempty set.', {tone: 'blue', size: 19.5, w: 590});
    g.say(on(s, 7), 320, 196, '$|\\mathcal F|$ is the number of sets in the family. $d(x)$ is the number of sets that contain $x$.', {tone: '', size: 19.5, w: 590});
    g.say(on(s, 13), 320, 286, 'Is there always a letter $x$ with $\\;2\\,d(x)\\ge|\\mathcal F|\\,$?', {tone: 'gold', size: 21, w: 590});
    g.say(on(s, 19), 320, 366, 'Frankl’s conjecture says **yes**. It is **open**.', {tone: 'red', size: 20, w: 480});
  }],
  /* 8 */ [23, 'Try it out', (g, s) => {
    BARS.forEach(([t, n], i) => g.fade(go(s, 5 + i * .8, 5.5 + i * .8), () => { const y = 104 + i * 46, w = n / 1777 * 220; g.text(36, y, t, 17.5, C.ink, 'left'); g.box(116, y - 14, Math.max(4, w), 28, i ? C.gold : C.blush, i ? C.brown : C.red, 4, 2); g.text(126 + Math.max(4, w), y, thin(n), 18, i ? C.ink : C.red, 'left'); })); g.fade(go(s, 4.4, 4.9), () => g.text(200, 72, 'share of the most popular letter', 17, C.soft)); g.fade(go(s, 11, 11.5), () => g.text(200, 382, 'below 50%:  0 families', 20, C.deep));
    g.say(on(s, .3), 320, 36, 'Test all families from four letters.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'With $a,b,c,d$ there are $4958$ union-closed families.', {tone: 'blue'}], [6, 'For each one, find the most popular letter.', {tone: 'gold'}], [11, 'It is never below half! And in $51$ families it is exactly half.', {tone: 'green'}], [17, 'But testing is no proof for all families.', {tone: 'red'}]], {x: 522, top: 84, w: 218, gap: 14});
  }],
  /* 9 */ [22, 'Try it out', (g, s) => {
    const W = ONE.slice(0, 3); W.forEach((w, j) => { const x = 80 + j * 120; bag(g, x, 130, 44, w, go(s, 1.2 + j * .3, 1.6 + j * .3)); const k = go(s, 6 + j * 1.2, 6.8 + j * 1.2); if (k > 0) g.arrow([x, 178], [x, mix(180, 232, k)], C.rust, 4); bag(g, x, 280, 44, join(w, 'a'), go(s, 1.2 + j * .3, 1.6 + j * .3), s > 6.6 + j * 1.2 ? NEW : {}); }); bag(g, 80, 372, 26, 'ac', go(s, 2, 2.4), {}); g.fade(go(s, 2, 2.4), () => g.text(122, 372, 'also in the family, with a', 17.5, C.soft, 'left'));
    g.say(on(s, .3), 320, 36, 'Easy case: the family contains $\\{a\\}$.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Top: the sets without $a$. Below: sets with $a$.', {tone: 'blue'}], [6, 'Pour $\\{a\\}$ into each top set. The result must be in the family.', {tone: 'gold'}], [12, 'So for every set without $a$ there is one with $a$.', {tone: 'green'}], [16.5, 'Then $a$ is in at least half. Proved!', {tone: 'green'}]], {x: 520, top: 80, w: 224, gap: 13});
  }],
  /* 10 */ [25, 'Try it out', (g, s) => {
    const cols = [['none', TWO.filter(w => !/[ab]/.test(w))], ['only a', TWO.filter(w => w.includes('a') && !w.includes('b'))], ['only b', TWO.filter(w => w.includes('b') && !w.includes('a'))], ['a and b', TWO.filter(w => w.includes('ab'))]], X = [50, 156, 248, 348], k = go(s, 7, 8.4); if (k > 0) span(3).forEach(j => g.line([[90, 140 + j * 92], [mix(90, 308, k), 140 + j * 92]], C.rust, 2.5, [8, 7])); cols.forEach(([t, l], i) => g.fade(go(s, 1.4 + i * .8, 1.9 + i * .8), () => { g.text(X[i], 84, t, 18, [C.soft, C.rust, C.blue, C.deep][i]); l.forEach((w, j) => bag(g, X[i], 140 + j * 92, 38, w, 1, i === 3 && s > 7 ? NEW : {})); g.fade(go(s, 14, 14.5), () => g.text(X[i], 398, '×' + [0, 1, 1, 2][i], 21, C.brown)); })); 
    g.say(on(s, .3), 320, 36, 'Next case: the family contains $\\{a,b\\}$.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Sort the sets into four columns.', {tone: 'blue'}], [7, 'Pour $\\{a,b\\}$ into the first column: you land in the last. So the last is at least as long.', {tone: 'gold'}], [14, 'Now count $a$ and $b$ together: at least once per set on average.', {tone: 'green'}], [20, 'So $a$ or $b$ is in at least half.', {tone: 'green'}]], {x: 524, top: 74, w: 222, gap: 11});
  }],
  /* 11 */ [26, 'Why it is hard', (g, s) => {
    ROWS.forEach(([p, l], i) => { const y = 92 + i * 38; g.fade(go(s, 2 + i * .45, 2.4 + i * .45), () => { const lit = s > 9 && p.includes('a') && p !== 'none'; g.text(30, y, p === 'none' ? '–' : p, 19, lit ? C.rust : C.ink, 'left'); l.forEach((w, j) => { g.box(74 + j * 64, y - 15, 60, 30, lit ? C.sand : C.paper, lit ? C.rust : C.line, 4, lit ? 2.5 : 1.5); g.text(104 + j * 64, y, w || '∅', 16.5, C.ink); }); }); }); g.fade(go(s, 9.5, 10), () => g.text(300, 262, 'a: 9 of 19', 21, C.rust));
    g.say(on(s, .3), 320, 36, 'With three letters this trick fails.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Each box is one set: the letters on the left plus those in the box.', {tone: 'blue'}], [8, 'The smallest set with letters is $\\{a,b,c\\}$. But $a$ is in only $9$ of $19$ sets.', {tone: 'red'}], [14.5, 'The same is true for $b$ and $c$. All three are too rare.', {tone: 'gold'}], [20, 'Here $g$ is the popular one: $17$ of $19$.', {tone: 'green'}]], {x: 526, top: 74, w: 218, gap: 12});
  }],
  /* 12 */ [23, 'Why it is hard', (g, s) => {
    RARE.forEach((w, j) => bag(g, 74 + j * 124, 132, j === 2 ? 56 : 44, w, go(s, 1.2 + j * .4, 1.7 + j * .4))); [...'abcdefgh'].forEach((l, i) => g.fade(go(s, 6 + i * .3, 6.4 + i * .3), () => { const x = 50 + i * 42, n = count(RARE, l); span(n).forEach(q => g.box(x - 16, 316 - q * 38, 32, 34, C.gold, C.brown, 4, 1.8)); g.disc(x, 372, 14, HUE[l]); g.text(x, 372, l, 17, '#fff', 'center', 700); })); g.fade(go(s, 11.5, 12), () => { g.line([[28, 293], [370, 293]], C.red, 3, [8, 6]); g.text(256, 236, 'half of the sets: 1.5', 17.5, C.red); });
    g.say(on(s, .3), 320, 36, 'The average letter doesn’t help either.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Three sets: $\\varnothing$, $\\{a\\}$ and one big set.', {tone: 'blue'}], [6, 'Most letters are rare: they are only in the big set.', {tone: 'gold'}], [11.5, 'So the average letter lies below half. Only $a$ is popular.', {tone: 'red'}], [17, 'You must find the right letter in every family.', {tone: 'green'}]], {x: 520, top: 82, w: 224, gap: 13});
  }],
  /* 13 */ [22, 'Why it is hard', (g, s) => {
    const X = q => 50 + q * 640; [['small families', .5, 'proved', C.mint, C.teal], ['every family', (3 - Math.sqrt(5)) / 2, 'proved', C.mint, C.teal], ['the goal', .5, 'open', C.blush, C.red]].forEach(([t, v, u, f, e], i) => g.fade(go(s, 1.6 + i * 5, 2.1 + i * 5), () => { const y = 124 + i * 100, k = go(s, 1.8 + i * 5, 3 + i * 5); g.text(50, y - 30, t, 19, C.ink, 'left'); g.text(370, y - 30, u, 18, e, 'right'); g.box(50, y - 16, 320, 34, C.paper, C.line, 5); g.box(50, y - 16, (X(v) - 50) * k, 34, f, e, 5, 2.5); g.text(64, y + 2, (v * 100).toFixed(v === .5 ? 0 : 1) + '%', 19, C.ink, 'left'); }));
    g.say(on(s, .3), 320, 36, 'How far are we?', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'Half is proved for up to $12$ letters, and for up to $50$ sets.', {tone: 'green'}], [6.6, 'For **every** family about $38.2\\%$ is proved. New preprints report a little more.', {tone: 'blue'}], [11.6, 'From there to $50\\%$ there is still a gap.', {tone: 'red'}]], {x: 516, top: 88, w: 232, gap: 16});
  }],
  /* 14 */ [20, 'Why it is hard', (g, s) => {
    const at = [[90, 140], [240, 140], [90, 290], [240, 290]]; FOUR.forEach((w, j) => bag(g, ...at[j], 58, w, go(s, .5 + j * .3, .9 + j * .3), s > 5 && w.includes('b') ? LIT : {}));
    g.say(on(s, .3), 320, 36, 'The problem in one picture', {tone: 'big', size: 22, w: 610});
    g.stack(s, [[1.4, 'A family of sets, and every union is in it too.', {tone: ''}], [5, 'Is some letter always in at least half of the sets?', {tone: 'gold'}], [9, 'It looks simple. Nobody can prove it.', {tone: 'red'}], [12.5, 'The next film shows a clever idea with chance.', {tone: 'blue'}]], {x: 508, top: 84, w: 234, gap: 15});
  }]
]};
});
