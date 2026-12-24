longFilms.add('other-09-problem', K => {
const {span, sum, C, go, mix, on, card, years} = K;
/* ---- words and windows ---- */
const windows = (w, n) => span(w.length - n + 1).map(i => w.slice(i, i + n)), fine = (w, n) => new Set(w).size === n, fact = n => n ? n * fact(n - 1) : 1;
// The old recipe: put the new digit behind each old order, repeat the order, and let neighbours overlap.
function recipe(n) { if (n === 1) return '1'; const old = recipe(n - 1), orders = [...new Set(windows(old, n - 1))].filter(x => fine(x, n - 1)); let out = ''; for (const w of orders) { const next = w + n + w; let k = Math.min(out.length, next.length); while (out.slice(out.length - k) !== next.slice(0, k)) k--; out += next.slice(k); } return out; }
const THREE = recipe(3), FOUR = recipe(4), ORDERS = ['123', '231', '312', '213', '132', '321'], LOOP = '12312312', BEST = [1, 3, 9, 33, 153], RECIPE = [1, 2, 3, 4, 5, 6].map(n => recipe(n).length), SHOW = fact(14), ROUTES = Math.floor(sum(span(719).map(i => Math.log10(i + 1)))) + 1;
/* ---- drawing ---- */
const HUE = {1: [C.sand, C.rust], 2: [C.sky, C.blue], 3: [C.mint, C.teal], 4: [C.lilac, C.plum], 5: [C.blush, C.red], 6: ['#e9efc9', '#7a8a2a']}, digit = (g, x, y, z, d, size) => card(g, x, y, z, d, ...HUE[d], C.ink, size), thin = n => String(n).replace(/\B(?=(\d{3})+$)/g, ' ');
const word = (g, w, x, y, z, {k = () => 1, wrap = 99, gap = z} = {}) => [...w].forEach((d, i) => g.fade(k(i), () => digit(g, x + (i % wrap + .5) * z, y + (Math.floor(i / wrap) + .5) * gap, z - 4, d)));
return {name: 'One word with all orders: the problem', poster: 41, logic: {THREE, FOUR, ORDERS, LOOP, BEST, RECIPE, SHOW, ROUTES, recipe}, scenes: [
  /* 1 */ [20, 'All orders in one word', (g, s) => {
    ORDERS.forEach((o, i) => word(g, o, 44 + (i % 2) * 176, 84 + Math.floor(i / 2) * 76, 50, {k: j => go(s, 1.4 + i * .7 + j * .15, 1.8 + i * .7 + j * .15)})); g.fade(go(s, 8, 8.6), () => g.text(206, 346, '6 · 3 = 18 digits', 24, C.brown));
    g.say(on(s, .3), 320, 36, 'In how many orders can you write $1, 2, 3$?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'There are $6$ orders. Each one is called a **permutation**.', {tone: 'blue'}], [8, 'Written one after another they need $18$ digits.', {tone: 'gold'}], [13, 'But could one short word contain them **all**?', {tone: 'green'}]], {x: 516, top: 92, w: 230, gap: 18});
  }],
  /* 2 */ [24, 'All orders in one word', (g, s) => {
    const z = 40, x0 = 26, k = Math.min(6, Math.max(0, (s - 3) / 2)), i = Math.floor(k), pos = Math.min(6, i + go(k - i, .7, 1)); word(g, THREE, x0, 96, z, {k: j => go(s, .8 + j * .1, 1.1 + j * .1)}); if (s > 2) g.fade(go(s, 2, 2.6), () => g.box(x0 + pos * z - 3, 90, 3 * z + 2, z + 8, null, C.ink, 8, 4)); let q = 0; windows(THREE, 3).forEach((o, j) => { const ok = fine(o, 3), p = ok ? q++ : -1, a = go(s, 3.2 + j * 2, 3.6 + j * 2); g.fade(a, () => { if (ok) { const X = 78 + (p % 3) * 126, Y = 206 + Math.floor(p / 3) * 62; g.box(X - 48, Y - 23, 96, 46, C.mint, C.teal, 8, 2); g.text(X, Y, o, 24, C.ink); } else g.text(204, 336, o + ' is no permutation: 1 comes twice', 17.5, C.red); }); });
    g.say(on(s, .3), 320, 36, 'Slide a window of width 3 along this word.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'The word is $123121321$. It has only $9$ digits.', {tone: 'blue'}], [7, 'Neighbours **share** digits. So most new digits give a new permutation.', {tone: 'gold'}], [16, 'All six are there! Such a word is called a **superpermutation**.', {tone: 'green'}]], {x: 524, top: 82, w: 218, gap: 16});
  }],
  /* 3 */ [23, 'Sharing digits', (g, s) => {
    const z = 42, x0 = 38; word(g, LOOP, x0, 104, z, {k: j => go(s, 7 + j * .4, 7.4 + j * .4)}); g.fade(go(s, 11.5, 12), () => windows(LOOP, 3).forEach((o, i) => { const X = 78 + (i % 3) * 122, Y = 210 + Math.floor(i / 3) * 56; g.box(X - 46, Y - 21, 92, 42, i < 3 ? C.mint : C.blush, i < 3 ? C.teal : C.red, 7, 2); g.text(X, Y, o, 22, C.ink); }));
    g.say(on(s, .3), 320, 36, 'Would 8 digits be enough?', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'A word with $8$ digits has only $6$ windows. So **every** window must count.', {tone: 'blue'}], [7, 'After $1,2$ comes $3$. After $2,3$ comes $1$. Nothing else is allowed.', {tone: 'gold'}], [12.5, 'The word runs in a circle: just three permutations. So $8$ is too short.', {tone: 'red'}], [18.5, 'The best length for 3 digits is $9$.', {tone: 'green'}]], {x: 518, top: 72, w: 230, gap: 12});
  }],
  /* 4 */ [22, 'Sharing digits', (g, s) => {
    const z = 33; word(g, FOUR, 26, 92, z, {wrap: 11, gap: 58, k: j => go(s, 1 + j * .12, 1.3 + j * .12)}); if (s > 7) { const a = Math.min(29, Math.floor((s - 7) / .4)); span(4).forEach(j => { const i = a + j; g.box(26 + (i % 11) * z + 1, 92 + Math.floor(i / 11) * 58 + 13, z - 2, z - 2, null, C.ink, 6, 3.5); }); const o = FOUR.slice(a, a + 4), seen = new Set(windows(FOUR.slice(0, a + 4), 4).filter(q => fine(q, 4))).size; g.text(206, 298, o, 30, fine(o, 4) ? C.deep : C.red); g.text(206, 336, 'found: ' + seen + ' of 24', 20, C.ink); }
    g.say(on(s, .3), 320, 36, 'With four digits there are 24 permutations.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Separately they need $96$ digits. This word has only $33$.', {tone: 'blue'}], [7, 'The window finds them one by one.', {tone: 'green'}], [13, 'No word with $32$ digits can do it. The next film shows why.', {tone: 'gold'}]], {x: 522, top: 88, w: 222, gap: 16});
  }],
  /* 5 */ [22, 'The question', (g, s) => {
    g.say(on(s, .3), 320, 42, 'Let us name things', {tone: 'big', size: 23, w: 480});
    g.say(on(s, 1.5), 166, 122, '$n$: how many different digits we use', {w: 280, tone: 'blue'}); g.say(on(s, 4), 480, 122, '$n!=n\\cdot(n-1)\\cdots2\\cdot1$: the number of permutations', {w: 290, tone: 'blue'});
    g.say(on(s, 8), 320, 216, '$S(n)$ is the length of the **shortest** word that contains all $n!$ permutations as windows.', {w: 560, size: 20, tone: 'green'});
    g.say(on(s, 13), 320, 306, 'We know $\\ S(1)=1,\\ S(2)=3,\\ S(3)=9,\\ S(4)=33,\\ S(5)=153$.', {w: 570, size: 19.5, tone: 'gold'}); g.say(on(s, 17), 320, 380, 'Can you see a rule?', {w: 300});
  }],
  /* 6 */ [24, 'The question', (g, s) => {
    years(g, on(s, .2), ['1993', '2011', '2014'], s < 8 ? 0 : s < 16 ? 1 : 2); if (s < 8) g.fade(1 - go(s, 7.5, 8), () => { word(g, THREE, 26, 110, 40); word(g, FOUR.slice(0, 20), 26, 190, 36, {wrap: 10, gap: 46}); }); else if (s < 16) g.fade(go(s, 8, 8.5), () => span(14).forEach(i => { const x = 34 + (i % 5) * 70, y = 96 + Math.floor(i / 5) * 72; g.box(x, y, 58, 44, C.sky, C.blue, 5, 2.5); g.text(x + 29, y + 23, i + 1, 18, C.ink); })); else g.fade(go(s, 16, 16.5), () => { g.text(206, 156, '872', 74, C.deep); g.text(206, 214, 'instead of 873', 23, C.red); });
    g.say(on(s, .3), 320, 36, 'Who asked, and why?', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, '1993: **Daniel Ashlock** and **Jenett Tillotson** study the shortest words. They guess a rule.', {tone: 'blue'}], [8, '2011: an internet forum asks: how to see $14$ TV episodes in every possible order?', {tone: 'gold'}], [16, '2014: **Robin Houston** finds a surprise for six digits.', {tone: 'green'}]], {x: 512, top: 70, w: 242, gap: 13, bottom: 374});
  }],
  /* 7 */ [23, 'A clever recipe', (g, s) => {
    const z = 36; g.fade(go(s, 1, 1.4), () => word(g, '121', 152, 76, z)); const t = go(s, 13.5, 15); [['12312', 4.5, 0, C.blue], ['21321', 8.5, 1, C.rust]].forEach(([w, a, i, c]) => { g.fade(go(s, a - 1.6, a - 1.1), () => { g.text(i ? 296 : 116, 152, i ? '21' : '12', 23, C.ink); g.arrow([i ? 296 : 116, 166], [i ? 296 : 116, 218], c, 4); }); word(g, w, i ? 212 : 20, 228, z, {k: j => go(s, a + j * .3, a + .3 + j * .3)}); });
    if (s > 13.5) { g.fade(go(s, 13.5, 14), () => { g.glow(1, 20 + 4 * z + 1, 229, z - 2, z - 2, s); g.glow(1, 213, 229, z - 2, z - 2, s); }); g.fade(t, () => g.arrow([206, 276], [206, 312], C.teal, 4)); word(g, THREE, 44, 320, z, {k: j => go(s, 15 + j * .1, 15.3 + j * .1)}); }
    g.say(on(s, .3), 320, 36, 'A recipe: from 2 digits to 3 digits.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Start with $121$. It contains the orders $12$ and $21$.', {tone: 'blue'}], [5, 'Take each order, put a $3$ behind it, and write the order again.', {tone: 'gold'}], [13.5, 'The two pieces share the digit $2$. Push them together.', {tone: 'green'}], [18, 'The same recipe leads from $3$ digits to $4$, and so on.']], {x: 520, top: 72, w: 226, gap: 13});
  }],
  /* 8 */ [23, 'A clever recipe', (g, s) => {
    [1, 2, 6, 24, 120, 720].forEach((v, i) => g.fade(go(s, 1.6 + i * 1.1, 2.1 + i * 1.1), () => { const y = 96 + i * 43; g.text(46, y, 'n = ' + (i + 1), 18, C.blue, 'left'); g.text(214, y, '+ ' + v, 20, C.brown, 'right'); g.text(236, y, '= ' + (i + 1) + '!', 18, C.soft, 'left'); g.text(362, y, RECIPE[i], 22, C.ink, 'right'); })); g.fade(go(s, 1.2, 1.6), () => g.text(340, 68, 'length', 17, C.soft)); g.glow(on(s, 13), 302, 96 + 5 * 43 - 20, 74, 40, s);
    g.say(on(s, .3), 320, 32, 'How long do the words get?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Step number $n$ adds exactly $n!$ digits.', {tone: 'gold'}], [6.5, 'So the recipe gives length $1!+2!+\\dots+n!$.', {tone: 'blue'}], [11, 'Up to $5$ digits this is the shortest possible. Is it always?', {tone: 'green'}], [16.5, 'For six digits it would mean $S(6)=873$.', {tone: 'gold'}]], {x: 520, top: 76, w: 226, gap: 14});
  }],
  /* 9 */ [22, 'A clever recipe', (g, s) => {
    g.fade(go(s, 1.6, 2.2), () => { g.box(60, 92, 292, 62, C.blush, C.red, 8, 2.5); g.text(206, 124, 'recipe: 873', 29, C.ink); }); g.fade(go(s, 5, 5.6), () => { g.box(60, 176, 292, 62, C.mint, C.teal, 8, 2.5); g.text(206, 208, 'Houston: 872', 29, C.ink); }); g.fade(go(s, 6.6, 7.2), () => g.text(206, 282, 'just one digit shorter', 22, C.red)); g.fade(go(s, 10, 10.6), () => g.text(206, 322, 'so the guess was wrong', 21, C.red));
    g.say(on(s, .3), 320, 36, 'In 2014 the pattern breaks.', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'For six digits the recipe needs $873$.', {tone: 'gold'}], [5, 'A computer search by Robin Houston finds a word with $872$ digits.', {tone: 'green'}], [10, 'The recipe can continue from there. So for **every** $n\\ge6$ the old rule fails.', {tone: 'red'}], [16, 'Since then nobody knows the true rule.', {tone: 'blue'}]], {x: 516, top: 76, w: 234, gap: 14});
  }],
  /* 10 */ [23, 'The open problem', (g, s) => {
    g.say(on(s, .3), 320, 42, 'The question', {tone: 'big', size: 24, w: 420}); g.say(on(s, 1.6), 320, 116, 'What is $S(n)$, the length of the shortest superpermutation, for every $n$ ?', {w: 590, size: 20.5, tone: 'green'});
    g.say(on(s, 6), 320, 200, 'And first of all: what is $S(7)$ ?', {w: 460, size: 21, tone: 'gold'});
    const X = i => 135 + i * 74; g.fade(go(s, 9, 9.6), () => { g.line([[60, 278], [580, 278]], C.line, 3); span(6).forEach(i => { g.disc(X(i), 278, 17, C.gold, C.brown, 2.5); g.text(X(i), 316, thin(5900 + i), 18, C.ink); g.text(X(i), 278, '?', 19, C.brown); }); });
    g.say(on(s, 12.5), 166, 384, 'Shorter than $5900$ is impossible.', {w: 270, tone: 'red', size: 18}); g.say(on(s, 15.5), 474, 384, 'A word with $5905$ digits is known.', {w: 270, tone: 'green', size: 18});
  }],
  /* 11 */ [23, 'Why it is hard', (g, s) => {
    const P = span(18).map(i => { const a = i * 2.399963, r = 30 + 27 * Math.sqrt(i); return [206 + r * 1.12 * Math.cos(a), 220 + r * .88 * Math.sin(a)]; }), path = [0, 5, 10, 2, 7, 15, 12, 4, 9, 1, 6, 14, 17, 11, 3, 8, 13, 16]; g.grow(path.map(i => P[i]), go(s, 3, 12), C.rust, 3.5); P.forEach(p => g.disc(...p, 9, C.mint, C.teal, 2.5));
    g.say(on(s, .3), 320, 36, 'It is a travel problem.', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'Think of each permutation as a town. Visit all of them.', {tone: 'blue'}], [6, 'The price of a trip: how many new digits you must write.', {tone: 'gold'}], [11, 'For six digits there are $720$ towns. The number of routes is a number with $' + ROUTES + '$ figures.', {tone: 'red'}], [17.5, 'Trying them all is hopeless.', {tone: 'red'}]], {x: 520, top: 72, w: 228, gap: 13});
  }],
  /* 12 */ [22, 'Why it is hard', (g, s) => {
    const bar = (x, h, a, c, e, t) => { const k = go(s, a, a + 1.2); g.box(x, 316 - h * k, 92, h * k, c, e, 5, 2.5); g.fade(k, () => g.text(x + 46, 342, t, 17.5, C.ink)); }; bar(70, 50, 2, C.mint, C.teal, 'check a word'); bar(246, 222, 7, C.blush, C.red, 'exclude all');
    g.say(on(s, .3), 320, 36, 'Two very different tasks', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[2, 'Is a given word good? Slide the window and tick off the list. Easy!', {tone: 'green'}], [7, 'Is there no shorter word? You must exclude **every** route.', {tone: 'red'}], [12.5, 'And a cheap step now can cost you more later.', {tone: 'gold'}], [17, 'So the answer hides in the whole plan.']], {x: 520, top: 78, w: 226, gap: 14});
  }],
  /* 13 */ [21, 'Why it is hard', (g, s) => {
    g.fade(go(s, 1.6, 2.2), () => { g.text(206, 120, '14 episodes', 23, C.blue); g.text(206, 176, '14! orders =', 21, C.ink); g.text(206, 218, thin(SHOW), 32, C.deep); }); g.fade(go(s, 8, 8.6), () => { g.text(206, 282, 'best word known:', 19, C.soft); g.text(206, 318, 'about 94 billion episodes', 22, C.rust); });
    g.say(on(s, .3), 320, 36, 'Back to the TV series', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'To see $14$ episodes in every order you need a very long evening.', {tone: 'blue'}], [8, 'Good words are much shorter than $14\\cdot14!$. But are they the shortest?', {tone: 'gold'}], [14, 'For $7$ or more symbols nobody knows.', {tone: 'red'}]], {x: 520, top: 84, w: 226, gap: 16});
  }],
  /* 14 */ [19, 'Why it is hard', (g, s) => {
    g.say(on(s, .2), 320, 36, 'The problem in one picture', {tone: 'big', size: 23, w: 500}); word(g, THREE, 26, 96, 40); const pos = Math.min(6, Math.max(0, Math.floor((s - 1.5) / 1.1))); g.box(26 + pos * 40 - 3, 90, 122, 48, null, C.ink, 8, 4); g.text(206, 196, THREE.slice(pos, pos + 3), 40, fine(THREE.slice(pos, pos + 3), 3) ? C.deep : C.red); g.fade(go(s, 8, 8.6), () => { g.text(206, 270, '1,  3,  9,  33,  153,  872', 25, C.ink); g.text(206, 312, 'and then?', 25, C.red); });
    g.stack(s, [[1.6, 'One word, all permutations as windows.'], [4.5, 'Neighbours share digits. That makes it short.', {tone: 'green'}], [8, 'Six values are known. The next one isn’t.', {tone: 'gold'}], [12, 'The next film shows how to find limits from both sides.', {tone: 'blue'}]], {x: 520, top: 84, w: 226, gap: 14});
  }]
]};
});
