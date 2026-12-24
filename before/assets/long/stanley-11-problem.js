longFilms.add('stanley-11-problem', K => {
const {span, sum, C, go, mix, on, card, chip, years, HUES, minus, permutations, up, down} = K;
/* ---- polynomials as {'2,1,0': 1} for x1^2 x2 ---- */
const read = e => e.split(',').map(Number), swapAt = (w, i) => { const v = [...w]; [v[i], v[i + 1]] = [v[i + 1], v[i]]; return v; };
// f minus f with two letters exchanged, divided by the difference of the letters: worked out for one product of letters after the other.
const drop = (p, i) => { const out = {}; for (const e in p) { const v = read(e), a = v[i], b = v[i + 1], lo = Math.min(a, b), hi = Math.max(a, b); span(hi - lo).forEach(q => { const u = [...v]; u[i] = hi - 1 - q; u[i + 1] = lo + q; out[u] = (out[u] || 0) + (a > b ? 1 : -1) * p[e]; }); } for (const e in out) if (!out[e]) delete out[e]; return out; };
const memo = {}, schubert = w => memo[w] ??= (() => { const i = w.findIndex((a, k) => a < w[k + 1]); return i < 0 ? {[w.map((_, k) => w.length - 1 - k)]: 1} : drop(schubert(swapAt(w, i)), i); })();
const inv = w => sum(w.map((a, i) => w.slice(i + 1).filter(b => b < a).length)), code = w => w.map((a, i) => w.slice(i + 1).filter(b => b < a).length);
const mult = (p, q) => { const o = {}; for (const a in p) for (const b in q) { const e = read(a).map((v, i) => v + read(b)[i]); o[e] = (o[e] || 0) + p[a] * q[b]; } return o; };
const fromCode = c => { const left = span(c.length).map(i => i + 1); return c.map(v => left.splice(v, 1)[0]); };
// Sort a polynomial: the last product in dictionary order from the back tells which shuffle to take away first.
const sort = p => { p = {...p}; const out = {}; let guard = 0; while (Object.keys(p).length && guard++ < 500) { const e = Object.keys(p).sort((a, b) => { const x = read(a), y = read(b); for (let i = x.length - 1; i >= 0; i--) if (x[i] !== y[i]) return y[i] - x[i]; return 0; })[0], w = fromCode(read(e)), c = p[e]; out[w.join('')] = c; const s = schubert(w); for (const k in s) { p[k] = (p[k] || 0) - c * s[k]; if (!p[k]) delete p[k]; } } return out; };
const W = s => [...s].map(Number), wide = (s, n) => { const w = W(s); while (w.length < n) w.push(w.length + 1); return w; }, show = p => Object.keys(p).sort((a, b) => a < b ? 1 : -1).map(e => (p[e] > 1 ? p[e] : '') + (read(e).map((v, i) => v ? 'x' + down(i + 1) + (v > 1 ? up(v) : '') : '').join('') || '1')).join(' + ');
const SIX = ['321', '231', '312', '213', '132', '123'], ALL = Object.fromEntries(SIX.map(w => [w, show(schubert(W(w)))])), STEPS = ['321', '231', '312', '213', '132'].flatMap(w => [0, 1].filter(i => w[i] > w[i + 1]).map(i => [w, swapAt(W(w), i).join(''), i]));
const FIRST = sort(mult(schubert(wide('213', 4)), schubert(wide('132', 4)))), SQUARE = sort(mult(schubert(wide('132', 4)), schubert(wide('132', 4)))), BIG = sort(mult(schubert(wide('135246', 7)), schubert(wide('135246', 7)))), LINES = [1, 2, 3].reduce(p => mult(p, schubert(wide('1324', 6))), schubert(wide('1324', 6))), FOURLINES = sort(LINES);
// Littlewood–Richardson fillings for this special case: three loose boxes, read from right to left, never more 2s than 1s so far.
const WORDS = ['112', '121', '211', '122', '212', '221', '111', '222'].filter(t => [...t].filter(c => c === '1').length === 2 && [...t].every((_, i) => { const h = t.slice(0, i + 1); return [...h].filter(c => c === '1').length >= [...h].filter(c => c === '2').length; }));
const YEARS = ['1982', '1999', '2026'], at = {321: [320, 82], 231: [180, 164], 312: [460, 164], 213: [180, 262], 132: [460, 262], 123: [320, 344]};
const tag = (g, w, x, y, hue = HUES[0], z = 1) => { g.box(x - 82 * z, y - 25 * z, 164 * z, 50 * z, ...hue, 11, 3); g.text(x - 46 * z, y, w, 23 * z, hue[1]); g.text(x + 30 * z, y, ALL[w], 21 * z); };
return {name: 'Multiplying shuffles: the problem', poster: 118, logic: {ALL, STEPS, FIRST, SQUARE, BIG, FOURLINES, WORDS, schubert, sort, mult, code, CODES: SIX.map(w => [w, code(W(w))])}, scenes: [
  /* 1 */ [19, 'Shuffles become algebra', (g, s) => {
    const k = go(s, 2, 4), X = [120, 200, 280], P = [2, 0, 1]; g.say(on(s, .3), 320, 36, 'Take the numbers 1, 2, 3 and shuffle them.', {tone: 'bare', size: 21, w: 600});
    span(3).forEach(i => { g.line([[X[i], 116], [mix(X[i], X[P[i]], k), 116 + 100 * k]], HUES[i][1], 5); chip(g, X[i], 108, 22, i + 1, ...HUES[i]); chip(g, mix(X[i], X[P[i]], k), 120 + 104 * k, 22, i + 1, ...HUES[i]); });
    g.say(on(s, 4), 482, 122, 'We write this shuffle as\n$w=231$.', {w: 270, tone: 'gold', size: 20}); g.say(on(s, 6.6), 482, 210, 'Mathematicians call it a **permutation**.', {w: 270});
    g.say(on(s, 10), 320, 312, 'There is a way to give every shuffle its own piece of algebra. Then we can **multiply shuffles**!', {w: 580, size: 20, tone: 'green'}); g.say(on(s, 14.6), 320, 386, 'What comes out is lovely, and a big mystery.', {w: 560, tone: 'bare', size: 19});
  }],
  /* 2 */ [27, 'Shuffles become algebra', (g, s) => {
    g.say(on(s, .3), 320, 32, 'Start with the shuffle that turns everything around.', {tone: 'bare', size: 20.5, w: 600}); g.fade(on(s, 1.2), () => tag(g, '321', 130, 88, HUES[1])); g.fade(on(s, 5), () => { g.arrow([130, 118], [130, 168], C.rust, 5); g.text(148, 142, 'swap 3 and 2', 18, C.rust, 'left'); });
    [['take the algebra', 'x₁²x₂', 6.6], ['swap x₁ and x₂', 'x₂²x₁', 9.4], ['subtract', 'x₁²x₂ − x₂²x₁', 12.2], ['divide by x₁ − x₂', 'x₁x₂', 15]].forEach(([a, b, t], i) => g.fade(on(s, t), () => { g.box(292, 78 + i * 52, 172, 40, C.sky, C.blue, 9, 2.2); g.text(378, 98 + i * 52, a, 18); g.text(548, 98 + i * 52, b, 21, C.brown); }));
    g.fade(on(s, 17.6), () => tag(g, '231', 130, 196)); g.say(on(s, 18), 144, 254, 'One step down is done!', {tone: 'gold', w: 260, size: 17.5});
    g.say(on(s, 20.6), 320, 348, 'In signs: $\\ \\partial_1 f=\\dfrac{f-s_1f}{x_1-x_2}$. Here $s_1$ swaps $x_1$ and $x_2$.', {w: 580, size: 20, tone: 'green'});
  }],
  /* 3 */ [23, 'Shuffles become algebra', (g, s) => {
    g.say(on(s, .3), 320, 30, 'Go on, step by step, until everything is in order.', {tone: 'bare', size: 20.5, w: 600});
    STEPS.forEach(([a, b, i], j) => { const k = go(s, 1.4 + j * 1.1, 2.1 + j * 1.1); if (k > 0) { g.grow([[at[a][0], at[a][1] + 25], [at[b][0], at[b][1] - 25]], k, HUES[i ? 2 : 1][1], 4.5); } }); SIX.forEach((w, i) => g.fade(on(s, .5 + i * 1.3), () => tag(g, w, ...at[w], i ? HUES[0] : HUES[1])));
    g.say(on(s, 2), 76, 74, 'swap places 1 and 2', {tone: 'gold', w: 130, size: 17}); g.say(on(s, 3), 566, 74, 'swap places 2 and 3', {tone: 'blue', w: 130, size: 17});
    g.say(on(s, 10), 320, 404, 'These are the **Schubert polynomials**. The one for $w$ is written $\\mathfrak S_w$.', {w: 626, size: 18.5, tone: 'green'});
  }],
  /* 4 */ [19, 'Shuffles become algebra', (g, s) => {
    years(g, on(s, .2), YEARS, 0); g.say(on(s, .3), 320, 48, '**Alain Lascoux** and **Marcel-Paul Schützenberger** introduced them in 1982.', {w: 580, size: 20, tone: 'bare'});
    g.say(on(s, 4.6), 320, 128, 'They are named after Hermann Schubert, who counted lines and planes in space.', {w: 560, size: 19.5}); g.say(on(s, 9), 320, 214, 'With 4 numbers there are 24 shuffles, with 5 there are 120. Every one has its polynomial.', {w: 560, size: 19.5, tone: 'blue'}); g.say(on(s, 13.6), 320, 302, 'And look: only plus signs inside, although we kept subtracting!', {w: 560, size: 19.5, tone: 'gold'});
  }],
  /* 5 */ [22, 'Multiply and sort', (g, s) => {
    g.say(on(s, .3), 320, 34, 'Now multiply two of them.', {tone: 'bare', size: 21, w: 600}); g.fade(on(s, 1), () => tag(g, '213', 170, 92, HUES[2])); g.fade(on(s, 1.6), () => g.text(320, 92, '×', 34, C.soft)); g.fade(on(s, 2), () => tag(g, '132', 470, 92, HUES[2]));
    g.say(on(s, 4), 320, 166, '$x_1\\,(x_1+x_2)=x_1^2+x_1x_2$', {size: 24, w: 460, tone: 'gold'}); g.fade(on(s, 8.4), () => { g.arrow([282, 192], [180, 232], C.rust, 4); tag(g, '312', 170, 262); }); g.fade(on(s, 10.4), () => { g.arrow([382, 192], [462, 232], C.rust, 4); tag(g, '231', 470, 262); });
    g.say(on(s, 8.4), 320, 262, 'and', {tone: 'bare', size: 19}); g.say(on(s, 13), 320, 340, '$\\mathfrak S_{213}\\cdot\\mathfrak S_{132}=1\\cdot\\mathfrak S_{312}+1\\cdot\\mathfrak S_{231}$', {w: 560, size: 23, tone: 'green'}); g.say(on(s, 17), 320, 401, 'The answer is made of Schubert polynomials again!', {w: 580, tone: 'bare', size: 19});
  }],
  /* 6 */ [22, 'Multiply and sort', (g, s) => {
    g.say(on(s, .3), 320, 32, 'Does sorting always work? Every shuffle has a fingerprint.', {tone: 'bare', size: 20.5, w: 610});
    [['312', [2, 0, 0], 'x₁²'], ['231', [1, 1, 0], 'x₁x₂']].forEach(([w, c, t], q) => { const x = 62 + q * 180; g.fade(on(s, 1 + q * 5), () => [...w].forEach((d, j) => { card(g, x, 98 + j * 58, 44, d, ...HUES[0], C.ink, 23); span(c[j]).forEach(m => g.fade(on(s, 2.4 + q * 5 + j * .8 + m * .3), () => card(g, x + 48 + m * 40, 98 + j * 58, 36, '', ...HUES[1]))); g.fade(on(s, 2.4 + q * 5 + j * .8), () => { if (!c[j]) g.text(x + 46, 98 + j * 58, '0', 19, C.soft); }); })); g.fade(on(s, 5 + q * 5), () => g.text(x + 30, 268, t, 27, C.brown)); });
    g.say(on(s, 2), 512, 94, 'For each number, count the smaller ones after it.', {w: 226}); g.say(on(s, 5), 512, 198, 'That gives one product of letters. It belongs to this shuffle alone.', {w: 226, tone: 'gold'});
    g.say(on(s, 13), 320, 338, 'So you can take shuffles out of any polynomial, one after the other, until nothing is left. There is exactly **one** way to do it.', {w: 600, size: 19, tone: 'green'});
  }],
  /* 7 */ [23, 'Multiply and sort', (g, s) => {
    g.say(on(s, .3), 320, 34, 'Try a square: $\\ \\mathfrak S_{132}\\cdot\\mathfrak S_{132}=(x_1+x_2)^2$', {tone: 'bare', size: 21, w: 610});
    const T = [['x₁²', 0], ['x₁x₂', 1], ['x₁x₂', 0], ['x₂²', 0]], k = go(s, 6, 8); T.forEach(([t, c], i) => g.fade(on(s, 1.6 + i * .5), () => { const x = mix(140 + i * 120, c ? 120 : 300 + [0, 0, 1, 2][i] * 112, k), y = mix(110, 186, k); g.box(x - 48, y - 24, 96, 48, ...HUES[k > .5 ? (c ? 2 : 1) : 0], 9, 2.8); g.text(x, y, t, 23); }));
    g.say(on(s, 8.4), 120, 244, '$\\mathfrak S_{231}$', {tone: 'blue', size: 22}); g.say(on(s, 9.4), 412, 244, '$\\mathfrak S_{1423}$', {tone: 'gold', size: 22}); g.say(on(s, 9.4), 320, 302, 'For the second one we need a fourth number. That’s fine.', {tone: 'bare', size: 18.5, w: 600});
    g.say(on(s, 14), 320, 368, '$\\mathfrak S_{132}\\cdot\\mathfrak S_{132}=1\\cdot\\mathfrak S_{231}+1\\cdot\\mathfrak S_{1423}$', {w: 580, size: 22.5, tone: 'green'});
  }],
  /* 8 */ [22, 'The mystery numbers', (g, s) => {
    g.say(on(s, .3), 320, 60, '$\\displaystyle\\mathfrak S_u\\,\\mathfrak S_v=\\sum_w c^{\\,w}_{uv}\\,\\mathfrak S_w$', {w: 480, size: 27, tone: 'gold'});
    g.say(on(s, 3), 148, 160, '$u$ and $v$: the two shuffles we multiply', {w: 250, to: [240, 76], bend: -8}); g.say(on(s, 6.6), 478, 160, '$c^{\\,w}_{uv}$: how often $\\mathfrak S_w$ comes out', {w: 270, tone: 'blue', to: [384, 80], bend: 10});
    g.say(on(s, 10.6), 320, 238, 'Often it is 0 or 1. But look at this one, with six numbers:', {tone: 'bare', size: 19, w: 600}); g.say(on(s, 12), 320, 298, '$\\mathfrak S_{135246}\\cdot\\mathfrak S_{135246}=\\dots+\\mathbf 2\\cdot\\mathfrak S_{246135}+\\dots$', {w: 600, size: 22, tone: 'green'}); g.say(on(s, 16.6), 320, 374, 'Two. But two of **what**?', {w: 420, size: 22, tone: 'red'});
  }],
  /* 9 */ [25, 'The mystery numbers', (g, s) => {
    const A = [[50, 300], [300, 118]], B = [[62, 112], [306, 306]], pt = ([p, q], t) => [mix(p[0], q[0], t), mix(p[1], q[1], t)], far = (p, q, e) => [[p[0] + (p[0] - q[0]) * e, p[1] + (p[1] - q[1]) * e], [q[0] + (q[0] - p[0]) * e, q[1] + (q[1] - p[1]) * e]];
    const ts = [[.06, .1], [.26, .34], [.72, .62], [.95, .9]]; ts.forEach(([a, b], i) => g.grow(far(pt(A, a), pt(B, b), i === 1 || i === 2 ? .5 : .14), go(s, 1 + i * .7, 2 + i * .7), C.teal, 5.5)); [A, B].forEach((l, i) => { g.grow(l, go(s, 8 + i * 1.4, 9.2 + i * 1.4), C.rust, 5.5); ts.forEach(t => g.fade(on(s, 9 + i * 1.4), () => g.disc(...pt(l, t[i]), 7, C.gold, C.brown, 2.6))); });
    g.say(on(s, .3), 320, 32, 'Geometry knows an answer. Take four lines in space.', {tone: 'bare', size: 20.5, w: 600});
    g.say(on(s, 4), 484, 104, 'How many lines touch **all four** of them?', {w: 280}); g.say(on(s, 8), 484, 178, 'Usually exactly **2**, when you count in the right way.', {w: 280, tone: 'gold'}); g.say(on(s, 12.4), 484, 262, 'The same 2 stands in front of $\\mathfrak S_{3412}$ in $\\mathfrak S_{1324}$ times itself, four times.', {w: 280, tone: 'blue'});
    g.say(on(s, 18), 320, 384, 'So every $c^{\\,w}_{uv}$ counts meeting places in some space. That’s why it is **never negative**.', {w: 590, size: 19, tone: 'green'});
  }],
  /* 10 */ [24, 'What do they count?', (g, s) => {
    g.say(on(s, .3), 320, 32, 'But we can’t list meeting places. We want something to count by hand.', {tone: 'bare', size: 18.5, w: 626});
    WORDS.forEach((w, q) => g.fade(on(s, 3 + q * 2.4), () => { const x = 52 + q * 170, y = 92; [2, 1, 0].forEach((v, i) => span(v).forEach(j => g.box(x + j * 40, y + i * 40, 38, 38, C.paper, C.line, 4, 1.8))); [...w].forEach((d, i) => { const l = [2, 1, 0][i]; card(g, x + l * 40 + 19, y + i * 40 + 19, 38, d, ...HUES[1], C.ink, 21); }); }));
    g.say(on(s, 2), 500, 104, 'For shuffles with only one drop there is a famous rule.', {w: 260}); g.say(on(s, 8), 500, 196, 'Fill boxes with 1, 1, 2. Going down, there are never more 2s than 1s.', {w: 260, tone: 'gold'});
    g.say(on(s, 11.4), 170, 250, 'Two ways. That’s our 2!', {w: 280, tone: 'green'}); g.say(on(s, 15), 320, 322, 'It is called the **Littlewood–Richardson rule**.', {w: 560, size: 19.5, tone: 'blue'}); g.say(on(s, 18.6), 320, 386, 'For some other families there are rules too. For all shuffles? Nobody had one for decades.', {w: 590, size: 18.5, tone: 'red'});
  }],
  /* 11 */ [20, 'What do they count?', (g, s) => {
    years(g, on(s, .2), YEARS, 1); g.say(on(s, .3), 320, 46, 'In 1999 Richard **Stanley** put it on his list, as Problem 11:', {w: 600, size: 20, tone: 'bare'});
    g.say(on(s, 2.6), 320, 134, 'Find objects that you can count, so that their number is $\\,c^{\\,w}_{uv}$, for all $u,v,w$.', {w: 540, size: 22, tone: 'gold'}); g.say(on(s, 8), 320, 230, 'Then everybody would see why $\\ c^{\\,w}_{uv}\\ge0$, without geometry.', {w: 560, size: 20, tone: 'green'}); g.say(on(s, 12.6), 320, 312, 'The question itself is older. People had asked it since the 1980s.', {w: 560, size: 19});
  }],
  /* 12 */ [21, 'What do they count?', (g, s) => {
    g.say(on(s, .3), 320, 32, 'Why is it so hard?', {tone: 'big', size: 22, w: 500});
    g.say(on(s, 1.4), 320, 92, 'A computer finds each number quickly enough. But on the way it adds **and subtracts**.', {w: 580, size: 19.5}); g.fade(on(s, 6), () => { [7, -4, 3, -5, 2, -1].forEach((v, i) => { const x = 120 + i * 80; g.box(x - 26, 146, 52, 42, ...HUES[v < 0 ? 4 : 0], 8, 2.6); g.text(x, 167, (v > 0 && i ? '+' : '') + minus(v), 21, v < 0 ? C.red : C.deep); }); });
    g.say(on(s, 7), 320, 222, 'made-up numbers, to show the idea', {tone: 'bare', size: 17, w: 500}); g.say(on(s, 9), 320, 282, 'If you take things away, you can’t point at the ones that are left. Which objects are they?', {w: 580, size: 19.5, tone: 'red'}); g.say(on(s, 14.4), 320, 372, 'We need a rule that sees all the taking away before it happens.', {w: 580, size: 19.5, tone: 'green'});
  }],
  /* 13 */ [19, 'The problem in one picture', (g, s) => {
    g.say(on(s, .2), 320, 34, 'The problem in one picture', {tone: 'big', size: 23, w: 500}); g.fade(on(s, 1), () => { tag(g, '213', 122, 100, HUES[2], .92); g.text(220, 100, '×', 28, C.soft); tag(g, '132', 318, 100, HUES[2], .92); g.text(416, 100, '=', 28, C.soft); g.text(516, 100, '? + ? + …', 27, C.rust); });
    g.say(on(s, 3.4), 320, 176, 'Geometry says: whole numbers, never negative.', {w: 560, size: 20, tone: 'green'}); g.say(on(s, 6.6), 320, 244, 'Stanley asks: **what** do they count?', {w: 560, size: 20, tone: 'gold'});
    g.say(on(s, 10), 320, 340, 'In December 2026 two answers appeared, only days apart. They are new, and not refereed yet. **The next film shows both.**', {w: 580, size: 20, tone: 'blue'});
  }]
]};
});
