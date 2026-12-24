longFilms.add('other-04-partial', K => {
const {span, sum, C, go, mix, on, spot, list, chip} = K;
const TAU = 2 * Math.PI, ALPHA = Math.PI / Math.sqrt(6), DIAL = 16 / 25 * ALPHA, STOP = 129 / 200 * ALPHA, f = c => 1 - Math.exp(-c), pc = (v, d = 1) => (100 * v).toFixed(d) + '%', thin = n => String(n).replace(/\B(?=(\d{3})+$)/g, ' ');
// The small example on the circle w = cos u + i sin u: (w + 1/w)² (1 - w)(1 - 1/w)
const small = u => 4 * Math.cos(u) ** 2 * (2 - 2 * Math.cos(u));
// Two long rows and one square, column 1 + 2 + … + m: the product on the circle, and A and B as exact whole numbers.
const wave = m => u => span(m - 1).reduce((v, i) => v * 2 * Math.cos((i + 2) * u / 2), 2 - 2 * Math.cos(u));
const pair = m => { const total = m * (m + 1) / 2 - 1, H = total / 2; let c = Array(total + 1).fill(0n); c[0] = 1n; for (let k = 2; k <= m; k++) for (let i = total; i >= k; i--) c[i] += c[i - k]; const at = j => c[H + j] ?? 0n, F = j => 2n * at(j) - at(j - 1) - at(j + 1), A = F(0), B = 2n * F(0) + F(1) + F(-1); return [m, H, Number(B) / Number(A), String(A), String(B)]; }, PAIRS = [9, 13, 17, 21, 25, 29, 33, 37, 41].map(pair);
const trace = (m, n = 720) => { const F = wave(m), v = span(n + 1).map(i => F(-Math.PI + TAU * i / n)), top = Math.max(...v.map(Math.abs)); return v.map(x => x / top); }, WAVES = {9: trace(9), 29: trace(29, 2400)};
const FAN = [-.9, -.35, .1, .6, 1.1], CHECKED = 1815;
/* ---- drawing ---- */
const axes = (g, x0, y0, x1, y1) => { g.arrow([x0, y0 + 6], [x0, y1], C.line, 3); g.arrow([x0 - 6, y0], [x1, y0], C.line, 3); };
const dial = (g, y = 200) => { const X = c => 60 + c * 520; g.line([[X(0), y], [X(1), y]], C.line, 7); [[0, '0'], [1, '1']].forEach(([c, t]) => { g.disc(X(c), y, 8, C.paper, C.teal, 3); g.text(X(c), y + 30, t, 18, C.soft); }); return X; };
return {name: 'Do Watts’ block rows reach 63.2% minus signs? What is known', poster: 125, logic: {ALPHA, DIAL, STOP, f, small, PAIRS, wave, FAN, CHECKED}, scenes: [
  /* 1 */ [21, 'What is known', (g, s) => {
    g.say(on(s, .3), 320, 36, 'Can block rows come close to $63.2\\%$ minus signs?', {w: 610, size: 20.5, tone: 'bare'});
    list(g, s, [[['Close cousins of these rows', 'reach about 56%'], true], [['If the sign rule holds,', '63.2% follows'], true], [['The sign rule itself'], false]], {x: 46, y: 112, gap: 100, from: 1.8, each: 4, size: 18.5});
    g.say(on(s, 2.2), 512, 112, 'Proved in a preprint by **Simon Watts**, and checked in Lean 4.', {w: 236, tone: 'green'}); g.say(on(s, 6.2), 512, 212, 'Checked too. Lean 4 is a program that tests every step of a proof.', {w: 236, tone: 'green'}); g.say(on(s, 10.2), 512, 312, 'A written argument exists, but it isn’t confirmed. This is **open**.', {w: 236, tone: 'red'});
    g.say(on(s, 15.5), 200, 392, 'Let’s look at the idea behind it.', {w: 320, tone: 'gold'});
  }],
  /* 2 */ [24, 'Step 1: an average', (g, s) => {
    const A = [120, 200], B = [306, 200], R = 66, n = 12, t = go(s, 2, 6); [A, B].forEach(([x, y]) => g.disc(x, y, R, null, C.line, 2.5)); span(n).forEach(i => { const k = go(s, 2 + i * .25, 2.4 + i * .25), p = spot(...A, R, i, n); g.fade(k, () => g.arrow(A, p, HUE(i), 3)); }); span(n).forEach(i => { const k = go(s, 9 + i * .1, 9.4 + i * .1); g.fade(k, () => g.arrow(B, [B[0] + R, B[1]], C.deep, 4)); });
    g.fade(go(s, 5.6, 6.2), () => { g.text(A[0], 296, 'w, w², 1/w, …', 19, C.ink); g.text(A[0], 324, 'average 0', 20, C.red); }); g.fade(go(s, 10.4, 11), () => { g.text(B[0], 296, 'the number 1', 19, C.ink); g.text(B[0], 324, 'average 1', 20, C.deep); });
    g.say(on(s, .3), 320, 36, 'First idea: a constant term is an **average**.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'Let $w$ walk once around a circle of radius 1. All directions cancel, so its average is $0$.', {tone: 'blue'}], [9, 'A number without $w$ doesn’t move. It keeps its full value.', {tone: 'green'}], [14, 'So average a long sum over the circle: only the **constant term** survives.', {tone: 'gold'}]], {x: 516, top: 84, w: 228, gap: 14});
  }],
  /* 3 */ [23, 'Step 1: an average', (g, s) => {
    const X = u => 210 + u / Math.PI * 160, Y = v => 316 - v * 12.6, pts = span(121).map(i => { const u = -Math.PI + TAU * i / 120; return [X(u), Y(small(u))]; }); axes(g, 46, 316, 392, 92); g.grow(pts, go(s, 5, 9), C.blue, 4); g.fade(go(s, 11, 11.6), () => { g.fade(.35, () => g.box(X(-Math.PI), Y(4), X(Math.PI) - X(-Math.PI), 316 - Y(4), C.gold, null, 0)); g.line([[X(-Math.PI), Y(4)], [X(Math.PI), Y(4)]], C.brown, 3, [6, 7]); g.text(X(0), Y(4) - 16, 'average 4', 20, C.brown); }); g.text(210, 340, 'the place of w on the circle', 17, C.soft, 'center', 500);
    g.say(on(s, .3), 320, 36, 'Try it on a small example: the shape $2+2+1$.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[1.5, '$\\left(w+\\tfrac1w\\right)^{\\!2}(1-w)\\left(1-\\tfrac1w\\right)$', {tone: 'blue', size: 17}], [5, 'On the circle this product becomes a curve.'], [11, 'Its average height is $4$. And that is the constant term $A=4$!', {tone: 'gold'}], [16.5, 'So we can study a **curve** and forget the long sum.', {tone: 'green'}]], {x: 516, top: 80, w: 230, gap: 14});
  }],
  /* 4 */ [24, 'Step 2: the centre counts', (g, s) => {
    const k = s < 10 ? go(s, 4.5, 8.5) : 1 - go(s, 11, 13.5); let p = [60, 200]; FAN.forEach((a, i) => { const u = a * k * 1.5, q = [p[0] + 62 * Math.cos(u), p[1] - 62 * Math.sin(u)]; g.arrow(p, q, [C.rust, C.blue, C.teal, C.plum, C.red][i], 5); p = q; }); const long = Math.hypot(p[0] - 60, p[1] - 200) / 62; g.fade(go(s, 2, 2.5), () => { g.line([[60, 336], [60 + 62 * long, 336]], C.brown, 6); g.text(60, 364, 'length of the sum: ' + long.toFixed(1), 19, C.brown, 'left'); });
    g.say(on(s, .3), 320, 36, 'Second idea: with $r$ variables, each one is a direction.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[1.6, 'The product contains sums $z_1^k+\\cdots+z_r^k$. Here are $r=5$ arrows in a row.', {tone: 'blue'}], [5, 'If the directions differ, the chain curls up. The sum is short.', {tone: 'red'}], [11, 'If they all agree, it has the full length $r$.', {tone: 'green'}], [16.5, 'A column with many parts multiplies many such sums. So agreeing wins by far.', {tone: 'gold'}]], {x: 516, top: 72, w: 230, gap: 12});
  }],
  /* 5 */ [24, 'Step 2: the centre counts', (g, s) => {
    [[9, 176, C.blue, 2], [29, 332, C.deep, 10]].forEach(([m, y, col, a]) => { const v = WAVES[m], n = v.length - 1; g.line([[36, y], [394, y]], C.line, 2); g.grow(v.map((h, i) => [36 + 358 * i / n, y - h * 78]), go(s, a, a + 3), col, 3); g.fade(go(s, a, a + .5), () => g.text(m < 20 ? 215 : 34, y - (m < 20 ? 40 : 34), 'column 1+2+⋯+' + m, 16.5, C.ink, m < 20 ? 'center' : 'left')); }); g.fade(go(s, 14, 14.6), () => g.glow(1, 193, 246, 44, 92, s));
    g.say(on(s, .3), 320, 36, 'Watch it for two long rows and one last square.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[2, 'With few parts there are big waves far from the centre. They spoil the result.', {tone: 'red'}], [10, 'With 29 different parts nearly everything sits in the **centre**.', {tone: 'green'}], [15.5, 'There the two directions almost agree, and the curve is positive.', {tone: 'gold'}]], {x: 520, top: 84, w: 222, gap: 14});
  }],
  /* 6 */ [24, 'Step 2: the centre counts', (g, s) => {
    g.say(on(s, .3), 320, 36, 'Now compare $A$ with $B$.', {w: 610, size: 20.5, tone: 'bare'});
    g.say(on(s, 1.8), 170, 106, '$A$ is the average of the product $F$.', {w: 280, tone: 'blue'}); g.say(on(s, 4.8), 470, 106, '$B$ is the average of $Q\\cdot F$ with\n$Q=|z_1+\\cdots+z_r|^2$.', {w: 300, tone: 'blue'});
    span(5).forEach(i => { const k = go(s, 9 + i * .25, 9.6 + i * .25); g.fade(k, () => g.arrow([140 + i * 62, 212 + i * 0], [200 + i * 62, 212], [C.rust, C.blue, C.teal, C.plum, C.red][i], 5)); }); g.fade(go(s, 10.6, 11.2), () => { g.span(1, [140, 240], [450, 240]); g.text(295, 264, 'full length r', 19, C.rust); });
    g.say(on(s, 12.4), 530, 224, 'In the centre\n$Q\\approx r^2$.', {w: 170, tone: 'gold', size: 19.5});
    g.say(on(s, 15.6), 320, 330, '$F$ lives almost only in the centre $\\ \\Rightarrow\\ B\\approx r^2A$', {w: 580, size: 20.5, tone: 'green'});
    g.say(on(s, 19.4), 320, 394, 'That is exactly the sign rule: the limit for the ones is $r^2$.', {w: 600, size: 18.5, tone: 'bare'});
  }],
  /* 7 */ [24, 'Step 2: the centre counts', (g, s) => {
    const X = i => 74 + i * 37.5, Y = v => 316 - v * 50; axes(g, 46, 316, 396, 84); [1, 2, 3].forEach(v => { g.line([[46, Y(v)], [390, Y(v)]], C.faint, 1.5); g.text(32, Y(v), v, 17, C.soft); }); g.text(32, Y(4), 4, 18, C.red); g.line([[46, Y(4)], [390, Y(4)]], C.red, 2.5, [5, 8]); PAIRS.forEach(([m, , q], i) => { const k = go(s, 5 + i * .7, 5.6 + i * .7); g.text(X(i), 338, m, 17, C.soft); g.fade(k, () => { g.disc(X(i), Y(q), 7, C.gold, C.brown, 2.5); }); if (i) g.grow([[X(i - 1), Y(PAIRS[i - 1][2])], [X(i), Y(q)]], k, C.gold, 2.5); }); g.text(216, 364, 'the column 1 + 2 + ⋯ + m', 17, C.soft, 'center', 500); g.text(58, 74, 'B / A', 19, C.ink, 'left');
    g.say(on(s, .3), 320, 36, 'A true test with $r=2$: two long rows and one square.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[1.8, 'For these columns $A$ and $B$ can be computed exactly.', {tone: 'blue'}], [5, 'First $B/A$ jumps around.', {tone: 'red'}], [9, 'Then it settles at $4$. And $4=r^2$!', {tone: 'green', size: 19.5}], [14, 'So the mechanism is real. But in the conjecture $r$ **grows** together with $n$.', {tone: 'gold'}]], {x: 522, top: 78, w: 220, gap: 14});
  }],
  /* 8 */ [24, 'Step 3: what is proved', (g, s) => {
    const cx = 200, cy = 210; g.fade(go(s, 1.6, 2.2), () => { g.box(40, 96, 330, 230, C.sand, C.rust, 14, 2); }); g.fade(go(s, 5.6, 6.2), () => { g.disc(cx, cy, 56, C.mint, C.teal, 3.5); g.text(cx, cy - 8, 'centre', 19, C.deep); g.text(cx, cy + 16, 'gives M > 0', 17, C.deep); }); g.fade(go(s, 10, 10.6), () => { g.text(cx, 122, 'everything outside', 18, C.brown); g.text(cx, 304, 'must be tiny', 18, C.brown); });
    g.say(on(s, .3), 320, 36, 'A proof needs two estimates.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'The box stands for all directions of all $r$ variables.'], [5.6, 'The centre must give a **positive** main part $\\mathcal M$.', {tone: 'green'}], [10, 'The rest is much larger as a region. Its sum must still be tiny.', {tone: 'gold'}], [15.5, 'Both estimates are proved for the cousin rows. Lean 4 checked the whole proof.', {tone: 'blue'}]], {x: 516, top: 74, w: 230, gap: 13});
  }],
  /* 9 */ [24, 'Step 3: what is proved', (g, s) => {
    const X = c => 62 + c * 290, Y = v => 326 - v * 330; axes(g, 62, 326, 392, 88); g.text(210, 372, 'the dial γ', 17.5, C.soft, 'center', 500); g.text(72, 80, 'share of minus signs', 17, C.soft, 'left', 500); [0, 1].forEach(c => g.text(X(c), 346, c, 16.5, C.soft)); g.line(span(61).map(i => [X(i / 60), Y(f(i / 60))]), C.blue, 3, [3, 8]); g.fade(go(s, 5.5, 6), () => { g.line([[X(DIAL), 326], [X(DIAL), Y(f(DIAL))]], C.brown, 2.5, [5, 7]); g.disc(X(DIAL), Y(f(DIAL)), 9, C.gold, C.brown, 3); g.text(X(DIAL) - 16, Y(f(DIAL)) - 14, pc(f(DIAL)), 20, C.brown, 'right', 700); g.text(X(DIAL), 346, DIAL.toFixed(2), 16.5, C.brown); });
    g.say(on(s, .3), 320, 36, 'Theorem A of the preprint', {tone: 'big', size: 22, w: 500});
    g.stack(s, [[1.6, 'The cousin rows have about $0.8\\sqrt[4]{n}$ long rows. That means $r^2\\approx0.64\\sqrt n$.', {tone: 'blue'}], [5.5, 'On our dial this is $\\gamma\\approx0.82$. So the share of minus signs tends to $55.99\\%$.', {tone: 'gold'}], [12, 'They are built by a slightly different recipe. The paper doesn’t claim that they are the **same** rows.', {tone: 'red'}], [18.5, 'So this isn’t a case of the conjecture, only a close cousin.']], {x: 516, top: 72, w: 234, gap: 12});
  }],
  /* 10 */ [23, 'Step 3: what is proved', (g, s) => {
    g.say(on(s, .3), 320, 36, 'The step from the sign rule to $63.2\\%$', {w: 610, size: 20.5, tone: 'bare'});
    [['sign rule for γ', C.sand, C.rust, 1.6], ['a share for γ', C.mint, C.teal, 4.6], ['γ close to 1', C.sky, C.blue, 8.6], ['almost 63.2%', C.gold, C.brown, 11.6]].forEach(([t, a, b, at], i) => { const x = 88 + i * 155; g.fade(go(s, at, at + .5), () => { g.box(x - 66, 112, 132, 60, a, b, 10, 2.5); g.text(x, 143, t, 17.5, C.ink); }); if (i) g.fade(go(s, at - .5, at), () => g.arrow([x - 88, 142], [x - 69, 142], C.rust, 4)); });
    g.say(on(s, 5.2), 170, 236, 'Columns with fewer than $\\gamma\\cdot s$ ones have this share. That part is counting.', {w: 300, tone: 'green'}); g.say(on(s, 12), 482, 236, 'It is enough to know the rule for rows whose dial comes close to $1$.', {w: 286, tone: 'blue'});
    g.fade(go(s, 16.4, 17), () => g.tick(74, 344, 13)); g.say(on(s, 16.4), 336, 344, 'Lean 4 has checked this **if–then** step completely. What is missing is only the “if”.', {w: 480, tone: 'gold'});
  }],
  /* 11 */ [24, 'What is still open', (g, s) => {
    const X = dial(g, 190); g.fade(go(s, 1.6, 2.2), () => { g.disc(X(DIAL), 190, 11, C.gold, C.brown, 3); g.text(X(DIAL) - 6, 156, DIAL.toFixed(3), 19, C.brown, 'right'); }); g.fade(go(s, 6, 6.6), () => { g.line([[X(STOP) + 6, 160], [X(STOP) + 6, 220]], C.red, 4); g.text(X(STOP) + 14, 146, STOP.toFixed(3), 19, C.red, 'left'); }); g.fade(go(s, 12, 13), () => g.line([[X(STOP) + 12, 190], [X(1) - 10, 190]], C.red, 7, [2, 12]));
    g.say(on(s, .3), 320, 40, 'Why not simply turn the dial up?', {w: 610, size: 20.5, tone: 'bare'});
    g.say(on(s, 2.2), 180, 102, 'Here the cousin rows stand.', {w: 280, tone: 'gold'});
    g.say(on(s, 6.4), 160, 292, 'The proof uses an estimate that needs $r^2\\le0.645\\sqrt n$. This line is just above $0.82$.', {w: 280, tone: 'red'}); g.say(on(s, 12.4), 480, 292, 'Beyond it the same estimate **fails**. You need a better one.', {w: 270, to: [536, 208], bend: 6, tone: 'blue'});
    g.say(on(s, 17.4), 320, 384, 'A failed estimate is no counterexample. The sign rule may still be true there.', {w: 590, tone: 'green'});
  }],
  /* 12 */ [23, 'What is still open', (g, s) => {
    g.say(on(s, .3), 320, 36, 'For **every** dial setting below 1, some pieces are ready.', {w: 610, size: 20, tone: 'bare'});
    list(g, s, [[['The rows exist,', 'and the recipe is unique'], true], [['Almost all columns', 'behave as they should'], true], [['The centre and the outside'], false]], {x: 46, y: 112, gap: 92, from: 1.6, each: 4, size: 18.5});
    g.say(on(s, 2), 512, 112, 'Checked in Lean 4.', {w: 236, tone: 'green'}); g.say(on(s, 6), 512, 204, 'Checked in Lean 4: it is Lemma 3 of the paper.', {w: 236, tone: 'green'}); g.say(on(s, 10), 512, 300, 'Only a written argument. Neither Lean nor a referee has checked it.', {w: 236, tone: 'red'});
    g.say(on(s, 15.5), 320, 388, 'The paper itself says that this part remains open.', {w: 580, tone: 'gold'});
  }],
  /* 13 */ [21, 'What is still open', (g, s) => {
    g.fade(go(s, 1.6, 2.2), () => { g.text(200, 150, thin(CHECKED), 52, C.deep, 'center', 700); g.text(200, 194, 'small cases, up to n = 12', 18, C.soft, 'center', 500); }); g.fade(go(s, 4, 4.6), () => { g.text(200, 256, 'D · χ = f₁ A − B', 24, C.ink); g.tick(330, 256, 12); });
    g.say(on(s, .3), 320, 36, 'What did this site check itself?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'The **formula** was compared with the usual rule for the table. It was right every time.', {tone: 'green'}], [7.5, 'But the sign rule is about huge $n$. Small tables don’t show it yet.', {tone: 'red'}], [12.5, 'So only a proof can settle it.', {tone: 'gold'}]], {x: 512, top: 88, w: 236, gap: 16});
  }],
  /* 14 */ [20, 'What is still open', (g, s) => {
    g.say(on(s, .2), 320, 34, 'Where it stands', {tone: 'big', size: 23, w: 500}); const X = dial(g, 104); g.fade(go(s, 1, 1.5), () => { g.disc(X(DIAL), 104, 11, C.gold, C.brown, 3); g.text(X(DIAL), 72, pc(f(DIAL)), 19, C.brown); }); g.fade(go(s, 8, 8.5), () => { g.disc(X(1), 104, 11, C.paper, C.red, 3); g.text(X(1), 72, pc(f(1)), 19, C.red); });
    g.say(on(s, 1.4), 170, 208, '**Proved** (preprint, checked in Lean): cousin rows with about $56.0\\%$ minus signs.', {w: 300, tone: 'green'}); g.say(on(s, 4.8), 474, 208, '**Also checked:** if the sign rule holds near $\\gamma=1$, then nearly $63.2\\%$ is reached.', {w: 300, tone: 'blue'});
    g.say(on(s, 8.6), 320, 306, '**Open:** the sign rule for the block rows, for every $\\gamma$ between 0 and 1.', {w: 560, tone: 'red', size: 19.5}); g.say(on(s, 13), 320, 384, 'So nobody knows yet whether $63.2\\%$ is really reached.', {w: 560, tone: 'gold'});
  }]
]};
function HUE(i) { return ['#c17f25', '#3b6fb5', '#36776e', '#7d5a9e', '#c0501f', '#89561a'][i % 6]; }
});
