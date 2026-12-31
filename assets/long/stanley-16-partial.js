longFilms.add('stanley-16-partial', K => {
const {span, sum, go, mix, between, orders, HUES, C, on} = K;
const title = (g, s, w) => g.say(on(s, .2), 320, 28, w, {tone: 'big', size: 21, w: 610}), lap = (s, a, d) => s < a ? 0 : (s - a) / d % 1, ball = (g, p, r = 9, h = HUES[1]) => g.disc(p[0], p[1], r, ...h, 2.6), run = (g, a, b, k, r, h) => ball(g, [mix(a[0], b[0], k), mix(a[1], b[1], k)], r, h), bob = (s, d = 3) => .5 - .5 * Math.cos(s * 2 * Math.PI / d);
const pick1 = (L, s, d = 1.6) => L[Math.floor(s / d) % L.length], trail = (P, k) => { const n = P.length - 1, i = Math.min(n - 1, Math.floor(k * n)), t = k * n - i; return [mix(P[i][0], P[i + 1][0], t), mix(P[i][1], P[i + 1][1], t)]; };
const B = orders(4), O5 = orders(5), lev = (O, w) => O.all.find(v => v.w === w).h, pairs = (n, k) => k ? span(n).flatMap(i => pairs(i, k - 1).map(r => [...r, i])) : [[]];
// The net between two orders: its lines, and its rings of four lines. fill: which lines light up, ring by ring, if two neighbouring lines light the whole ring.
const net = (O, u, v) => { const V = O.between(u, v), E = O.links.filter(([a, b]) => V.includes(a) && V.includes(b)), nb = w => E.flatMap(([a, b], i) => a === w ? [[b, i]] : b === w ? [[a, i]] : []), rings = []; V.forEach((z, q) => nb(z).forEach(([a, i], x) => nb(z).slice(x + 1).forEach(([b, j]) => nb(a).forEach(([o, k]) => { const m = nb(b).find(r => r[0] === o); if (o !== z && m && V.indexOf(o) > q) rings.push([i, k, m[1], j]); })))); const top = lev(O, v), low = lev(O, u); return {V, E, rings, layers: span(top - low + 1).map(h => V.filter(w => lev(O, w) === low + h))}; };
const fill = (N, F) => { const lit = new Set(F), steps = []; for (;;) { const r = N.rings.find(r => !r.every(e => lit.has(e)) && r.some((e, i) => lit.has(e) && lit.has(r[(i + 1) % 4]))); if (!r) return steps; steps.push([r, r.filter(e => !lit.has(e))]); r.forEach(e => lit.add(e)); } }, works = (N, F) => new Set([...F, ...fill(N, F).flatMap(q => q[1])]).size === N.E.length;
const N4 = net(B, '1324', '3412'), M4 = net(B, '2143', '4231'), around = N => { const L = N.layers.map(l => [...l]), a = [L[1][0]], c = []; const up = w => N.E.filter(e => e[0] === w).map(e => e[1]), down = w => N.E.filter(e => e[1] === w).map(e => e[0]); while (a.length <= L[1].length) { const t = up(a.at(-1)).find(x => L[2].includes(x) && !c.includes(x)); c.push(t); a.push(down(t).find(x => x !== a.at(-1))); if (c.length === L[2].length) break; } return [L[0], a.slice(0, L[1].length), c, L[3]]; };
[N4, M4].forEach(N => { N.layers = around(N); }); const line = (N, a, b) => N.E.findIndex(e => e[0] === a && e[1] === b), BOT = N4.layers[1].map(a => line(N4, '1324', a)), TWO = [BOT[0], BOT[2]], THREE = [BOT[0], BOT[1], BOT[2]], PAIRS = pairs(N4.E.length, 2).map(F => works(N4, F)), STEPS = fill(N4, THREE);
const N5 = net(O5, '13425', '34512'), TOP5 = N5.E.flatMap((e, i) => e[1] === '34512' ? [i] : []), START5 = pairs(TOP5.length, TOP5.length - 2).map(F => F.map(i => TOP5[i])).concat(pairs(N5.E.length, TOP5.length - 2)).find(F => works(N5, F)), STEPS5 = fill(N5, START5), HARD = net(O5, '14325', '45312');
// Switches: each one swaps two neighbouring places, or not. A late swap: the two threads that meet have crossed before.
const play = (n, word, on) => { let w = span(n).map(i => i + 1), late = 0; const seen = word.map((p, i) => { const l = w[p] > w[p + 1]; late += l; if (on[i]) { w = [...w]; [w[p], w[p + 1]] = [w[p + 1], w[p]]; } return l; }); return {end: w.join(''), late, seen}; }, W4 = [1, 0, 2, 1], W3 = [0, 1, 0], masks = n => span(2 ** n).map(m => span(n).map(i => m >> i & 1)), HITS = masks(4).map(m => [m, play(4, W4, m)]).filter(m => m[1].end === '1324'), BAD = masks(3).map(m => [m, play(3, W3, m)]).filter(m => m[1].end === '213');
const has = (w, p) => pairs(w.length, p.length).some(I => { const v = I.map(i => +w[i]); return v.every((x, i) => v.every((y, j) => x < y === p[i] < p[j])); }), EASY = [3, 4, 5].map(n => { const l = orders(n).all.map(v => v.w); return [l.filter(w => !has(w, '3412') && !has(w, '4231')).length, l.length, l.filter(w => !has(w, '321')).length]; });
const spots = (N, x, y, w, h) => { const at = {}; N.layers.forEach((l, r) => l.forEach((v, i) => { at[v] = [x + w * (i + .5) / l.length, y + h * (1 - r / (N.layers.length - 1))]; })); return at; }, draw = (g, N, at, col, z = 15, word = true, hue = () => HUES[0]) => { N.E.forEach((e, i) => { const [c, b] = col(i); g.line([at[e[0]], at[e[1]]], c, b); }); N.V.forEach(v => { const [x, y] = at[v]; if (word) { g.box(x - z * v.length * .38, y - z * .72, z * v.length * .76, z * 1.44, ...hue(v), 6, 2); g.text(x, y + 1, v, z, C.ink, 'center', 700); } else g.disc(x, y, z, ...hue(v), 2.2); }); };
const threads = (g, n, word, on, x, y, u, h, k = 1, mark = 0) => { let w = span(n), rows = [], r = 0; word.forEach((p, i) => { if (rows.length && !rows.at(-1).some(q => Math.abs(q[0] - p) < 2)) rows.at(-1).push([p, i]); else rows.push([[p, i]]); }); const P = span(n).map(i => [[x + i * u, y - 14]]); rows.forEach((R, t) => { const y0 = y + t * h; w.forEach((v, i) => { const q = R.find(q => q[0] === i || q[0] === i - 1), side = q && q[0] === i ? 1 : -1; P[v].push([x + i * u, y0]); if (q) P[v].push([x + (i + side * (on[q[1]] ? .5 : .36)) * u, y0 + h / 2]); }); R.forEach(([p, i]) => { if (on[i]) [w[p], w[p + 1]] = [w[p + 1], w[p]]; }); w.forEach((v, i) => P[v].push([x + i * u, y0 + h])); }); w.forEach((v, i) => P[v].push([x + i * u, y + rows.length * h + 14])); rows.forEach((R, t) => R.forEach(([p, i]) => g.disc(x + (p + .5) * u, y + (t + .5) * h, 15, ...(on[i] ? HUES[1] : [C.paper, C.line]), 2.4))); P.forEach((p, v) => { const m = Math.max(1, Math.ceil(k * (p.length - 1))); g.line(p.slice(0, m + 1), HUES[[0, 2, 4, 3][v]][1], 4); g.text(p[0][0], p[0][1] - 13, v + 1, 18, C.ink, 'center', 700); }); w.forEach((v, i) => g.fade(k, () => g.text(x + i * u, y + rows.length * h + 29, v + 1, 19, C.ink, 'center', 700))); if (mark) { const L = play(n, word, on).seen; rows.forEach((R, t) => R.forEach(([p, i]) => { if (L[i]) g.halo(1, x + (p + .5) * u, y + (t + .5) * h, 22, mark, C.red); })); } };
return {name: 'What do these polynomials count? The partial solution', poster: 88, logic: {N4, M4, TWO, THREE, PAIRS, STEPS, N5, TOP5, START5, STEPS5, HARD, HITS, BAD, EASY}, scenes: [
  /* 1 */ [23, 'What is settled', (g, s) => {
    const X = [250, 340, 430, 520], R = [['every pair of orders', [0, 0, 4, 4]], ['special orders on top', [0, 0, 0, 0]]]; ['1', 'q', 'q²', 'q³ …'].forEach((t, i) => g.text(X[i], 84, t, 24, C.ink, 'center', 700)); R.forEach(([t, c], r) => { const y = 130 + r * 72; g.text(108, y, t, 17, C.soft); c.forEach((h, i) => { const k = go(s, 1 + r * 5 + i * .7, 1.7 + r * 5 + i * .7); g.box(X[i] - 38 * k, y - 26 * k, 76 * k || .1, 52 * k || .1, ...HUES[h], 9, 2.8); g.fade(k, () => g.text(X[i], y + 1, h ? '?' : '✓', 27, h ? C.red : C.deep, 'center', 700)); }); }); { const i = Math.floor(s / 1.2) % 8; g.glow(1, X[i % 4] - 42, 100 + Math.floor(i / 4) * 72, 84, 60, s, i < 4 && i > 1 ? C.red : C.rust); }
    g.say(on(s, .2), 320, 28, 'Two orders give a polynomial. What do its numbers count?', {w: 600, tone: 'big', size: 21});
    g.say(on(s, 6), 320, 268, '**Solved:** the number at $q$, for all orders', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 11), 320, 310, '**Solved:** all numbers, if the order on top has no bad pattern', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 16), 320, 352, '**Open:** the numbers at $q^2$, $q^3$ and so on, for every pair', {w: 600, tone: 'red', size: 17.5});
  }],
  /* 2 */ [25, 'A rule for the number at q', (g, s) => {
    const at = spots(N4, 20, 82, 600, 160), h = Math.min(3, Math.floor(s / 1.6)); draw(g, N4, at, () => [C.line, 2.4], 15, true, v => N4.layers.findIndex(l => l.includes(v)) <= (s < 6.4 ? h : 3) ? HUES[v === '3412' || v === '1324' ? 1 : 0] : [C.paper, C.line]); { const e = N4.E[Math.floor(s / 1.1) * 7 % 16]; ball(g, between(at[e[0]], at[e[1]], lap(s, 0, 1.1)), 7, HUES[4]); g.glow(1, at[e[1]][0] - 27, at[e[1]][1] - 14, 54, 28, s); }
    g.say(on(s, .2), 320, 28, 'Take $u=1324$ at the bottom and $v=3412$ on top.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 3), 320, 286, 'Between them there are $8$ more orders. One line up means: swap two numbers.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 9), 320, 342, 'The recipe of Kazhdan and Lusztig gives $P_{u,v}(q)=1+q$.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 14), 320, 394, 'So the number at $q$ is $1$. Can you see it in the net?', {w: 600, tone: 'red', size: 17.5});
  }],
  /* 3 */ [24, 'A rule for the number at q', (g, s) => {
    const p = [[320, 238], [200, 158], [320, 78], [440, 158]], t = s % 6, n = Math.floor(s / 6) % 4, bad = n === 2, a = n === 3 ? 2 : n === 1 ? 1 : 0, first = bad ? [0, 2] : [a, (a + 1) % 4]; span(4).forEach(i => { const q = p[(i + 1) % 4]; g.line([p[i], q], C.line, 5); const on = first.includes(i), k = on ? go(t, .3, 1) : bad ? 0 : go(t, 2, 3.4); if (k > 0) g.line([p[i], [mix(p[i][0], q[0], k), mix(p[i][1], q[1], k)]], on ? C.brown : C.red, 8); if (!on && !bad && t > 2) ball(g, [mix(p[i][0], q[0], k), mix(p[i][1], q[1], k)], 9, HUES[4]); }); p.forEach(q => g.disc(...q, 14, ...HUES[0], 3)); g.halo(1, ...p[bad ? 0 : (a + 1) % 4], 25, s, bad ? C.red : C.rust); g.text(552, 158, bad ? 'nothing' : 'full!', 23, bad ? C.red : C.deep, 'center', 700);
    g.say(on(s, .2), 320, 28, 'A game with rings of four lines', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 2), 320, 290, 'If two lines that meet are lit, the whole ring lights up.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 12), 320, 332, 'Two opposite lines aren’t enough.', {w: 600, tone: 'red', size: 17.5});
    g.say(on(s, 17), 320, 384, 'Choose some lines to start with. Can you light the whole net?', {w: 600, tone: 'blue', size: 17.5});
  }],
  /* 4 */ [28, 'A rule for the number at q', (g, s) => {
    const at = spots(N4, 20, 82, 600, 160), two = s < 9, F = two ? TWO : THREE, q = two ? -1 : (s - 11) / 1.05, done = STEPS.slice(0, Math.max(0, Math.floor(q) + 1)), now = STEPS[Math.floor(q)], lit = new Set([...F, ...done.flatMap(r => r[1])]); draw(g, N4, at, i => F.includes(i) ? [C.brown, 6] : lit.has(i) ? [C.red, 5] : [C.line, 2.2]); if (now && q >= 0) now[1].forEach(i => { const e = N4.E[i]; ball(g, between(at[e[0]], at[e[1]], q % 1), 8, HUES[4]); }); else F.forEach(i => { const e = N4.E[i]; ball(g, between(at[e[0]], at[e[1]], bob(s, 2)), 8, HUES[1]); }); g.glow(1, 548, 68, 84, 28, s, two ? C.red : C.rust); g.text(590, 82, lit.size + ' of 16', 18, lit.size === 16 ? C.deep : C.soft, 'center', 700);
    g.say(on(s, .2), 320, 28, 'Our net has $16$ lines.', {w: 560, tone: 'bare', size: 20.5});
    g.say(on(s, 2, 9), 320, 290, 'Start with two lines: no ring has both. You’re stuck.', {w: 600, tone: 'red', size: 17.5});
    g.say(on(s, 10), 320, 290, 'Start with three lines: now one ring after another lights up.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 21), 320, 342, 'All $16$ lines are lit!', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 5 */ [25, 'A rule for the number at q', (g, s) => {
    const at = spots(N4, 10, 78, 290, 150), k = Math.floor(go(s, 5, 11) * 120); draw(g, N4, at, i => N4.E[i][1] === '3412' ? [C.brown, 6] : [C.line, 2], 11); { const c = Math.floor(s / .9) % 4, a = at[N4.layers[2][c]], b = at['3412']; ball(g, between(b, a, lap(s, 0, .9)), 7, HUES[1]); } PAIRS.forEach((ok, i) => { const x = 330 + i % 15 * 19, y = 92 + Math.floor(i / 15) * 18; g.box(x, y, 16, 15, ...(i < k ? HUES[ok ? 0 : 4] : [C.paper, C.line]), 3, 1.6); }); if (k < 120 && s > 5) g.halo(1, 338 + k % 15 * 19, 100 + Math.floor(k / 15) * 18, 13, s, C.red);
    g.say(on(s, .2), 320, 28, 'Lines at the top minus the smallest start', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.6), 245, 253, '$4$ lines at the top', {w: 290, tone: 'gold', size: 17.5});
    g.say(on(s, 5), 493, 253, '$120$ starts with two lines: all fail', {w: 300, tone: 'red', size: 17.5});
    g.say(on(s, 11), 320, 310, 'So the smallest start has $3$ lines, and $4-3=1$. That’s the number at $q$!', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 16), 320, 366, '**Leonardo Patimo** proved in $2018$: it’s always like this, for all orders.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 20.6), 320, 404, 'A computer check for this film: right for all $189$ pairs with $4$ numbers', {w: 600, tone: 'bare', size: 17});
  }],
  /* 6 */ [26, 'A rule for the number at q', (g, s) => {
    const at = spots(N5, 6, 74, 628, 176), q = (s - 4) / (13 / STEPS5.length), done = STEPS5.slice(0, Math.max(0, Math.floor(q) + 1)), now = s > 4 && STEPS5[Math.floor(q)], lit = new Set([...START5, ...done.flatMap(r => r[1])]); draw(g, N5, at, i => START5.includes(i) ? [C.brown, 5] : lit.has(i) ? [C.red, 3] : [C.line, 1.6], 11, true, v => HUES[v === '34512' || v === '13425' ? 1 : 0]); if (now) now[1].forEach(i => { const e = N5.E[i]; ball(g, between(at[e[0]], at[e[1]], q % 1), 6, HUES[4]); }); else { const e = N5.E[pick1(TOP5, s, .8)]; ball(g, between(at[e[1]], at[e[0]], lap(s, 0, .8)), 7, HUES[1]); } g.glow(1, ...(s < 9 ? [292, 60] : [Math.floor(s / 1.5) % 2 ? 292 : 292, Math.floor(s / 1.5) % 2 ? 60 : 236]), 56, 28, s);
    g.say(on(s, .2), 320, 28, 'A larger net, with $22$ orders of $5$ numbers', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 3), 320, 286, '$6$ lines at the top, but $4$ lines are enough to start: $6-4=2$.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 10), 320, 328, 'And really, here the polynomial is $1+2q$.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 16), 320, 384, 'The lines at the top are always a start, too. So the answer is never below zero!', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 7 */ [25, 'Why does it work?', (g, s) => {
    const E = [[-1, .34], [-.3, -.92], [.36, .88], [.94, -.3]], gap = [1.1 + .5 * Math.sin(s * 1.1), 1.3 + .6 * Math.sin(s * .8 + 1), 1.1 + .5 * Math.sin(s * 1.3 + 2)], val = [0, gap[0], gap[0] + gap[1], sum(gap)], pt = v => { const f = w => [0, 1].map(d => sum([...w].map((c, i) => val[c - 1] * E[i][d]))), a = f(v), b = f('3412'); return [70 + (a[0] - b[0]) * 52, 106 + (a[1] - b[1]) * 15]; }, at = {}; N4.V.forEach(v => { at[v] = pt(v); }); draw(g, N4, at, i => THREE.includes(i) ? [C.brown, 6] : [C.teal, 2.6], 8, false, v => HUES[v === '3412' ? 4 : 0]); g.halo(1, ...at['3412'], 16, s, C.red); gap.forEach((v, i) => { g.line([[500, 110 + i * 46], [610, 110 + i * 46]], C.line, 5); ball(g, [500 + (v - .4) * 70, 110 + i * 46], 9, HUES[1]); });
    g.say(on(s, .2), 320, 28, 'Let the net move, but every line keeps its direction.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 2), 552, 72, '$3$ free lengths', {w: 170, tone: 'gold', size: 17});
    g.say(on(s, 7), 320, 266, 'In a ring, two lines that meet fix the whole ring. That’s the game!', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 12), 320, 323, 'So a start must have at least as many lines as the net has free lengths.', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 17), 320, 390, 'The number at $q$ is the lines at the top minus the free lengths. Matthew Dyer knew that before.', {w: 600, tone: 'gold', size: 17.5});
  }],
  /* 8 */ [23, 'Only the net matters', (g, s) => {
    const A1 = spots(N4, 14, 88, 292, 150), A2 = spots(M4, 334, 88, 292, 150), q = Math.floor(s / .9) % 16, [a, b] = N4.E[q], r = N4.layers.findIndex(l => l.includes(a)), R = N4.layers.findIndex(l => l.includes(b)), a2 = M4.layers[r][N4.layers[r].indexOf(a)], b2 = M4.layers[R][N4.layers[R].indexOf(b)]; draw(g, N4, A1, i => i === q ? [C.red, 6] : [C.line, 2.4], 11); draw(g, M4, A2, i => M4.E[i][0] === a2 && M4.E[i][1] === b2 ? [C.red, 6] : [C.line, 2.4], 11, true, () => HUES[2]); ball(g, between(A1[a], A1[b], lap(s, 0, .9)), 7, HUES[4]); ball(g, between(A2[a2], A2[b2], lap(s, 0, .9)), 7, HUES[4]); g.halo(1, ...A1[b], 24, s); g.halo(1, ...A2[b2], 24, s);
    g.say(on(s, .2), 320, 28, 'Other orders, but the same net', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 3), 320, 272, 'So the number at $q$ is the same: $1$.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 8), 320, 328, '**Grant Barkley**, **Christian Gaetz** and **Thomas Lam**: that’s true for the number at $q$ in all such systems. A $2026$ preprint', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 15), 320, 394, 'A preprint from December $2026$ says: the net even decides **all** the numbers. But it doesn’t say what they count.', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 9 */ [24, 'Special orders on top', (g, s) => {
    const V = [['2 1 4 3 5', 0], ['4 5 3 1 2', [0, 1, 3, 4]], ['3 2 1 5 4', 0], ['5 2 3 4 1', [0, 1, 2, 4]]], n = Math.floor(s / 1.5) % 4; V.forEach(([w, bad], i) => { const v = w.split(' ').map(Number), x = 26 + i * 154, z = 25, k = go(s, .8 + i * .8, 1.6 + i * .8); g.box(x - 4, 72, 5 * z + 8, 5 * z + 8, C.paper, C.line, 6, 2.4); v.forEach((c, j) => { const hot = bad && bad.includes(j) && s > 6; g.disc(x + (j + .5) * z, 76 + (5.5 - c) * z, 10 * k || .1, ...HUES[hot ? 4 : 0], 2.6); }); if (bad && s > 7) g.line(bad.map(j => [x + (j + .5) * z, 76 + (5 - v[j]) * z + z * .5]), C.red, 3, [6, 5]); g.text(x + 62, 224, w, 19, bad && s > 6 ? C.red : C.deep, 'center', 700); if (i === n) g.glow(1, x - 8, 68, 141, 141, s, bad && s > 6 ? C.red : C.rust); });
    g.say(on(s, .2), 320, 28, 'When are **all** the polynomials below an order just $1$?', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 6), 320, 266, 'Not if four of its numbers are ordered like $3412$ or $4231$.', {w: 600, tone: 'red', size: 17.5});
    g.say(on(s, 11), 320, 308, 'All the others are fine: **V. Lakshmibai** and **B. Sandhya**, $1990$', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 16), 320, 360, 'That’s $22$ of the $24$ orders of $4$ numbers and $88$ of the $120$ orders of $5$.', {w: 600, tone: 'blue', size: 17.5});
  }],
  /* 10 */ [26, 'Special orders on top', (g, s) => {
    const M = masks(4), n = Math.floor(s / 1.55) % 16, m = s < 5 ? [1, 1, 1, 1] : M[n], r = play(4, W4, m), k = s < 5 ? go(s, 1, 4) : go(s % 1.55, 0, .9); threads(g, 4, W4, m, 60, 96, 62, 44, k); M.forEach((q, i) => { const x = 330 + i % 4 * 74, y = 78 + Math.floor(i / 4) * 46, e = play(4, W4, q).end, seen = s > 5 + i * .5; g.box(x, y, 68, 38, ...(seen && e === '1324' ? HUES[1] : [C.paper, C.line]), 6, 2); if (seen) g.text(x + 34, y + 20, e, 18, C.ink, 'center', 700); if (s > 5 && i === n) g.glow(1, x, y, 68, 38, s); });
    g.say(on(s, .2), 320, 28, 'Build $3412$ with four switches.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 2), 320, 298, 'On: the two threads cross. Off: they don’t.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 7), 320, 340, 'There are $16$ ways to set the switches. Two of them end at $1324$.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 14), 320, 392, 'These two settings are the things we count for $u=1324$.', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 11 */ [26, 'Special orders on top', (g, s) => {
    HITS.forEach(([m, r], i) => { const x = 70 + i * 312, k = go(s, 1 + i * 3, 3.4 + i * 3); threads(g, 4, W4, m, x, 96, 56, 44, k, s > 8 ? s : 0); g.fade(go(s, 9 + i * 2, 10 + i * 2), () => { g.box(x + 196, 140, 44, 44, ...HUES[r.late ? 4 : 0], 8, 2.8); g.text(x + 218, 163, r.late ? 'q' : '1', 24, C.ink, 'center', 700); }); }); { const i = Math.floor(s / 2) % 2; g.glow(1, 40 + i * 312, 66, 282, 200, s); }
    g.say(on(s, .2), 320, 28, 'The two settings that end at $1324$', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 8), 320, 294, 'Red ring: these two threads have crossed before. That gives one $q$.', {w: 600, tone: 'red', size: 17.5});
    g.say(on(s, 14), 320, 340, 'Add up: $1+q$. That’s the polynomial, and nothing is subtracted!', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 19), 320, 392, '**Sara Billey** and **Gregory Warrington**, $2001$: a rule for **all** the numbers', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 12 */ [25, 'Special orders on top', (g, s) => {
    BAD.forEach(([m, r], i) => { const x = 64 + i * 200, k = go(s, 1 + i * 2, 2.6 + i * 2); threads(g, 3, W3, m, x, 88, 48, 42, k, s > 5 ? s : 0); g.fade(go(s, 6 + i, 7 + i), () => g.text(x + 134, 160, r.late ? 'q' : '1', 26, r.late ? C.red : C.deep, 'center', 700)); }); g.box(446, 88, 168, 60, ...HUES[4], 9, 2.8); g.text(530, 119, 'rule: 1 + q', 21, C.ink, 'center', 700); g.box(446, 166, 168, 60, ...HUES[0], 9, 2.8); g.text(530, 197, 'true: 1', 21, C.ink, 'center', 700); g.glow(1, 446, s % 3 < 1.5 ? 88 : 166, 168, 60, s, s % 3 < 1.5 ? C.red : C.deep);
    g.say(on(s, .2), 320, 28, 'But look at $321$ on top and $213$ below.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 6), 320, 270, 'The switches give one $q$ too many.', {w: 600, tone: 'red', size: 17.5});
    g.say(on(s, 10), 320, 324, 'The rule works if no three numbers go down like $321$, and if four special patterns of $8$ numbers don’t occur.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 18), 320, 390, 'That’s $42$ of the $120$ orders of $5$ numbers. The larger $n$ is, the smaller is the share.', {w: 600, tone: 'gold', size: 17.5});
  }],
  /* 13 */ [25, 'What is left', (g, s) => {
    const at = spots(HARD, 6, 78, 400, 170), q = Math.floor(s / .8) * 11 % HARD.E.length, e = HARD.E[q]; draw(g, HARD, at, i => HARD.E[i][1] === '45312' ? [C.brown, 4] : [C.line, 1.5], 6, false, v => HUES[v === '45312' || v === '14325' ? 1 : 0]); ball(g, between(at[e[0]], at[e[1]], lap(s, 0, .8)), 6, HUES[4]); [['1', '1', 0], ['q', '0', 0], ['q²', '1', 4]].forEach(([a, b, h], i) => { const y = 78 + i * 62, k = go(s, 1.6 + i * 2.4, 2.4 + i * 2.4); g.text(450, y + 25, a, 24, C.ink, 'center', 700); g.fade(k, () => { g.box(490, y, 110, 50, ...HUES[h], 9, 2.8); g.text(545, y + 26, b + (h ? '  ?' : ''), 25, C.ink, 'center', 700); }); if (Math.floor(s / 1.6) % 3 === i) g.glow(1, 490, y, 110, 50, s, h ? C.red : C.rust); });
    g.say(on(s, .2), 320, 28, 'Here the polynomial is $1+q^2$: bottom $14325$, top $45312$.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 7), 320, 282, 'Patimo’s rule gives $0$ for the number at $q$. Right!', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 11), 320, 328, 'But his game only sees the lines of the net. It’s blind to the $1$ at $q^2$.', {w: 600, tone: 'red', size: 17.5});
    g.say(on(s, 17), 320, 384, 'You’d need a game for larger pieces of the net. Nobody has found one.', {w: 600, tone: 'gold', size: 17.5});
  }],
  /* 14 */ [20, 'What is left', (g, s) => {
    const n = Math.floor(s / 1.7) % 4, at = spots(N4, 14, 88, 150, 110); draw(g, N4, at, i => [i % 3 ? C.line : C.red, 2.4], 6, false); threads(g, 4, W4, HITS[0][0], 204, 104, 34, 30); [[400, 'q²'], [540, '?']].forEach(([x, t]) => { g.box(x - 44, 98, 88, 88, ...HUES[4], 10, 3); g.text(x, 143, t, 32, C.red, 'center', 700); }); ['number at q', 'special tops', 'q², q³, …', 'other mirrors'].forEach((t, i) => g.text([89, 255, 400, 540][i], 246, t, 17, i > 1 ? C.red : C.deep)); g.halo(1, [89, 255, 400, 540][n], 143, 34, s, n > 1 ? C.red : C.rust);
    g.say(on(s, .2), 320, 34, 'Where it stands', {w: 560, tone: 'big', size: 21});
    g.say(on(s, 2.4), 172, 288, '**Solved**', {w: 250, tone: 'green', size: 17.5});
    g.say(on(s, 5), 470, 288, '**Open**', {w: 250, tone: 'red', size: 17.5});
    g.say(on(s, 8), 320, 348, 'A counting rule for the higher numbers, and for all systems of mirrors, finite or affine.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 13), 320, 406, 'Patimo’s rule also works for some other systems of mirrors.', {w: 600, tone: 'blue', size: 17.5});
  }],
]};
});
