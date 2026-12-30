longFilms.add('opac-016-partial', K => {
const {span, sum, go, mix, spot, card, chip, years, C, HUES, on, bars} = K;
const title = (g, s, w) => g.say(on(s, .2), 320, 28, w, {tone: 'big', size: 21, w: 610}), lap = (s, a, d) => s < a ? 0 : (s - a) / d % 1, ball = (g, p, r = 9, h = HUES[1]) => g.disc(p[0], p[1], r, ...h, 2.6), run = (g, a, b, k, r, h) => ball(g, [mix(a[0], b[0], k), mix(a[1], b[1], k)], r, h), bob = (s, d = 3) => .5 - .5 * Math.cos(s * 2 * Math.PI / d);
const pick1 = (L, s, d = 1.6) => L[Math.floor(s / d) % L.length], trail = (P, k) => { const n = P.length - 1, i = Math.min(n - 1, Math.floor(k * n)), t = k * n - i; return [mix(P[i][0], P[i + 1][0], t), mix(P[i][1], P[i + 1][1], t)]; };
const valleys = n => span(2 ** (n - 1)).map(m => { const l = [], r = []; for (let v = 2; v <= n; v++) (m >> (v - 2) & 1 ? l : r).push(v); return [...l.reverse(), 1, ...r]; });
const rings = w => { const seen = new Set(), out = []; w.forEach((_, i) => { if (seen.has(i)) return; const c = []; for (let j = i; !seen.has(j); j = w[j] - 1) { seen.add(j); c.push(j + 1); } out.push(c); }); return out; };
const table = n => { const o = {}; valleys(n).forEach(w => { const k = rings(w).map(c => c.length).sort((a, b) => b - a).join('+'); (o[k] ??= Array(n).fill(0))[w.indexOf(1)]++; }); return o; };
// The second way to count: subsets of 1 ... n−1 whose sum leaves the remainder 1.
const subsets = n => span(2 ** (n - 1)).map(m => span(n - 1).filter(i => m >> i & 1).map(i => i + 1)), good = n => subsets(n).filter(q => sum(q) % n === 1);
const ONE = Object.fromEntries(span(11).map(i => [i + 1, table(i + 1)[String(i + 1)]])), V6 = valleys(6).filter(w => rings(w).length === 1), G6 = good(6).sort((a, b) => a.length - b.length || a[0] - b[0]), PASCAL = n => { let r = [1]; for (let i = 1; i < n; i++) r = [1, ...r.slice(1).map((v, j) => v + r[j]), 1]; return r; };
const PAIRS7 = span(7).map(v => subsets(7).filter(q => q.length === 2 && sum(q) % 7 === v)), C12 = table(12), ONE12 = C12['12'], P12 = PASCAL(12), FIX12 = ONE12.map((v, k) => v * 12 - P12[k]), HALF = (() => { const b = []; ONE[9].forEach((v, i) => b.push(v - (b[i - 1] || 0))); return b; })();
const mult = (p, q) => { const r = Array(p.length + q.length - 1).fill(0); p.forEach((a, i) => q.forEach((b, j) => { r[i + j] += a * b; })); return r; }, TWO = [6, 3], PROD = mult(mult(ONE[6], ONE[3]), [1, 1]), REAL = table(9)['6+3'], SAME = C12['4+4+4'], NAIVE = mult(mult(mult(ONE[4], ONE[4]), ONE[4]), [1, 2, 1]), FAMS = Object.keys(C12);
const hill = (g, a, x, y, z, h, top, k = 1, hue = HUES[0], o = {}) => a.forEach((v, i) => { const t = Math.max(1.5, h * v / top * (typeof k === 'function' ? k(i) : k)); g.box(x + i * z, y - t, z - Math.max(2, z * .1), t, ...hue, z > 14 ? 4 : 1, z > 14 ? 2.4 : 1.2); if (o.v) g.text(x + (i + .45) * z, y - t - 12, v, o.v); if (o.n) g.text(x + (i + .45) * z, y + 14, i, o.n, C.soft); });
const crest = (a, x, y, z, h, top, t) => { const u = t * (a.length - 1), i = Math.min(a.length - 2, Math.floor(u)), v = mix(a[i], a[i + 1], u - i); return [x + (u + .45) * z, y - h * v / top - 10]; };
const sky = (g, w, x, y, z, h, hue = HUES[0]) => w.forEach((v, i) => g.box(x + i * z, y - v * h, z - 2, v * h, ...(v === 1 ? HUES[1] : hue), 2, 1.6));
const clock = (g, n, cx, cy, r, hot) => { g.disc(cx, cy, r, null, C.line, 3); span(n).forEach(i => { const p = spot(cx, cy, r, i, n); chip(g, ...p, 17, i, i === hot ? C.gold : C.paper, i === hot ? C.brown : C.teal); }); };
return {name: 'One loop, one hill: the partial solution', poster: 16, logic: {ONE, V6, G6, PAIRS7, ONE12, P12, FIX12, HALF, PROD, REAL, SAME, NAIVE, FAMS: FAMS.map(k => [k, C12[k]])}, scenes: [
  /* 1 */ [22, 'What is settled', (g, s) => {
    const a = ONE[9], x = 98, y = 318, z = 50; g.line([[80, y + 1], [560, y + 1]], C.line, 3); hill(g, a, x, y, z, 210, 8, i => go(s, .8 + i * .4, 1.6 + i * .4), HUES[0], {v: s > 5 ? 19 : 0, n: 16}); if (s > 5.4) { const p = crest(a, x, y, z, 210, 8, bob(s - 5.4, 9)); ball(g, p, 10, HUES[4]); g.halo(1, ...p, 16, s); }
    g.say(on(s, .2), 320, 30, 'Up once, down once: a single hill', {w: 600, tone: 'big', size: 21});
    g.say(on(s, 2), 110, 96, 'One bar for each $k$: how many **valleys** go down $k$ times?', {w: 190, tone: 'blue', size: 17.5});
    g.say(on(s, 9), 530, 122, 'Only shuffles with **one loop** are counted here.', {w: 190, tone: 'gold', size: 17.5});
    g.say(on(s, 13.4), 320, 384, 'For one loop, of any length, it is **proved**: always one hill.', {w: 600, tone: 'green', size: 19});
  }],
  /* 2 */ [24, 'What is settled', (g, s) => {
    const w = V6[Math.floor(s / 6) % V6.length], c = rings(w)[0], t = (s % 6) / 6, x = 44, y = 250, z = 44; w.forEach((v, i) => { g.box(x + i * z, y - v * 26, z - 6, v * 26, ...(v === 1 ? HUES[1] : HUES[0]), 4, 2.4); g.text(x + (i + .43) * z, y + 16, v, 19); }); { const P = span(6).map(i => spot(476, 170, 84, i, 6)), u = Math.min(5.999, t * 7), i = Math.floor(u); g.grow([...c, c[0]].map(v => P[v - 1]), Math.min(1, u / 6), C.blue, 5); P.forEach((p, i) => chip(g, ...p, 19, i + 1, C.paper, C.teal)); ball(g, trail([...c, c[0]].map(v => P[v - 1]), Math.min(1, u / 6)), 8, HUES[4]); g.halo(1, ...P[c[i % 6] - 1], 22, s); const j = c[i % 6] - 1; g.glow(1, x + j * z, y - w[j] * 26, z - 6, w[j] * 26, s); }
    g.say(on(s, .2), 320, 30, 'The two words you need: valley and loop', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.6), 180, 302, '**Valley:** down to $1$, then up again', {w: 320, tone: 'green', size: 17.5});
    g.say(on(s, 5), 480, 310, '**Loop:** place $1$ holds a number. Go to that place. Read again.', {w: 300, tone: 'blue', size: 17.5});
    g.say(on(s, 11), 320, 380, 'Do you visit every place before you are back? Then the shuffle has one single loop.', {w: 600, tone: 'gold', size: 18.5});
  }],
  /* 3 */ [23, 'A second way to count', (g, s) => {
    const Q = [[2, 5], [3, 4], [1, 2, 4], [2, 5]].map(q => q), i = Math.floor(s / 5.5) % G6.length, q = G6[i], t = s % 5.5, n = 6; clock(g, n, 190, 205, 106, 1); let at = 0; q.forEach((v, j) => { const a = go(t, .4 + j * 1.1, 1.3 + j * 1.1), from = at; at += v; if (a > 0) { const pts = span(17).map(m => spot(190, 205, 72 - j * 11, mix(from, at, m / 16 * a), n)); g.line(pts, HUES[1 + j % 4][1], 4.5); if (a < 1) ball(g, pts.at(-1), 8, HUES[4]); } }); if (t > .4 + q.length * 1.1) g.halo(1, ...spot(190, 205, 106, 1, n), 21, s); span(5).forEach(j => { const on1 = q.includes(j + 1); card(g, 60 + j * 65, 372, 42, j + 1, ...(on1 ? HUES[1] : [C.paper, C.line])); if (on1) g.glow(1, 39 + j * 65, 351, 42, 42, s); });
    g.say(on(s, .2), 320, 30, 'Now something quite different: a clock with $6$ hours', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.6), 512, 134, 'Pick some of the numbers $1$ to $5$. Walk that many hours, one after the other.', {w: 236, size: 17.5, tone: 'blue'});
    g.say(on(s, 7), 512, 259, 'A choice is **good** if you stop at $1$. Then the sum leaves the remainder $1$.', {w: 236, size: 17.5, tone: 'gold'});
    g.say(on(s, 14), 512, 363, '$2+5=7$ is good. So is $3+4=7$.', {w: 236, size: 17.5, tone: 'green'});
  }],
  /* 4 */ [25, 'A second way to count', (g, s) => {
    const a = ONE[6], X = i => 60 + i * 96, k1 = i => go(s, 1 + i * .5, 1.8 + i * .5); const col = Array(6).fill(0); V6.forEach((w, i) => { const k = w.indexOf(1), n = col[k]++; g.fade(k1(i), () => sky(g, w, X(k) - 34, 176 - n * 58, 11, 7)); }); const col2 = Array(6).fill(0); G6.forEach((q, i) => { const n = col2[q.length]++; g.fade(go(s, 7 + i * .6, 7.8 + i * .6), () => { g.box(X(q.length) - 40, 226 + n * 38, 80, 32, ...HUES[1], 6, 2.4); g.text(X(q.length), 243 + n * 38, q.join('+'), 17); }); }); span(6).forEach(k => g.text(X(k), 208, 'k = ' + k, 18, C.soft)); if (s > 12) { const k = Math.floor(s / 1.4) % 4 + 1; g.glow(1, X(k) - 44, 72, 88, 226, s); }
    g.say(on(s, .2), 320, 30, 'Two counts for $n=6$: valleys above, good choices below', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 8), 320, 332, '$k$ is the number of steps down, or the number of picks.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 14), 320, 390, 'Always the same numbers: $0,1,2,1,1,0$. That follows from a theorem of **Kraśkiewicz** and **Weyman**.', {w: 610, tone: 'green', size: 18.5});
  }],
  /* 5 */ [24, 'One in twelve', (g, s) => {
    const r = Math.floor(s / .7); span(7).forEach(v => { const x = 70 + v * 84; g.box(x - 34, 86, 68, 190, v === 1 ? C.gold : C.paper, v === 1 ? C.brown : C.line, 8, 2.4); g.text(x, 104, v, 20, C.soft); PAIRS7[v].forEach((q, j) => { const i = v * 3 + j, k = go(s, 2.4 + (i * 5 % 21) * .35, 3.2 + (i * 5 % 21) * .35); g.fade(k, () => { g.box(x - 28, mix(232, 122, k) + j * 48, 56, 38, ...HUES[2], 6, 2.2); g.text(x, mix(232, 122, k) + j * 48 + 20, q.join('+'), 18); }); }); }); if (s > 10.4) { const v = Math.floor(s / .9) % 7; g.glow(1, 36 + v * 84, 86, 68, 190, s); ball(g, [70 + 84 * v + mix(-28, 28, s / .9 % 1), 290], 7, HUES[4]); }
    g.say(on(s, .2), 320, 30, 'Why should that make a hill? Take $n=7$ and sort all pairs by their remainder.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.4), 320, 312, 'There are $15$ pairs from $1$ to $6$, and $7$ possible remainders.', {w: 560, tone: 'blue', size: 17.5});
    g.say(on(s, 11), 320, 356, 'They spread out almost evenly: $3,2,2,2,2,2,2$.', {w: 560, tone: 'gold', size: 17.5});
    g.say(on(s, 16), 320, 400, 'So about **one in seven** choices is good.', {w: 600, tone: 'green', size: 18.5});
  }],
  /* 6 */ [25, 'One in twelve', (g, s) => {
    const y = 288, x = 40, z = 45, k = go(s, 6, 9); hill(g, P12, x, y, z, mix(200, 200, k), 462, i => mix(go(s, .8 + i * .15, 1.5 + i * .15), 1, k), [C.paper, C.line], {n: 16}); if (k > 0) hill(g, ONE12, x, y, z, 200 * 12 * k, 462 * 12, i => 1, HUES[1]); if (s > 9.4) { const zoom = go(s, 10, 13); hill(g, ONE12.map((v, i) => v), x, y, z, mix(200 / 12, 200, zoom), 39, 1, HUES[0], {v: zoom > .95 ? 17 : 0}); const i = Math.floor(s / .7) % 12; g.glow(1, x + i * z, y - Math.max(10, 200 * ONE12[i] / 39 * zoom), z - 5, Math.max(10, 200 * ONE12[i] / 39 * zoom), s); } else if (s > 2.6) { const i = Math.floor(s / .6) % 12; g.glow(1, x + i * z, y - 200 * P12[i] / 462, z - 5, Math.max(8, 200 * P12[i] / 462), s); }
    g.say(on(s, .2), 320, 30, 'Now $n=12$. First, all $2^{11}$ valleys.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.6, 9.6), 512, 122, 'They make a perfect hill: a row of **Pascal’s triangle**.', {w: 220, size: 17.5, tone: 'blue'});
    g.say(on(s, 5.6), 320, 332, 'Now take one twelfth of every bar.', {w: 600, tone: 'gold', size: 18.5});
    g.say(on(s, 14), 320, 390, 'These are the true counts for one loop of twelve. Nearly a twelfth, but not exactly!', {w: 610, tone: 'green', size: 18.5});
  }],
  /* 7 */ [25, 'The small errors', (g, s) => {
    const X = i => 74 + i * 48; span(11).forEach(i => { if (i > 10) return; const v = FIX12[i + 1] ?? 0, k = go(s, 2 + i * .5, 2.8 + i * .5), h = Math.abs(v) * 5.4 * k; g.box(X(i) - 17, v > 0 ? 170 - h : 170, 34, Math.max(2, h), ...(v > 0 ? HUES[0] : HUES[4]), 4, 2.4); g.fade(k, () => g.text(X(i), v > 0 ? 156 - h : 186 + h, v > 0 ? '+' + v : String(v).replace('-', '−'), 18)); g.text(X(i), 262, P12[i + 1], 18, C.soft); g.text(X(i), 284, 'k = ' + (i + 1), 15, C.soft); }); g.line([[40, 170], [586, 170]], C.ink, 2.4); if (s > 8) { const i = Math.floor(s / .8) % 11, v = FIX12[i + 1]; g.glow(1, X(i) - 22, 60, 44, 214, s); }
    g.say(on(s, .2), 320, 30, 'How far is $12\\,m_k$ from the number in Pascal’s triangle?', {w: 610, tone: 'bare', size: 20});
    g.say(on(s, 2.4), 320, 326, '$m_k$ is our count. The bars are the errors, and below them are Pascal’s numbers. The errors stay small.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 14), 320, 393, 'Every error comes from a divisor of $12$, such as $2$, $3$ or $6$. There is an exact formula.', {w: 600, tone: 'gold', size: 17.5});
  }],
  /* 8 */ [24, 'The small errors', (g, s) => {
    const y = 280, G = [2, 3, 4], z = 52, x = 330; const up1 = P12.slice(1, 6).map((v, i) => v - P12[i]), er = FIX12.slice(1, 6).map((v, i) => Math.abs(v) + Math.abs(FIX12[i])); up1.forEach((v, i) => { const X = 80 + i * 116, k = go(s, 1.4 + i * 1, 2.4 + i * 1), h = v / 165 * 190 * k, e = Math.max(3, er[i] / 165 * 190) * go(s, 7.4 + i * .5, 8.2 + i * .5); g.box(X - 34, y - h, 40, h, ...HUES[0], 4, 2.6); g.box(X + 10, y - e, 30, e, ...HUES[4], 4, 2.6); g.fade(k, () => g.text(X - 14, y - h - 13, '+' + v, 18, C.deep)); g.fade(go(s, 7.4 + i * .5, 8.2 + i * .5), () => g.text(X + 25, y - e - 13, er[i], 18, C.red)); g.text(X, y + 16, i + ' → ' + (i + 1), 17, C.soft); }); g.line([[36, y + 1], [604, y + 1]], C.line, 3); if (s > 3) { const i = Math.floor(s / 1.1) % (s < 7 ? Math.min(5, Math.floor(s - 1.4) + 1) : 5), X = 80 + i * 116; g.glow(1, X - 38, 254 - up1[i] / 165 * 190, 84, 28 + up1[i] / 165 * 190, s); }
    g.say(on(s, .2), 320, 30, 'A race on every step uphill', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.6), 146, 84, 'green: the growth of Pascal’s bar', {w: 226, tone: 'green', size: 17});
    g.say(on(s, 7), 146, 150, 'red: the most the errors can spoil', {w: 226, tone: 'red', size: 17});
    g.say(on(s, 13), 320, 334, 'Green always wins, so the true bars go up as well.', {w: 600, tone: 'gold', size: 18.5});
    g.say(on(s, 18), 320, 390, '**Adin**, **Hegedüs** and **Roichman** prove it for every length above $7$. Beyond the middle it works backwards.', {w: 600, tone: 'blue', size: 17.5});
  }],
  /* 9 */ [21, 'The small errors', (g, s) => {
    span(10).forEach(i => { const n = i + 2, a = ONE[n], X = 24 + (i % 5) * 120, Y = 176 + Math.floor(i / 5) * 128, k = go(s, .8 + i * .6, 1.6 + i * .6), z = Math.min(16, 96 / n); g.fade(k, () => { hill(g, a, X, Y, z, 76, Math.max(...a), k, HUES[i % 3]); g.text(X + 46, Y + 16, 'length ' + n, 16, C.soft); }); }); if (s > 1.8) { const i = Math.floor(s / .8) % Math.min(10, 1 + Math.floor((s - 1.4) / .6)), n = i + 2, X = 24 + (i % 5) * 120, Y = 176 + Math.floor(i / 5) * 128, z = Math.min(16, 96 / n); g.glow(1, X - 4, Y - 82, 104, 110, s); ball(g, crest(ONE[n], X, Y, z, 76, Math.max(...ONE[n]), s / .8 % 1), 6, HUES[4]); }
    g.say(on(s, .2), 320, 30, 'And the short loops? Simply look.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 8), 320, 358, 'Up to length $7$ the authors write out every list. All are hills.', {w: 560, tone: 'blue', size: 17.5});
    g.say(on(s, 13), 320, 404, 'Together: **one hill for every length** (Proposition 5.2).', {w: 600, tone: 'green', size: 18.5});
  }],
  /* 10 */ [25, 'What it is good for', (g, s) => {
    const a = ONE[9], x = 60, y = 238, z = 58, n = Math.max(0, Math.min(8, Math.floor((s - 3) / 1.3) + 1)); a.forEach((v, i) => { const h = v * 20, X = x + i * z; g.box(X, y - h, 46, h, C.paper, C.line, 4, 2.4); g.text(X + 23, y - h - 13, v, 19); if (i < n) { const lo = i ? HALF[i - 1] : 0, hi = HALF[i], k = go(s, 3 + i * 1.3, 4 + i * 1.3); if (lo) { g.box(X, y - lo * 20 * k, 46, lo * 20 * k, ...HUES[2], 4, 2.4); g.text(X + 23, y - lo * 10 * k, lo, 17); } if (hi) { g.box(X, y - (lo + hi * k) * 20, 46, hi * 20 * k, ...HUES[1], 4, 2.4); g.text(X + 23, y - (lo + hi / 2) * 20 * k, hi, 17); } } }); if (s > 3.6) { const i = Math.floor(s / 1.3) % Math.min(7, n); if (HALF[i]) { ball(g, [mix(x + i * z + 23, x + (i + 1) * z + 23, lap(s, 0, 1.3)), 249], 6, HUES[4]); g.glow(1, x + i * z - 3, y - 20 * Math.max(a[i], a[i + 1]) - 4, 52 + z, 20 * Math.max(a[i], a[i + 1]) + 6, s); } } g.line([[44, y + 1], [600, y + 1]], C.line, 3);
    g.say(on(s, .2), 320, 30, 'Why did they want a hill? It lets you share out the bars.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.8), 320, 285, 'Split each bar into two parts. The gold part goes on to the next bar and is blue there.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 11), 320, 340, 'On a hill no part ever falls below zero.', {w: 560, tone: 'green', size: 17.5});
    g.say(on(s, 16), 320, 394, 'Their main theorem needs exactly that. It says which families let you close the list of steps into a circle.', {w: 610, tone: 'gold', size: 17.5});
  }],
  /* 11 */ [24, 'Still open', (g, s) => {
    const p = lap(s, 0, 24), n = 77, z = 7.6; FAMS.forEach((f, i) => { const a = C12[f], X = 28 + (i % 11) * 54, Y = 94 + Math.floor(i / 11) * 34, k = go(s, .8 + i * .05, 1.4 + i * .05); g.fade(k, () => { g.line([[X, Y + .5], [X + 46, Y + .5]], C.line, 1.4); hill(g, a, X, Y, 3.8, 28, Math.max(...a), 1, i ? HUES[2] : HUES[1]); }); }); if (s > 5) { const i = s < 9 ? 0 : 1 + Math.floor(s / .35) * 31 % 76; g.glow(1, 25 + (i % 11) * 54, 63 + Math.floor(i / 11) * 34, 50, 33, s, i ? C.blue : C.rust); }
    g.say(on(s, .2), 320, 30, 'All $77$ families of loops for $n=12$', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 4.6), 160, 332, 'gold: one loop. **Proved.**', {w: 280, tone: 'gold', size: 17.5});
    g.say(on(s, 9), 474, 332, 'blue: two or more loops. **Open.**', {w: 300, tone: 'red', size: 17.5});
    g.say(on(s, 14), 320, 388, 'The authors tested every family up to $n=15$, and equal loops up to $40\\times5$. No dip anywhere.', {w: 612, tone: 'blue', size: 17});
  }],
  /* 12 */ [25, 'Still open', (g, s) => {
    const same = s > 13, A = [[6, 40], [3, 236]], y = 214, k = go(s, 5.6, 7.4); if (!same) { hill(g, ONE[6], 34, y, 26, 100, 2, go(s, .8, 1.8), HUES[1], {v: 17}); hill(g, ONE[3], 222, y, 26, 100, 2, go(s, 1.8, 2.8), HUES[2], {v: 17}); g.text(204, 180, '×', 30, C.brown); g.text(330, 180, '=', 30, C.brown); g.text(104, y + 18, 'loop of 6', 17, C.soft); g.text(258, y + 18, 'loop of 3', 17, C.soft); hill(g, REAL, 360, y, 28, 112, 3, k, HUES[0], {v: k > .9 ? 17 : 0}); g.text(486, y + 18, 'loops of 6 and 3', 17, C.soft); if (s > 2.6) { const t = lap(s, 0, 2.4); ball(g, crest(ONE[6], 34, y, 26, 100, 2, t), 7, HUES[4]); ball(g, crest(ONE[3], 222, y, 26, 100, 2, t), 7, HUES[4]); if (s > 7.6) { const p = crest(REAL, 360, y, 28, 112, 3, t); ball(g, p, 8, HUES[4]); g.halo(1, ...p, 14, s); } else g.halo(1, ...crest(ONE[6], 34, y, 26, 100, 2, t), 13, s); } } else { [0, 1, 2].forEach(i => hill(g, ONE[4], 34 + i * 96, y, 20, 70, 1, 1, HUES[1])); g.text(170, y + 18, 'three loops of 4', 17, C.soft); g.text(330, 180, '≠', 32, C.red); hill(g, SAME, 366, y, 20, 100, 3, go(s, 13.6, 15), HUES[4], {v: 16}); const t = lap(s, 0, 3), p = crest(SAME, 366, y, 20, 100, 3, t); ball(g, p, 8, HUES[0]); g.halo(1, ...p, 14, s, C.red); g.text(486, y + 18, 'the true counts', 17, C.soft); }
    g.say(on(s, .2), 320, 30, 'Can you build the other families from single loops?', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 2, 12.6), 320, 278, 'If all loops have **different** lengths, yes: multiply the lists, and then a little more.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 7.6, 12.6), 320, 346, 'But when you multiply two hills, the result can have a dip. A mirror hill would be safe. Ours are often lopsided.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 13.6), 320, 278, 'Loops of **equal** length get in each other’s way. You may not tell them apart, so the counts change.', {w: 600, tone: 'red', size: 17.5});
    g.say(on(s, 18.4), 320, 346, 'So these families need a new idea. The proof for one loop doesn’t reach that far.', {w: 560, tone: 'gold', size: 17.5});
  }],
  /* 13 */ [21, 'Still open', (g, s) => {
    hill(g, ONE[9], 40, 214, 28, 116, 8, go(s, .6, 1.8), HUES[1]); const f = FAMS[1 + Math.floor(s / 1.6) * 17 % 76], a = C12[f]; hill(g, a, 356, 214, 20, 116, Math.max(...a), 1, HUES[2]); g.text(166, 234, 'one loop', 18, C.brown); g.text(476, 234, 'loops ' + f.split('+').slice(0, 7).join(' + ') + (f.split('+').length > 7 ? ' …' : ''), 17, C.blue); const p = crest(ONE[9], 40, 214, 28, 116, 8, bob(s, 6)), q = crest(a, 356, 214, 20, 116, Math.max(...a), lap(s, 0, 1.6)); ball(g, p, 9, HUES[4]); g.halo(1, ...p, 15, s); ball(g, q, 8, HUES[0]); g.halo(1, ...q, 14, s, C.blue); g.tick(166, 268, 11); g.fade(on(s, 6), () => g.text(476, 268, '?', 34, C.red, 'center', 700));
    g.say(on(s, .2), 320, 34, 'Where it stands', {w: 560, tone: 'big', size: 21});
    g.say(on(s, 2.4), 166, 322, '**Solved:** one hill, for one loop of any length', {w: 280, tone: 'green', size: 18});
    g.say(on(s, 6.4), 476, 322, '**Open:** one hill for two or more loops', {w: 290, tone: 'red', size: 18});
    g.say(on(s, 11), 320, 392, 'The authors believe it is true for every family. No one has found a proof or a counterexample.', {w: 600, tone: 'gold', size: 18.5});
  }],
]};
});
