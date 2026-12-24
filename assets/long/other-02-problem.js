longFilms.add('other-02-problem', K => {
const {span, sum, minus, C, go, mix, on, card, chip, bars, years, HUES} = K;
/* ---- a fold as numbers on tiles: neighbours differ by 1 ---- */
const beside = (h, i, j) => [[i - 1, j], [i + 1, j], [i, j - 1], [i, j + 1]].filter(([a, b]) => h[a]?.[b] !== undefined).map(([a, b]) => h[a][b]), kind = (h, i, j) => { const n = beside(h, i, j); return n.every(v => v < h[i][j]) ? 1 : n.every(v => v > h[i][j]) ? -1 : 0; }, degree = h => sum(h.flatMap((r, i) => r.map((_, j) => Math.abs(kind(h, i, j)))));
const all = (m, n) => { let out = [[0]]; for (let k = 1; k < m * n; k++) out = out.flatMap(h => { const i = Math.floor(k / n), j = k % n, a = j ? h[k - 1] : h[k - n]; return [a - 1, a + 1].filter(v => !(i && j) || Math.abs(v - h[k - n]) === 1).map(v => [...h, v]); }); return out.map(h => span(m).map(i => h.slice(i * n, i * n + n))); };
const count = (m, n) => { const out = {}; all(m, n).forEach(h => { const d = degree(h); out[d] = (out[d] || 0) + 1; }); return out; };
const PIC = [[4, 3, 2, 1, 0], [3, 2, 1, 2, 1], [2, 1, 2, 1, 2], [1, 0, 1, 2, 3]], SMALL = count(3, 3), SIX = [[0, 1, 1, 0], [1, 0, 0, 1], [0, 1, 1, 2], [2, 1, 1, 0], [1, 0, 2, 1], [1, 2, 0, 1]].map(v => [[v[0], v[1]], [v[2], v[3]]]);
const p3 = (m, n) => 4 * (m + n) - 16, p4 = (m, n) => 2 * (m * m + n * n) + 6 * m * n - 10 * (m + n) - 4, SIZES = [[3, 3], [3, 4], [4, 4], [5, 7]], E3 = [8, 12, 16, 32], E4 = [26, 48, 76, 156];
const choose = (n, k) => k < 0 || k > n ? 0 : span(k).reduce((a, i) => a * (n - i) / (i + 1), 1);
// A pattern that is decided by its top row alone: a zigzag, and below it the same zigzag, one higher each time.
const WALK = [0, 1, 2, 1, 0, 1, 2, 3], ROLL = span(4).map(i => WALK.map(v => v + i)), TURNS = span(6).map(i => i + 1).filter(i => WALK[i - 1] === WALK[i + 1]);
/* ---- drawing ---- */
const LOOK = {1: [C.gold, C.brown], [-1]: [C.sky, C.blue], 0: [C.mint, C.teal]}, tiles = (g, h, x, y, z, k = () => 1, lit = 1, size = z * .42) => h.forEach((r, i) => r.forEach((v, j) => g.fade(k(i, j), () => card(g, x + (j + .5) * z, y + (i + .5) * z, z - 4, minus(v), ...(lit ? LOOK[kind(h, i, j)] : LOOK[0]), C.ink, size))));
// The sheet of paper itself: solid mountains, dashed valleys.
function sheet(g, h, x, y, w, t, slant, thick, nums = 0) { const m = h.length, n = h[0].length, P = (i, j) => [x + j * w + i % 2 * slant, y + i * t], crease = (p, q, v) => g.line([p, q], v > 0 ? C.red : C.blue, thick, v > 0 ? null : [thick * .4, thick * 2]); span(m).forEach(i => span(n).forEach(j => g.area([P(i, j), P(i, j + 1), P(i + 1, j + 1), P(i + 1, j)], (i + j) % 2 ? '#e4efea' : '#f3f8f5'))); span(m).forEach(i => span(n - 1).forEach(j => crease(P(i, j + 1), P(i + 1, j + 1), (i % 2 ? 1 : -1) * (h[i][j + 1] - h[i][j])))); span(m - 1).forEach(i => span(n).forEach(j => crease(P(i + 1, j), P(i + 1, j + 1), h[i + 1][j] - h[i][j]))); g.area([...span(m + 1).map(i => P(i, 0)), ...span(m + 1).reverse().map(i => P(i, n))], null, C.teal, 2); h.forEach((r, i) => r.forEach((v, j) => g.fade(nums(i, j), () => g.text((P(i, j)[0] + P(i + 1, j + 1)[0]) / 2, y + (i + .5) * t, minus(v), 25)))); }
// Powers of m and n as dots: dot (a, b) stands for m^a n^b.
const powers = (g, x, y, z, top, look) => span(top + 1).forEach(a => span(top + 1).forEach(b => { const l = look(a, b); if (l) g.fade(l[2] ?? 1, () => g.disc(x + a * z, y - b * z, l[3] ?? 9, l[0], l[1], 2)); })), axes = (g, x, y, z, top) => { g.arrow([x - 16, y + 18], [x + top * z + 20, y + 18], C.line, 3); g.arrow([x - 18, y + 16], [x - 18, y - top * z - 20], C.line, 3); span(top + 1).forEach(a => { g.text(x + a * z, y + 34, a, 15, C.soft); g.text(x - 34, y - a * z, a, 15, C.soft); }); };
const IN = [C.mint, C.teal], OUT = [C.blush, C.red], YEARS = ['1970', '2014', '2025', '2026'];
return {name: 'Counting folds with 8 flips: the problem', poster: 116, logic: {kind, degree, all, PIC, SMALL, SIX, p3, p4, SIZES, E3, E4, choose, WALK, ROLL, TURNS}, scenes: [
  /* 1 */ [19, 'Folds as numbers', (g, s) => {
    sheet(g, PIC, 26, 82, 66, 62, 18, 4, (i, j) => go(s, 5 + (i + j) * .3, 5.5 + (i + j) * .3));
    g.say(on(s, .3), 320, 38, 'This crease pattern packs a sheet flat, like a map.', {w: 600, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'It is a **Miura fold**. Solid creases are mountains, dashed ones are valleys.'], [5, 'Write a number on every tile. Tiles that touch differ by exactly 1.', {tone: 'gold'}], [11.5, 'The creases fix the numbers, up to one free choice at the start.', {tone: 'blue'}]], {x: 510, top: 74, w: 236, gap: 12});
    g.say(on(s, 14.6), 200, 378, 'So a fold is just a grid of numbers. We say **pattern**.', {w: 340, tone: 'green'});
  }],
  /* 2 */ [22, 'Folds as numbers', (g, s) => {
    const Z = 66, x = 34, y = 80; tiles(g, PIC, x, y, Z, () => 1, s > 3); let n = 0; PIC.forEach((r, i) => r.forEach((_, j) => { if (!kind(PIC, i, j)) return; const k = ++n; g.fade(go(s, 8 + k * .6, 8.3 + k * .6), () => { g.disc(x + (j + .84) * Z, y + (i + .18) * Z, 12, C.deep); g.text(x + (j + .84) * Z, y + (i + .18) * Z, k, 16, '#fff', 'center', 700); }); }));
    g.say(on(s, .3), 320, 38, 'Which tiles can flip their creases and still lie flat?', {w: 600, size: 20.5, tone: 'bare'});
    g.stack(s, [[2.8, '**Peaks:** higher than all their neighbours', {tone: 'gold'}], [5.4, '**Dips:** lower than all their neighbours', {tone: 'blue'}], [8.4, 'Count them. This pattern allows **' + degree(PIC) + ' flips**.'], [15, 'That number is its **degree** $d$. Here $d=' + degree(PIC) + '$.', {tone: 'green'}]], {x: 512, top: 82, w: 234, gap: 14});
  }],
  /* 3 */ [21, 'Folds as numbers', (g, s) => {
    const at = [[200, 104], [200, 372], [50, 238], [148, 238], [252, 238], [350, 238]], hot = s > 8 && s < 12.4 ? 0 : s >= 12.4 && s < 17 ? 2 : -1;
    [0, 1].forEach(a => span(4).forEach(q => { const lit = hot === a || hot === q + 2; g.grow([at[a], at[q + 2]], go(s, 2.6 + (a * 4 + q) * .25, 3.2 + (a * 4 + q) * .25), lit ? C.rust : C.line, lit ? 6 : 3); }));
    SIX.forEach((h, i) => g.fade(go(s, .6 + i * .3, 1 + i * .3), () => { const [x, y] = at[i]; g.box(x - 38, y - 38, 76, 76, i === hot ? C.sand : C.paper, i === hot ? C.rust : C.line, 9, i === hot ? 3 : 1.8); tiles(g, h, x - 32, y - 32, 32, () => 1, i === hot, 17); }));
    g.say(on(s, .3), 320, 34, 'All six patterns of a 2 × 2 sheet. A line is one flip.', {w: 610, size: 20, tone: 'bare'});
    g.say(on(s, 4.6), 514, 116, 'This is the **flip graph**: a map of all patterns.', {w: 230, tone: 'blue'}); g.say(on(s, 8), 514, 206, 'The top one has 4 lines. Its degree is $4$.', {w: 230, tone: 'gold'}); g.say(on(s, 12.4), 514, 286, 'This one has 2. Its degree is $2$.', {w: 230, tone: 'gold'}); g.say(on(s, 16.4), 514, 370, 'So the degree is the number of **ways out**.', {w: 230, tone: 'green'});
  }],
  /* 4 */ [22, 'Sort and count', (g, s) => {
    const D = Object.keys(SMALL).map(Number); bars(g, D.map(d => SMALL[d]), {x: 30, y: 318, w: 350, h: 190, k: i => go(s, 1.4 + i * .5, 2 + i * .5), name: i => D[i], size: 19, look: i => s > 9 && i === 2 ? [C.gold, C.brown] : [C.mint, C.teal]}); g.say(on(s, 1), 204, 370, 'the degree: how many flips the pattern allows', {tone: 'bare', size: 17.5, w: 370});
    g.say(on(s, .3), 320, 38, 'A 3 × 3 sheet has ' + sum(Object.values(SMALL)) + ' patterns. Sort them by degree.', {w: 600, size: 20.5, tone: 'bare'});
    g.stack(s, [[6, 'Each bar shows how many patterns allow that many flips.'], [9, '$E_d(m,n)$: the number of patterns with $d$ flips on $m\\times n$ tiles', {tone: 'blue'}], [13.4, 'For example $E_4(3,3)=' + SMALL[4] + '$.', {tone: 'gold'}], [16.5, 'Can we find **a formula** for each bar, for every sheet?', {tone: 'green'}]], {x: 512, top: 78, w: 234, gap: 12});
  }],
  /* 5 */ [21, 'Sort and count', (g, s) => {
    const col = (x, a, title, f, E, F, sub) => { g.say(on(s, a), x, 88, title, {tone: 'bare', size: 19, w: 290}); SIZES.forEach(([m, n], i) => g.fade(go(s, a + 1 + i * .6, a + 1.4 + i * .6), () => { const y = 128 + i * 38; g.text(x - 84, y, m + ' × ' + n, 19, C.soft, 'left', 500); g.text(x + 84, y, E[i], 23, C.deep, 'right'); })); g.say(on(s, a + 4.2), x, 304, f, {tone: 'green', size: sub, w: 306}); };
    g.say(on(s, .3), 320, 38, 'Small degrees are easy. Count, and look for a pattern.', {w: 600, size: 20.5, tone: 'bare'});
    col(160, 1.4, '**3 flips**', '$E_3=4(m+n)-16$', E3, p3, 19); col(478, 8, '**4 flips**', '$2m^2+2n^2+6mn-10m-10n-4$', E4, p4, 17);
    g.say(on(s, 15), 320, 378, 'More flips, longer formula. The biggest power goes up too: first $m$, then $m^2$.', {w: 560, size: 19, tone: 'gold'});
  }],
  /* 6 */ [23, 'A formula for every d', (g, s) => {
    years(g, on(s, .2), YEARS, 3);
    g.say(on(s, .3), 320, 38, 'In 2026 **Chakshu Gupta** proved that a formula always exists.', {w: 610, size: 20, tone: 'bare'});
    g.say(on(s, 2.6), 320, 98, '$E_d(m,n)=p_d(m,n)\\quad$ for all $\\ m,n\\ge d-1$', {w: 500, size: 22, tone: 'green'});
    g.say(on(s, 5.4), 168, 184, '$p_d$ is a **polynomial**: a sum of terms like $5\\,m^3n^2$', {w: 270, tone: 'blue'}); g.say(on(s, 9.4), 474, 184, '$m$ and $n$ can swap places, because you can turn the sheet.', {w: 290});
    g.say(on(s, 13), 168, 294, 'Small sheets don’t follow it. For $d=8$ the sides must be at least 7.', {w: 270}); g.say(on(s, 16.6), 474, 294, 'The power of $m$ is never above $d-2$. The same is true for $n$.', {w: 290, tone: 'gold'});
  }],
  /* 7 */ [26, 'A formula for every d', (g, s) => {
    const x = 78, y = 338, z = 41, tri = s > 14.4; axes(g, x, y, z, 6); powers(g, x, y, z, 6, (a, b) => { const k = go(s, 3 + (a + b) * .2, 3.4 + (a + b) * .2), inside = a + b <= 6; return tri ? [...(inside ? IN : OUT), inside ? k : k * .9] : [...IN, k]; }); if (s > 7.4 && s < 14) g.halo(on(s, 7.4, 13.6), x + 3 * z, y - 2 * z, 13, s); if (tri) g.grow([[x - 20, y - 6.5 * z - 8], [x + 6.5 * z + 8, y + 20]], go(s, 14.4, 15.6), C.rust, 4);
    g.say(on(s, .3), 320, 32, 'Draw every possible term of $p_8$ as a dot.', {w: 600, size: 20.5, tone: 'bare'}); g.text(x + 6 * z + 46, y + 18, 'm', 20, C.ink); g.text(x - 18, y - 6 * z - 34, 'n', 20, C.ink);
    g.stack(s, [[3, 'Powers from 0 to 6 for both sides: a square of 49 dots', {until: 13.8}], [7.4, 'This dot is $m^3n^2$. Its **total degree** is $3+2=5$.', {tone: 'gold', until: 13.8}], [14.4, 'Below the line: total degree 6 or less', {tone: 'green'}], [18, 'Above it: up to $m^6n^6$, with total degree $12$', {tone: 'red'}], [21.4, 'Do the red terms **really appear**?', {tone: 'gold', size: 20}]], {x: 514, top: 78, w: 230, gap: 14});
  }],
  /* 8 */ [18, 'A formula for every d', (g, s) => {
    g.say(on(s, .3), 320, 38, 'It makes a huge difference. Take a sheet with 100 × 100 tiles.', {w: 610, size: 19.5, tone: 'bare'});
    [['m^3n^3', 6, 'green', C.teal, 118], ['m^6n^6', 12, 'red', C.red, 238]].forEach(([t, d, tone, col, y], i) => { const a = 1.6 + i * 4, k = go(s, a + 1, a + 3); g.say(on(s, a), 84, y, '$' + t + '$', {tone, size: 24, w: 130}); g.box(156, y - 18, 34 * d * k, 36, col, null, 6); g.fade(go(s, a + 2.6, a + 3.2), () => g.text(156 + 34 * d / 2, y, '1' + '0'.repeat(d === 6 ? 12 : 24).replace(/(000)/g, ' $1'), d === 6 ? 15 : 19, '#fff')); });
    g.say(on(s, 10), 320, 324, 'A million million, or a million million million million: the total degree decides how **fast** the count grows.', {w: 560, size: 19, tone: 'gold'}); 
  }],
  /* 9 */ [25, 'Where the growth comes from', (g, s) => {
    const x = 34, z = 43, y = 208, X = j => x + (j + .5) * z, Y = v => 170 - v * 26; g.grow(WALK.map((v, j) => [X(j), Y(v)]), go(s, 1.2, 3.4), C.rust, 5); WALK.forEach((v, j) => g.fade(go(s, 1.2 + j * .25, 1.5 + j * .25), () => g.disc(X(j), Y(v), 7, TURNS.includes(j) && s > 10 ? C.gold : C.paper, C.brown, 2.6))); TURNS.forEach((j, i) => g.halo(on(s, 10 + i * .6, 16), X(j), Y(WALK[j]), 11, s));
    ROLL.forEach((r, i) => r.forEach((v, j) => { const u = go(s, 4.4 + i * .8, 5 + i * .8), e = kind(ROLL, i, j); g.fade(u, () => card(g, X(j), y + (i + .5) * z, z - 4, v, ...(s > 8 ? LOOK[e] : LOOK[0]), C.ink, 18)); }));
    g.say(on(s, .3), 320, 36, 'Some patterns are easy to count. Start with one zigzag row.', {w: 610, size: 19.5, tone: 'bare'});
    g.stack(s, [[4.4, 'Each new row copies it, one step higher.'], [8, 'All dips are on the top edge. All peaks are on the bottom edge.', {tone: 'blue'}], [12, 'The two ends and the $2$ turning points make $d=4$.'], [16, 'So choose $d-2$ turning points from $n-2$ places: $\\binom{n-2}{d-2}$ ways', {tone: 'green'}]], {x: 512, top: 70, w: 238, gap: 10});
    g.say(on(s, 20), 208, 398, 'Four ways round: $\\ 4\\binom{n-2}{d-2}+4\\binom{m-2}{d-2}$', {w: 374, size: 17.5, tone: 'gold'});
  }],
  /* 10 */ [19, 'Where the growth comes from', (g, s) => {
    g.say(on(s, .3), 320, 38, 'For 8 flips, these easy patterns grow like a 6th power.', {w: 610, size: 20, tone: 'bare'});
    g.say(on(s, 2), 320, 100, '$\\displaystyle\\binom{n-2}{6}=\\frac{(n-2)(n-3)\\cdots(n-7)}{720}$', {w: 460, size: 21, tone: 'green'}); g.say(on(s, 5), 320, 164, 'Six factors with $n$, so the biggest term is a multiple of $n^6$.', {w: 560, size: 18.5, tone: 'bare'});
    g.fade(on(s, 8), () => { g.box(50, 208, 254, 92, C.mint, C.teal, 12, 2.4); g.text(177, 236, 'easy patterns', 20, C.deep); g.text(177, 270, 'total degree 6', 19, C.ink); g.text(328, 254, '+', 34, C.soft); g.box(352, 208, 238, 92, C.sand, C.rust, 12, 2.4); g.text(471, 236, 'the rest, R', 20, C.brown); g.text(471, 270, 'total degree ?', 19, C.ink); });
    g.say(on(s, 11.4), 320, 356, 'Gupta’s guess: **the rest always grows more slowly**, with total degree at most $d-3$.', {w: 540, size: 19, tone: 'gold'});
  }],
  /* 11 */ [21, 'Where the growth comes from', (g, s) => {
    const n = 7, Dn = [[1, 1], [2, 5], [5, 2], [4, 5]], P = [[0, 1], [2, 2], [1, 0], [3, 1]], z = 38, x = 40, y = 84, t = s * .5; span(n).forEach(i => span(n).forEach(j => g.box(x + j * z + 1, y + i * z + 1, z - 2, z - 2, C.paper, C.line, 3))); Dn.forEach(([i, j], q) => g.fade(go(s, 1.4 + q * .5, 1.9 + q * .5), () => { const u = s > 9.6 ? 1 : 0, dx = u * Math.round(Math.sin(t * 2 + q * 1.7)), dy = u * Math.round(Math.cos(t * 2.3 + q * 2.1) * .8), X = x + (j + .5 + dx) * z, Y = y + (i + .5 + dy) * z; chip(g, X, Y, 15, '', C.blue, '#254a7d'); }));
    g.say(on(s, .3), 320, 38, 'The rest is hard. The dips can sit anywhere on the sheet.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[2, 'Say there are 4 dips and 4 peaks.'], [4.6, 'Each dip has a row, a column and a depth. Only differences of depth count.'], [9.4, 'That leaves $3\\cdot4-1=11$ free choices, so a power up to $11$ looks possible.', {tone: 'red'}], [14.5, 'Most choices give the **wrong number** of peaks. But how many?', {tone: 'gold'}]], {x: 512, top: 72, w: 238, gap: 12});
    g.say(on(s, 17), 173, 388, 'Gupta’s guess says: at most $5$.', {w: 300, tone: 'green'});
  }],
  /* 12 */ [19, 'The question', (g, s) => {
    g.say(on(s, .3), 320, 38, 'How far had Gupta come by July 2026?', {w: 600, size: 20.5, tone: 'bare'});
    span(7).forEach(i => g.fade(go(s, 1 + i * .5, 1.4 + i * .5), () => { const x = 74 + i * 82, last = i === 6; g.box(x - 32, 88, 64, 60, last ? C.sand : C.mint, last ? C.rust : C.teal, 10, 2.4); g.text(x, 119, i + 2, 27, last ? C.brown : C.ink); if (last) g.text(x, 178, '?', 34, C.rust); else g.tick(x, 176, 11); }));
    g.say(on(s, 4.6), 238, 226, 'Up to 7 flips: settled by exact counting', {w: 420, size: 18.5, tone: 'green'});
    g.say(on(s, 8), 170, 316, 'For any $d$, Gupta proved the guess when the pattern splits into separate parts.', {w: 280}); g.say(on(s, 12), 474, 316, '**Eight flips** was the first case with patterns that nobody could control.', {w: 280, tone: 'gold'});
  }],
  /* 13 */ [21, 'The question', (g, s) => {
    g.say(on(s, .3), 320, 38, 'Why not simply count more sheets?', {w: 600, size: 20.5, tone: 'bare'});
    [['7 × 7', '215 820'], ['9 × 9', '1 124 264'], ['12 × 13', '7 025 164']].forEach(([t, v], i) => g.fade(go(s, 1.6 + i * 1.4, 2.1 + i * 1.4), () => { const x = 116 + i * 204; g.box(x - 90, 78, 180, 92, C.paper, C.line, 10, 2); g.text(x, 102, t, 19, C.soft); g.text(x, 138, v, 26, C.deep, 'center', 700); }));
    g.say(on(s, 5.6), 320, 206, 'patterns with exactly 8 flips', {tone: 'bare', size: 18, w: 400});
    g.say(on(s, 8.4), 168, 292, 'A computer can count these sheets exactly.', {w: 260, tone: 'green'}); g.say(on(s, 11.4), 474, 292, 'But a finite list of numbers never proves what happens on **all** bigger sheets.', {w: 290, tone: 'red'});
    g.say(on(s, 15.6), 320, 386, 'You need a reason why a few numbers are enough.', {w: 540, size: 20, tone: 'gold'});
  }],
  /* 14 */ [20, 'The question', (g, s) => {
    g.say(on(s, .3), 320, 40, 'Gupta’s **degree conjecture** for 8 flips', {tone: 'big', size: 23, w: 560});
    g.say(on(s, 1.8), 320, 112, '$\\deg R_{(a,b)}\\le 5\\qquad$ for every split $\\ a+b=8$', {w: 520, size: 24, tone: 'green'});
    g.say(on(s, 4.4), 160, 210, '$a$ dips and $b$ peaks make $8$ flips', {w: 240, to: [434, 132], bend: -10, tone: 'blue'}); g.say(on(s, 8), 478, 210, '$R_{(a,b)}$ counts the patterns that are not of the easy kind.', {w: 270, to: [196, 134], bend: 12});
    g.say(on(s, 12), 320, 302, 'If it is true, the count $p_8$ has total degree $6$, and not $12$.', {w: 540, size: 19.5, tone: 'gold'}); g.say(on(s, 15.4), 320, 372, 'No red dot appears in the picture of its terms.', {w: 540, size: 19, tone: 'bare'});
  }],
  /* 15 */ [19, 'The question', (g, s) => {
    g.say(on(s, .2), 320, 36, 'The problem in one picture', {tone: 'big', size: 23, w: 500});
    const x = 74, y = 318, z = 34; axes(g, x, y, z, 6); powers(g, x, y, z, 6, (a, b) => [...(a + b <= 6 ? IN : OUT), go(s, .6 + (a + b) * .1, 1 + (a + b) * .1), 8]); g.grow([[x - 18, y - 6.5 * z - 6], [x + 6.5 * z + 6, y + 18]], go(s, 2.6, 3.6), C.rust, 4);
    g.stack(s, [[2, 'Folds are grids of numbers.'], [4.4, 'Flips are peaks and dips.'], [6.8, 'The count for 8 flips is a polynomial in $m$ and $n$.'], [9.8, '**Are all the red terms zero?**', {tone: 'gold', size: 20}]], {x: 500, top: 66, w: 262, gap: 9});
    g.say(on(s, 13), 478, 366, 'Simon Watts answered it in a preprint in August 2026. **The next film shows how.**', {w: 296, size: 18.5, tone: 'green'});
  }]
]};
});
