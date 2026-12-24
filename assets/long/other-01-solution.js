longFilms.add('other-01-solution', K => {
const {span, sum, minus, C, go, mix, on, card, chip, HUES} = K;
/* ---- a grid with M tiles across and N down. Tile [i, j]: i steps right, j steps down. Its diagonal is i + j ---- */
const M = 5, N = 4, ALL = M * N, cells = (m, n) => span(m * n).map(k => [k % m, Math.floor(k / m)]), ORDER = cells(M, N).sort((a, b) => a[0] + a[1] - b[0] - b[1] || a[0] - b[0]), key = c => c.join();
const spread = (A, m = M, n = N) => { const has = new Set(A.map(key)), out = []; for (const [i, j] of A) for (const c of [[i + 1, j], [i, j + 1], [i - 1, j], [i, j - 1]]) if (c[0] >= 0 && c[1] >= 0 && c[0] < m && c[1] < n && !has.has(key(c))) { has.add(key(c)); out.push(c); } return out; };
const first = s => ORDER.slice(0, s), F = s => s + spread(first(s)).length, few = c => Math.min(c, ALL - c), RANK = span(M + N - 1).map(d => ORDER.filter(c => c[0] + c[1] === d)), B = RANK.map((_, d) => sum(RANK.slice(0, d + 1).map(r => r.length)));
const MID = Math.floor((M + N - 1) / 2), price = ([i, j]) => i + j <= MID ? i : M - i, pay = A => sum(A.map(price)), best = (m, n) => { const v = cells(m, n).map(c => c[0] + c[1]).sort((a, b) => a - b), k = v[v.length >> 1]; return sum(v.map(x => Math.abs(x - k))); };
const exact = (m, n) => { const r = Math.min(m, n), s = Math.max(m, n); return r * (3 * s * s + r * r - 4 + 3 * ((r + s) % 2)) / 12; };
// Every puddle of 6 tiles in the corner, as row lengths, and how many tiles get wet next.
const puddle = L => L.flatMap((v, j) => span(v).map(i => [i, j])), SIXES = (function make(left, max, rows) { return left === 0 ? [[]] : rows === 0 ? [] : span(Math.min(left, max)).flatMap(k => make(left - k - 1, k + 1, rows - 1).map(r => [k + 1, ...r])); })(6, M, N).map(L => [L, spread(puddle(L)).length]).sort((a, b) => a[1] - b[1] || b[0][0] - a[0][0]);
const SHAPE = [4, 2, 2, 0], CHAIN = [2, 6, 12, 18];
/* ---- drawing ---- */
const WET = [C.blue, '#254a7d', '#fff'], NEXT = ['#a9c6ea', C.blue, C.ink], DRY = [C.paper, C.line, C.ink];
const grid = (g, x, y, z, look, word = () => '', size = z * .46, m = M, n = N) => cells(m, n).forEach(c => card(g, x + (c[0] + .5) * z, y + (c[1] + .5) * z, z - 4, word(c), ...[...(look(c) || DRY), C.ink].slice(0, 3), size)), at = (x, y, z, [i, j]) => [x + (i + .5) * z, y + (j + .5) * z];
const G = [36, 84, 66];
/* ---- a sheet of paper, to fold inside out ---- */
const beside = (h, i, j) => [[i - 1, j], [i + 1, j], [i, j - 1], [i, j + 1]].filter(([a, b]) => h[a]?.[b] !== undefined).map(([a, b]) => h[a][b]), flip = (h, i, j) => { const d = new Set(beside(h, i, j).map(v => v - h[i][j])); return d.size === 1 ? 2 * [...d][0] : 0; };
const after = (h, moves) => { const q = h.map(r => [...r]); for (const [i, j] of moves) q[i][j] += flip(q, i, j); return q; }, apart = (h, q) => { const p = h.flatMap((r, i) => r.map((v, j) => (q[i][j] - v) / 2)).sort((a, b) => a - b), k = p[p.length >> 1]; return sum(p.map(v => Math.abs(v - k))); };
const DOWN = span(3).map(i => span(4).map(j => 5 - i - j)), UP = span(3).map(i => span(4).map(j => i + j)), PLAN = (() => { const q = DOWN.map(r => [...r]), out = []; for (let d = apart(q, UP); d; d--) { const t = cells(4, 3).map(([j, i]) => [i, j]).find(([i, j]) => { const e = flip(q, i, j); if (!e) return false; q[i][j] += e; if (apart(q, UP) < d) return true; q[i][j] -= e; return false; }); out.push(t); } return out; })();
const side = (h, i, j) => (i % 2 ? 1 : -1) * Math.sign(h[i][j + 1] - h[i][j]), row = (h, i, j) => Math.sign(h[i + 1][j] - h[i][j]);
function sheet(g, h, {x, y, w, t, slant, thick = 5, tile}) {
  const m = h.length, n = h[0].length, P = (i, j) => [x + j * w + i % 2 * slant, y + i * t], [a, b, u] = tile || [-1, -1, 0], q = tile && u > .5 ? after(h, [[a, b]]) : h, W = z => z ? thick * Math.abs(1 - 2 * u) : thick, crease = (p, r, v, k) => { if (k > .3) g.line([p, r], v > 0 ? C.red : C.blue, k, v > 0 ? null : [k * .4, k * 2]); };
  span(m).forEach(i => span(n).forEach(j => g.area([P(i, j), P(i, j + 1), P(i + 1, j + 1), P(i + 1, j)], i === a && j === b ? C.gold : (i + j) % 2 ? '#e4efea' : '#f3f8f5')));
  span(m).forEach(i => span(n - 1).forEach(j => crease(P(i, j + 1), P(i + 1, j + 1), side(q, i, j), W(i === a && (j === b || j + 1 === b))))); span(m - 1).forEach(i => span(n).forEach(j => crease(P(i + 1, j), P(i + 1, j + 1), row(q, i, j), W(j === b && (i === a || i + 1 === a)))));
  g.area([...span(m + 1).map(i => P(i, 0)), ...span(m + 1).reverse().map(i => P(i, n))], null, C.teal, 2); q.forEach((r, i) => r.forEach((v, j) => g.text((P(i, j)[0] + P(i + 1, j + 1)[0]) / 2, y + (i + .5) * t, minus(v), 24)));
}
return {name: 'Turning a fold inside out: the solution', poster: 178, logic: {M, N, ORDER, spread, first, F, few, RANK, B, MID, price, pay, best, exact, SIXES, SHAPE, puddle, CHAIN, beside, flip, after, apart, DOWN, UP, PLAN, side, row}, scenes: [
  /* 1 */ [20, 'The answer', (g, s) => {
    g.say(on(s, .3), 320, 38, 'In August 2026 **Simon Watts** proved Gupta’s guess.', {w: 610, size: 20.5, tone: 'bare'});
    g.say(on(s, 2), 320, 112, '$\\displaystyle\\operatorname{diam}\\mathrm{OFG}(M_{m,n})=\\frac{r}{12}\\left(3s^2+r^2-4+3\\varepsilon\\right)$', {w: 600, size: 22, tone: 'green'});
    g.say(on(s, 4.6), 118, 212, '$r$ is the shorter side of the sheet, $s$ the longer one', {w: 190, size: 17.5, to: [366, 140], bend: -16}); g.say(on(s, 8), 512, 212, '$\\varepsilon=1$ if $m+n$ is odd,\n$\\varepsilon=0$ if it is even', {w: 220, size: 17.5, to: [560, 134], bend: 8});
    [[3, 3], [3, 4], [10, 10]].forEach(([m, n], k) => g.fade(go(s, 11 + k * 1.4, 11.5 + k * 1.4), () => { const x = 120 + k * 200; g.box(x - 74, 268, 148, 112, C.paper, C.line, 10, 2); g.text(x, 292, m + ' × ' + n, 21, C.soft); g.text(x, 332, exact(m, n), 38, C.deep, 'center', 700); g.text(x, 364, 'flips', 17, C.soft, 'center', 500); }));
    g.say(on(s, 16), 320, 406, 'Now let’s see why nothing can beat it.', {tone: 'bare', w: 500});
  }],
  /* 2 */ [20, 'The answer', (g, s) => {
    const L = s < 5 ? -1 : Math.min(6, Math.floor((s - 5) / .9)); grid(g, ...G, c => c[0] + c[1] <= L ? WET : null, c => c[0] + c[1]);
    g.say(on(s, .3), 320, 38, 'Remember the flood. Our example has 5 × 4 tiles.', {w: 600, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'A flood is a chain of wet sizes $c_1<c_2<\\cdots$'], [4.6, 'Each size scores: wet or dry tiles, whichever is fewer.', {tone: 'gold'}], [12.4, 'Here: $1+3+6+10$ $+6+3+1=30$', {tone: 'green'}]], {x: 512, top: 84, w: 236, gap: 14});
    if (L >= 0) g.fade(on(s, 5), () => { g.text(201, 372, B[L] + ' wet, ' + (ALL - B[L]) + ' dry', 21, C.blue); });
    g.say(on(s, 15.4), 512, 372, 'To show: **no flood scores more than 30.**', {w: 236, tone: 'gold'});
  }],
  /* 3 */ [20, 'The slowest flood', (g, s) => {
    const n = Math.max(0, Math.min(ALL, Math.floor((s - 3) / .36))), show = s < 11.4, six = first(8), nx = spread(six).map(key); grid(g, ...G, c => { const p = ORDER.findIndex(o => key(o) === key(c)); return show ? (p < n ? HUES[p % 2 ? 0 : 0] : null) : p < 8 ? WET : nx.includes(key(c)) ? NEXT : null; }, c => { const p = ORDER.findIndex(o => key(o) === key(c)); return p < n ? p + 1 : ''; });
    g.say(on(s, .3), 320, 38, 'First step: which puddle spreads the **slowest**?', {w: 600, size: 20.5, tone: 'bare'});
    g.stack(s, [[2.4, 'Number the tiles one diagonal after another.', {tone: 'gold'}], [6.4, '$I(s)$: the first $s$ tiles in this order', {tone: 'blue'}], [11.4, 'Take $I(8)$. The next level wets **4 more** tiles.'], [15, 'Claim: no other puddle of the same size gets away with fewer.', {tone: 'green'}]], {x: 512, top: 74, w: 236, gap: 12});
  }],
  /* 4 */ [24, 'The slowest flood', (g, s) => {
    const A = puddle(SHAPE), nx = spread(A), r = s < 6 ? -1 : Math.min(3, Math.floor((s - 6) / 3)); grid(g, ...G, c => A.some(a => key(a) === key(c)) ? WET : nx.some(a => key(a) === key(c)) && c[1] <= r ? NEXT : null, c => nx.some(a => key(a) === key(c)) && c[1] <= r ? '+' : '');
    if (r >= 0 && s < 18) g.glow(1, G[0] - 1, G[1] + r * G[2], M * G[2], G[2] - 2, s);
    g.say(on(s, .3), 320, 38, 'Any puddle in the corner has rows that get shorter and shorter.', {w: 610, size: 19.5, tone: 'bare'});
    g.say(on(s, 2.4), 512, 100, 'Row lengths $a_0\\ge a_1\\ge a_2\\ge a_3$:\n$4,\\ 2,\\ 2,\\ 0$', {w: 250, size: 17.5, tone: 'blue'});
    [['**Row 1:** one new tile at its end', 6], ['**Drop** from 4 to 2: two new', 9], ['**No drop**, still 2: one new', 12], ['**Drop** from 2 to 0: two new', 15]].forEach(([t, a], i) => g.say(on(s, a), 512, 178 + i * 44, t, {w: 256, size: 16.5, tone: i === r && s < 18 ? 'gold' : 'bare'}));
    g.say(on(s, 18.4), 512, 374, 'So the rows tell you $q$, the number of new tiles. Here $q=6$.', {w: 250, tone: 'green'});
  }],
  /* 5 */ [25, 'The slowest flood', (g, s) => {
    const q = 3, late = s > 14; grid(g, ...G, c => late ? (M - 1 - c[0] + N - 1 - c[1] < q ? null : WET) : c[0] + c[1] <= q - 2 ? WET : null, c => late ? (M - 1 - c[0] + N - 1 - c[1] < q ? '·' : '') : c[0] + c[1] <= q - 2 ? '' : '');
    g.say(on(s, .3), 320, 38, 'Few new tiles mean a small puddle, or one that is nearly full.', {w: 610, size: 19.5, tone: 'bare'});
    g.say(on(s, 2.6), 512, 112, 'Each row adds at least 1 new tile, and each drop adds its size.', {w: 240}); g.say(on(s, 6.4, 13.6), 512, 214, 'With only $q=3$ new tiles, row $j$ can be at most $q-1-j$ long.', {w: 240, tone: 'gold'}); g.say(on(s, 10, 13.6), 512, 318, 'So at most\n$2+1=\\frac{q(q-1)}{2}=3$ tiles are wet.', {w: 240, tone: 'green'});
    g.say(on(s, 14.2), 512, 214, 'If the top row is full, count the **dry** tiles in the same way.', {w: 240, tone: 'gold'}); g.say(on(s, 17.6), 512, 306, 'At most\n$3+2+1=\\frac{q(q+1)}{2}=6$ are dry.', {w: 240, tone: 'green'});
    g.say(on(s, 20.6), 320, 392, 'And the diagonal order spreads by at most $q$ at every such size.', {w: 590, size: 19, tone: 'blue'});
  }],
  /* 6 */ [20, 'The slowest flood', (g, s) => {
    const n = SIXES.length, per = 4, z = 20; SIXES.forEach(([L, v], k) => { const c = k % per, r = Math.floor(k / per), x = 34 + c * 156, y = 70 + r * 124; g.fade(go(s, .8 + k * .5, 1.3 + k * .5), () => { const A = puddle(L).map(key), nx = spread(puddle(L)).map(key); grid(g, x, y, z, c => A.includes(key(c)) ? WET : nx.includes(key(c)) ? NEXT : null); g.text(x + 50, y + 96, '+' + v, 22, v === 4 ? C.deep : C.soft); }); });
    g.say(on(s, .3), 320, 38, 'Here is every puddle with 6 tiles, and how many get wet next.', {w: 610, size: 19.5, tone: 'bare'});
    g.glow(on(s, 7.4), 26, 64, 116, 114, s); g.say(on(s, 7.6), 174, 336, 'Nothing beats $+4$. The staircase gets it.', {w: 290, tone: 'gold'}); g.say(on(s, 10), 478, 336, 'It starts the diagonal order.', {w: 290});
    g.say(on(s, 13), 320, 396, 'Proved for every size: $\\ \\nu(s)=F(s)$, where $F(s)$ is what follows $I(s)$.', {w: 590, size: 18.5, tone: 'green'});
  }],
  /* 7 */ [21, 'A price on every tile', (g, s) => {
    const k = c => on(s, 3.6 + (c[0] + c[1]) * .9); grid(g, ...G, c => c[0] + c[1] <= MID ? HUES[0] : HUES[5]); cells(M, N).forEach(c => g.fade(k(c), () => g.text(...at(...G, c), price(c), 30)));
    g.say(on(s, .3), 320, 38, 'Second step, the new idea: give every tile a **price**.', {w: 600, size: 20.5, tone: 'bare'});
    g.say(on(s, 3), 512, 112, '**Up to the middle diagonal:** count the tiles to the left of it.', {w: 240, tone: 'green'}); g.say(on(s, 8.2), 512, 214, '**After the middle:** count from the tile to the right edge.', {w: 240, tone: 'gold'});
    g.say(on(s, 12.4), 512, 306, '$i$ is the number of tiles to the left, $m=5$ is the width.', {w: 240, size: 17.5}); g.say(on(s, 15.4), 512, 380, '$\\lambda(i,j)=i\\ $ or $\\ m-i$', {w: 240, size: 20, tone: 'green'});
  }],
  /* 8 */ [22, 'A price on every tile', (g, s) => {
    const d = 3, q = s < 6.4 ? -1 : Math.min(3, Math.floor((s - 6.4) / 1.6)), T = RANK[d]; grid(g, ...G, c => c[0] + c[1] === d ? HUES[1] : c[0] + c[1] < d ? (q >= 0 && c[1] === T[q][1] && s < 12.8 ? NEXT : s > 12.8 ? NEXT : HUES[0]) : null, c => c[0] + c[1] === d ? price(c) : '', 30);
    if (q >= 0 && s < 12.8 && price(T[q])) { const [x, y] = at(...G, T[q]); g.span(1, [G[0] + 4, y + 24], [x - 36, y + 24]); }
    g.say(on(s, .3), 320, 38, 'Add the prices along one diagonal.', {w: 600, size: 20.5, tone: 'bare'});
    g.say(on(s, 2.4), 512, 104, 'This diagonal costs\n$0+1+2+3=6$.', {w: 240, tone: 'gold'}); g.say(on(s, 6.4), 512, 194, 'Each price counts the tiles to its left. They all lie on earlier diagonals.', {w: 240});
    g.say(on(s, 12.8), 512, 296, 'Together they are **all** 6 earlier tiles. So the diagonal costs what the flood scores: $6$.', {w: 240, tone: 'green'}); g.say(on(s, 18), 201, 384, 'After the middle, the prices count the dry tiles instead.', {w: 330, tone: 'blue'});
  }],
  /* 9 */ [18, 'A price on every tile', (g, s) => {
    const q = s < 2.4 ? -1 : Math.min(6, Math.floor((s - 2.4) / 1.1)), x = 36, y = 84, z = 58; grid(g, x, y, z, c => c[0] + c[1] === q + 1 && s < 10.4 ? HUES[1] : c[0] + c[1] <= MID ? HUES[0] : HUES[5], price, 27);
    g.say(on(s, .3), 320, 38, 'Now add up the prices of the whole grid.', {w: 600, size: 20.5, tone: 'bare'});
    span(7).forEach(i => g.fade(go(s, 2.4 + i * 1.1, 2.8 + i * 1.1), () => { const v = pay(RANK[i + 1]); chip(g, 372 + i * 37, 130, 16, v, ...HUES[i === q && s < 10.4 ? 1 : 0]); if (i) g.text(353.5 + i * 37, 130, '+', 17, C.soft); }));
    g.say(on(s, 2.4), 484, 92, 'one diagonal after another', {tone: 'bare', size: 17, w: 260}); g.say(on(s, 10.4), 484, 188, '$=30=D(5,4)$', {size: 24, tone: 'gold', w: 270});
    g.say(on(s, 12.4), 320, 362, 'So the whole grid costs exactly what the diagonal flood scores: $\\ \\displaystyle\\sum_{v}\\lambda(v)=D(m,n)$', {w: 560, size: 19, tone: 'green'});
  }],
  /* 10 */ [25, 'A price on every tile', (g, s) => {
    const z = 60, n = s < 4 ? 8 : Math.min(19, 1 + Math.floor((s - 4) / .95)), A = first(n).map(key), nx = spread(first(n)), P = pay(nx); grid(g, 36, 74, z, c => A.includes(key(c)) ? WET : nx.some(o => key(o) === key(c)) ? HUES[1] : null, price, 25);
    g.say(on(s, .3), 320, 34, 'What do the **new** tiles of one step cost?', {w: 600, size: 20.5, tone: 'bare'});
    g.text(186, 340, n + ' wet, ' + (ALL - n) + ' dry', 20, C.blue);
    [['the new tiles cost', P, C.gold, C.brown], ['the step scores', few(n), C.mint, C.teal]].forEach(([t, v, f, e], i) => { const y = 112 + i * 62; g.text(372, y - 20, t, 17, C.soft, 'left', 500); g.box(372, y - 8, 16 * v, 28, f, e, 5, 2); g.text(382 + 16 * v, y + 7, v, 21, C.ink, 'left'); });
    g.say(on(s, 2.6), 506, 240, 'Gold tiles pay **at least** the score, at every size.', {w: 250, tone: 'gold'});
    g.say(on(s, 8.4, 14.6), 506, 326, 'One more wet tile: gold moves one step right, and that costs 1 more.', {w: 250}); g.say(on(s, 15), 506, 326, 'After the middle, a step right costs 1 less.', {w: 250});
    g.say(on(s, 18.4), 320, 398, '$\\displaystyle\\lambda(J(s))\\ge\\min(s,N-s)$, where $J(s)$ is the set of new tiles', {w: 590, size: 19, tone: 'green'});
  }],
  /* 11 */ [20, 'A price on every tile', (g, s) => {
    const k = s < 4 ? 0 : Math.min(3, Math.floor((s - 4) / 2.6)), n = 10 + k, A = first(n).map(key), nx = spread(first(n)); grid(g, ...G, c => A.includes(key(c)) ? WET : nx.some(o => key(o) === key(c)) ? HUES[1] : null, price, 28);
    g.say(on(s, .3), 320, 38, 'At the middle diagonal the prices change. Check it by hand.', {w: 610, size: 19.5, tone: 'bare'});
    g.say(on(s, 2), 512, 106, 'Let $k$ tiles of the middle diagonal be wet.', {w: 240, tone: 'blue'}); span(4).forEach(i => g.fade(on(s, 4 + i * 2.6), () => { const y = 160 + i * 34, hot = i === k; g.text(398, y, 'k = ' + i, 18, hot ? C.ink : C.soft, 'left'); g.text(494, y, 'cost ' + pay(spread(first(10 + i))), 18, hot ? C.brown : C.soft); g.text(626, y, 'score ' + few(10 + i), 18, hot ? C.deep : C.soft, 'right'); }));
    g.say(on(s, 14), 512, 334, 'The surplus is $k(4-k)$: $0,3,4,3$. It is **never below 0**.', {w: 240, tone: 'green'}); 
  }],
  /* 12 */ [25, 'Nobody pays twice', (g, s) => {
    const q = s < 3 ? -1 : Math.min(3, Math.floor((s - 3) / 2.6)), z = 60, set = CHAIN.map(c => spread(first(c)).map(key)), hue = [HUES[1], HUES[2], HUES[3], HUES[4]]; grid(g, 36, 78, z, c => { const i = set.findIndex((S, i) => i <= q && S.includes(key(c))); return i >= 0 ? hue[i] : null; }, price, 25);
    g.say(on(s, .3), 320, 38, 'Third step: take **any** chain, for example $2,6,12,18$.', {w: 600, size: 20.5, tone: 'bare'});
    CHAIN.forEach((c, i) => g.fade(on(s, 3 + i * 2.6), () => { const y = 82 + i * 33; g.box(384, y - 13, 26, 26, ...hue[i], 5, 2); g.text(420, y, 'after ' + c + ':', 18, C.ink, 'left'); g.text(622, y, 'cost ' + pay(spread(first(c))) + ' ≥ ' + few(c), 18, C.ink, 'right'); }));
    g.say(on(s, 13.6), 506, 254, 'The next size is at least $\\nu(c)$. So these sets **never overlap**.', {w: 250, tone: 'gold'});
    g.say(on(s, 17.2), 506, 338, 'So they cost at most the whole grid.', {w: 250}); g.say(on(s, 20.4), 320, 402, '$\\text{score}\\ \\le\\ \\text{price of the new tiles}\\ \\le\\ \\text{price of the grid}=D(m,n)$', {w: 596, size: 17.5, tone: 'green'});
  }],
  /* 13 */ [21, 'The exact distance', (g, s) => {
    g.say(on(s, .3), 320, 38, 'So the two slopes really are the farthest folds.', {w: 600, size: 20.5, tone: 'bare'});
    g.say(on(s, 2), 170, 108, 'Gupta: at least $D(m,n)$', {w: 280, size: 19}); g.say(on(s, 3.6), 470, 108, 'Watts: at most $D(m,n)$', {w: 280, size: 19}); g.say(on(s, 5.4), 320, 164, '$\\operatorname{diam}\\mathrm{OFG}(M_{m,n})=D(m,n)$', {w: 420, size: 22, tone: 'green'});
    g.say(on(s, 8.4), 320, 220, 'Adding up all $|(i+j)-K|$ with school algebra gives the short formula. For 5 × 4 tiles:', {w: 590, size: 18, tone: 'bare'});
    g.say(on(s, 11), 320, 292, '$\\displaystyle\\frac{4}{12}\\left(3\\cdot5^2+4^2-4+3\\right)=\\frac{4}{12}\\cdot90=30$', {w: 540, size: 21, tone: 'gold'}); g.say(on(s, 15), 320, 380, 'No list of folds is needed. For $100\\times100$ tiles the answer is $333\\,300$ flips.', {w: 560, size: 19, tone: 'blue'});
  }],
  /* 14 */ [23, 'The exact distance', (g, s) => {
    const each = 1.15, from = 2.4, q = Math.max(0, Math.min(14, (s - from) / each)), i = Math.min(13, Math.floor(q)); sheet(g, after(DOWN, PLAN.slice(0, q >= 14 ? 14 : i)), {x: 30, y: 92, w: 82, t: 80, slant: 24, tile: s > from && q < 14 ? [...PLAN[i], go(q - i, .1, .85)] : null});
    g.say(on(s, .3), 320, 38, 'Watch a 3 × 4 sheet make the longest journey.', {w: 600, size: 20.5, tone: 'bare'});
    g.fade(on(s, 1.4), () => { g.disc(512, 138, 46, C.sand, C.rust, 4); g.text(512, 138, Math.floor(q), 46, C.brown); }); g.say(on(s, 1.4), 512, 202, 'flips so far', {tone: 'bare', size: 18});
    g.say(on(s, 6), 512, 262, 'Each flip changes one number by 2.', {w: 230}); g.say(on(s, 10), 512, 340, '$\\frac{3}{12}(3\\cdot4^2+3^2-4+3)$\n$=14$', {w: 240, tone: 'green', size: 19}); g.say(on(s, 19), 200, 380, 'Every crease has switched. **No pair of folds is further apart.**', {w: 340, tone: 'gold'});
  }],
  /* 15 */ [17, 'The exact distance', (g, s) => {
    g.say(on(s, .3), 320, 38, 'Older answers drop out of the formula.', {w: 600, size: 20.5, tone: 'bare'});
    const col = (x, a, title, f, list) => { g.say(on(s, a), x, 92, title, {tone: 'bare', size: 19.5, w: 280}); g.say(on(s, a + 1), x, 146, f, {tone: 'green', size: 22, w: 280}); list.forEach(([m, n], i) => g.fade(go(s, a + 2 + i * .5, a + 2.4 + i * .5), () => { const y = 200 + i * 38; g.text(x - 66, y, m + ' × ' + n, 20, C.soft, 'left'); g.text(x + 66, y, exact(m, n), 23, C.deep, 'right'); })); };
    col(170, 1.6, '**Two rows** (2025)', '$\\lceil n^2/2\\rceil$', [[2, 3], [2, 4], [2, 5], [2, 10]]); col(470, 6, '**Square sheets**', '$\\frac{1}{3}(n^3-n)$', [[3, 3], [4, 4], [5, 5], [10, 10]]);
    g.say(on(s, 11), 320, 382, 'Double the side of a square sheet, and the journey gets about **8 times** as long.', {w: 560, size: 19, tone: 'gold'});
  }],
  /* 16 */ [21, 'What is certain', (g, s) => {
    g.say(on(s, .2), 320, 34, 'What is certain, and what isn’t', {tone: 'big', size: 23, w: 560});
    [[1.2, 'Lean 4, a program that checks proofs, confirms the result for the grids of numbers.', 'green', ''], [5, 'A computer searched the whole map for 13 small sheets, up to 4 × 5. The formula fits them all.', 'green', ''], [9.6, 'The paper is a preprint. It hasn’t been refereed yet. Gupta’s newer version credits it.', '', '!'], [14, 'The rule tests one corner at a time. It doesn’t promise that a whole big sheet folds flat.', 'gold', '?']].forEach(([a, t, tone, m], i) => { const y = 94 + i * 74; g.fade(on(s, a), () => { g.disc(48, y, 21, m ? C.sand : C.mint, m ? C.rust : C.teal, 3); if (m) g.text(48, y, m, 25, C.brown, 'center', 700); else g.tick(48, y, 10); }); g.say(on(s, a), 350, y, t, {w: 530, size: 18.5, tone}); });
    g.say(on(s, 17.6), 320, 396, 'Now we know the longest way from one fold to another.', {w: 600, size: 19.5, tone: 'green'});
  }]
]};
});
