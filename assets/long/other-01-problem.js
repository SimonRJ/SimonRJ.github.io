longFilms.add('other-01-problem', K => {
const {span, sum, minus, C, ease, go, mix, on, card, chip, years, HUES} = K;
/* ---- numbers on tiles: neighbours differ by 1. A tile can flip when it is a peak or a dip ---- */
const beside = (h, i, j) => [[i - 1, j], [i + 1, j], [i, j - 1], [i, j + 1]].filter(([a, b]) => h[a]?.[b] !== undefined).map(([a, b]) => h[a][b]);
const step = (h, i, j) => { const d = new Set(beside(h, i, j).map(v => v - h[i][j])); return d.size === 1 ? 2 * [...d][0] : 0; };
const table = (m, n, f) => span(m).map(i => span(n).map(j => f(i, j))), flat = h => h.flat();
const gaps = (h, q) => flat(h.map((r, i) => r.map((v, j) => (q[i][j] - v) / 2))), cost = (p, k) => sum(p.map(v => Math.abs(v - k))), apart = (h, q) => { const p = gaps(h, q).sort((a, b) => a - b); return cost(p, p[p.length >> 1]); };
const after = (h, moves) => { const q = h.map(r => [...r]); for (const [i, j] of moves) q[i][j] += step(q, i, j); return q; };
const route = (h, goal) => { const q = h.map(r => [...r]), out = []; for (let d = apart(q, goal); d; d--) { const t = span(h.length * h[0].length).map(k => [Math.floor(k / h[0].length), k % h[0].length]).find(([i, j]) => { const e = step(q, i, j); if (!e) return false; q[i][j] += e; if (apart(q, goal) < d) return true; q[i][j] -= e; return false; }); out.push(t); } return out; };
const DOWN = table(3, 3, (i, j) => 4 - i - j), UP = table(3, 3, (i, j) => i + j), FAR = route(DOWN, UP), CLASSIC = table(3, 3, (i, j) => (i + j) % 2), MIXED = [[2, 1, 2], [1, 0, 1], [2, 1, 0]];
// All six folds of a 2 × 2 sheet, as [top left, top right, bottom left, bottom right].
const SIX = [[0, 1, 1, 0], [1, 0, 0, 1], [0, 1, 1, 2], [2, 1, 1, 0], [1, 0, 2, 1], [1, 2, 0, 1]].map(v => [[v[0], v[1]], [v[2], v[3]]]);
/* ---- the sheet: solid orange creases are mountains, dashed blue ones are valleys ---- */
const MT = C.red, VL = C.blue, side = (h, i, j) => (i % 2 ? 1 : -1) * Math.sign(h[i][j + 1] - h[i][j]), row = (h, i, j) => Math.sign(h[i + 1][j] - h[i][j]);
const crease = (g, p, q, v, w) => { if (w > .3) g.line([p, q], v > 0 ? MT : VL, w, v > 0 ? null : [w * .4, w * 2]); };
function sheet(g, h, {x, y, w, t, slant, thick = 5, tile, can, look, k = 1, nums = 0, size = 26}) {
  const m = h.length, n = h[0].length, P = (i, j) => [x + j * w + i % 2 * slant, y + i * t], [a, b, u] = tile || [-1, -1, 0], shown = tile && u > .5 ? after(h, [[a, b]]) : h, W = z => z ? thick * Math.abs(1 - 2 * u) : thick;
  span(m).forEach(i => span(n).forEach(j => g.area([P(i, j), P(i, j + 1), P(i + 1, j + 1), P(i + 1, j)], look?.(i, j) || (i === a && j === b ? C.gold : can && step(shown, i, j) ? C.sand : (i + j) % 2 ? '#e4efea' : '#f3f8f5'))));
  g.fade(k, () => { span(m).forEach(i => span(n - 1).forEach(j => crease(g, P(i, j + 1), P(i + 1, j + 1), side(shown, i, j), W(i === a && (j === b || j + 1 === b))))); span(m - 1).forEach(i => span(n).forEach(j => crease(g, P(i + 1, j), P(i + 1, j + 1), row(shown, i, j), W(j === b && (i === a || i + 1 === a))))); });
  g.area([...span(m + 1).map(i => P(i, 0)), ...span(m + 1).reverse().map(i => P(i, n))], null, C.teal, 2);
  const mid = (i, j) => [(P(i, j)[0] + P(i + 1, j + 1)[0]) / 2, y + (i + .5) * t]; g.fade(nums, () => shown.forEach((r, i) => r.forEach((v, j) => g.text(...mid(i, j), minus(v), size)))); return {P, mid, shown};
}
const BIG = {x: 34, y: 92, w: 104, t: 84, slant: 26};
/* ---- the sheet in space. th = 0 is flat, th = π/2 is folded away. Every tile stays a stiff parallelogram ---- */
function space(th, m, n, a = 1, b = 1, gam = 1.15) { const T = Math.tan(gam), q = Math.sqrt(1 + (Math.cos(th) * T) ** 2), H = a * Math.sin(th) * Math.sin(gam), L = a * Math.sqrt(1 - (Math.sin(th) * Math.sin(gam)) ** 2), S = b * Math.cos(th) * T / q, V = b / q; return table(m + 1, n + 1, (i, j) => [j * L + i % 2 * V, i * S, j % 2 * H]); }
function folded(g, cx, cy, u, th, m, n) {
  const P = space(th, m, n), F = P.flat(), c = [0, 1, 2].map(k => (Math.max(...F.map(p => p[k])) + Math.min(...F.map(p => p[k]))) / 2), A = -.42, B = .95;
  const at = p => { const [x, y, z] = p.map((v, k) => v - c[k]), X = x * Math.cos(A) - y * Math.sin(A), Y = x * Math.sin(A) + y * Math.cos(A); return [cx + X * u, cy + (Y * Math.cos(B) - z * Math.sin(B)) * u, Y * Math.sin(B) + z * Math.cos(B)]; };
  const Q = P.map(r => r.map(at)), tiles = span(m).flatMap(i => span(n).map(j => [Q[i][j], Q[i][j + 1], Q[i + 1][j + 1], Q[i + 1][j], j % 2, i % 2])).sort((p, q) => sum(p.slice(0, 4).map(v => v[2])) - sum(q.slice(0, 4).map(v => v[2])));
  const f = Math.min(1, th * 1.6); tiles.forEach(t => { g.area(t.slice(0, 4), C.mint, C.teal, 1.6); g.fade(f * (t[4] ? .42 : 0) + f * (t[5] ? .16 : 0), () => g.area(t.slice(0, 4), C.teal)); });
}
/* ---- one inner corner: up, left and down crowd together, right stands alone ---- */
const ARMS = {u: [-.42, -.92], l: [-1, 0], d: [-.42, .92], r: [1, 0]}, LEGAL = ['u', 'l', 'd'].flatMap(o => [1, -1].map(z => Object.fromEntries(['u', 'l', 'd', 'r'].map(a => [a, a === o ? -z : z]))));
const corner = (g, cx, cy, r, v, w) => { for (const a in ARMS) crease(g, [cx, cy], [cx + ARMS[a][0] * r, cy + ARMS[a][1] * r], v[a], w); g.disc(cx, cy, w * .8, C.ink); };
/* ---- water on a grid ---- */
const wet = (cells, n) => { const has = new Set(cells.map(String)); return cells.flatMap(([i, j]) => [[i + 1, j], [i, j + 1], [i - 1, j], [i, j - 1]]).filter(c => c.every(v => v >= 0 && v < n) && !has.has(String(c)) && has.add(String(c))); };
const STAIRS = [[0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [2, 0]], BLOCK = [[0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2]];
const pool = (g, x, y, z, n, k) => span(n * n).forEach(c => { const i = Math.floor(c / n), j = c % n, v = k(i, j); g.box(x + j * z + 1, y + i * z + 1, z - 2, z - 2, C.paper, C.line, 3); if (v) g.fade(v[0], () => g.box(x + j * z + 1, y + i * z + 1, z - 2, z - 2, v[1] ? '#a9c6ea' : C.blue, v[1] ? C.blue : '#254a7d', 3)); });
const DIAG = [1, 3, 6, 8], OTHER = [2, 5, 8], score = c => sum(c.map(v => Math.min(v, 9 - v))), RISK = [[0, 1, 2], [1, 2, 3], [2, 3, 4]], WET2 = [[0, 0], [0, 1]], YEARS = ['1970', '2014', '2025', '2026'];
return {name: 'Turning a fold inside out: the problem', poster: 172, logic: {beside, step, apart, after, route, DOWN, UP, FAR, CLASSIC, MIXED, SIX, side, row, space, ARMS, LEGAL, wet, STAIRS, BLOCK, DIAG, OTHER, score}, scenes: [
  /* 1 */ [16, 'A fold for space', (g, s) => {
    const th = .06 + 1.36 * (go(s, 1.4, 6) - go(s, 7.4, 11) + go(s, 13, 16.4) * .62); folded(g, 196, 232, 47, th, 6, 7);
    g.say(on(s, .3), 320, 40, 'Pull two corners apart and this sheet opens. Push them, and it packs flat.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[2.6, 'It is called the **Miura-ori**. The Japanese engineer **Koryo Miura** devised it in 1970.'], [7, 'In 1995 a satellite carried its solar panels into space folded this way.', {tone: 'gold'}], [11, 'Every tile stays stiff. Only the **creases** bend.', {tone: 'blue'}]], {x: 512, top: 68, w: 230});
  }],
  /* 2 */ [20, 'A fold for space', (g, s) => {
    const k = go(s, .8, 2.2); sheet(g, CLASSIC, {...BIG, k});
    g.say(on(s, .3), 320, 40, 'Open it out, and look at the creases of a sheet with 3 × 3 tiles.', {w: 610, size: 20, tone: 'bare'});
    const bend = (x, y, z, a) => { const u = go(s, a, a + 1.2) * 30; g.fade(on(s, a), () => { g.line([[x - 52, y + z * u * .5], [x, y - z * u * .5], [x + 52, y + z * u * .5]], C.teal, 5); g.disc(x, y - z * u * .5, 6, z > 0 ? MT : VL); }); };
    bend(512, 106, 1, 3); g.say(on(s, 3), 512, 156, '**Mountain fold:** it points up. We draw it solid.', {w: 230});
    bend(512, 226, -1, 7); g.say(on(s, 7), 512, 280, '**Valley fold:** it points down. We draw it dashed.', {w: 230});
    g.say(on(s, 11.4), 512, 372, 'But the same creases can fold in **many other ways**, too.', {w: 230, tone: 'gold'});
    g.say(on(s, 14.6), 196, 392, 'Which ways? And how far apart are they?', {w: 370, size: 20, tone: 'gold'});
  }],
  /* 3 */ [24, 'What folds flat', (g, s) => {
    const bad = s > 13.4, v = s < 9 ? LEGAL[Math.max(0, Math.floor((s - 3) / 1)) % 6] : bad ? {u: 1, l: 1, d: 1, r: -1} : LEGAL[2]; g.disc(150, 200, 112, '#f3f8f5', C.teal, 2); corner(g, 150, 200, 112, v, 7);
    g.say(on(s, .3), 320, 40, 'Look at one inner corner. Four creases meet there.', {w: 600, size: 20.5, tone: 'bare'});
    g.say(on(s, 2.6), 496, 96, 'To lie flat, **three** creases must go one way and **one** the other.', {w: 262, tone: 'green'});
    g.say(on(s, 7.4), 496, 178, 'Three of them crowd together on the left.', {w: 262, to: [112, 150], bend: 14});
    if (bad) { const p = on(s, 13.4); g.fade(p, () => g.cross(150, 338, 13)); g.say(p, 496, 274, 'Those three can’t all match. The paper would have to pass through itself.', {w: 262, tone: 'red'}); }
    LEGAL.forEach((q, i) => { const a = 18.4 + i * .45; g.fade(on(s, a), () => { const x = 300 + i * 58, y = 372; g.disc(x, y, 25, C.paper, C.teal, 1.6); corner(g, x, y, 24, q, 3.4); }); });
    g.say(on(s, 18.4), 152, 384, 'That leaves **six** good corners.', {w: 230, size: 18, tone: 'gold'});
  }],
  /* 4 */ [21, 'What folds flat', (g, s) => {
    const u = go(s, 5.6, 7.6), w = go(s, 9.4, 11.2), base = s < 9 ? CLASSIC : after(CLASSIC, [[1, 1]]); sheet(g, base, {...BIG, tile: s > 4.2 && s < 8.4 ? [1, 1, u] : s > 9 && s < 11.8 ? [1, 1, w] : null, can: s > 15.4});
    g.say(on(s, .3), 320, 40, 'Now change the fold with the smallest move there is.', {w: 600, size: 20.5, tone: 'bare'});
    g.say(on(s, 3), 512, 116, '**Flip a tile:** switch every crease round it, from mountain to valley and back.', {w: 234, tone: 'gold'}); g.say(on(s, 8.6), 512, 218, 'The same flip again undoes it.', {w: 234});
    g.say(on(s, 12), 512, 292, 'A flip counts only if every corner still lies flat.', {w: 234, tone: 'blue'});
    g.say(on(s, 15.6), 196, 392, 'In the classic Miura fold, **every** tile can flip.', {w: 360, tone: 'green'});
  }],
  /* 5 */ [23, 'The map of all folds', (g, s) => {
    const at = [[206, 104], [206, 372], [50, 238], [150, 238], [262, 238], [362, 238]], pic = (i, k, hot) => g.fade(k, () => { const [x, y] = at[i]; g.box(x - 44, y - 40, 88, 80, hot ? C.sand : C.paper, hot ? C.rust : C.line, 9, hot ? 3 : 1.8); sheet(g, SIX[i], {x: x - 36, y: y - 27, w: 31, t: 27, slant: 10, thick: 3}); });
    const walk = go(s, 13, 14.6) + go(s, 15.4, 17), stop = [2, 0, 3], hot = s > 12 ? stop[Math.round(walk)] : -1;
    [0, 1].forEach(a => span(4).forEach(q => { const b = q + 2, p = at[a], r = at[b], lit = s > 13 && a === 0 && (b === 2 || (b === 3 && s > 15.4)); g.grow([p, r], go(s, 4 + (a * 4 + q) * .3, 4.8 + (a * 4 + q) * .3), lit ? C.rust : C.line, lit ? 6 : 3); }));
    SIX.forEach((_, i) => pic(i, go(s, .8 + i * .4, 1.3 + i * .4), i === hot));
    g.say(on(s, .3), 320, 30, 'A sheet of 2 × 2 tiles has exactly six good folds. Here they all are.', {w: 610, size: 20, tone: 'bare'});
    g.say(on(s, 4), 526, 108, 'Join two folds when **one flip** turns one into the other.', {w: 210}); g.say(on(s, 7.6), 526, 206, 'This map is the **origami flip graph**.', {w: 210, tone: 'blue'});
    g.say(on(s, 12), 526, 300, 'The **distance** is the smallest number of flips. Here it is 2.', {w: 210, tone: 'gold'}); g.say(on(s, 18.4), 526, 390, 'No two folds here are further apart.', {w: 210, tone: 'green'});
  }],
  /* 6 */ [17, 'The map of all folds', (g, s) => {
    const B = {y: 118, w: 60, t: 56, slant: 16, thick: 4}; sheet(g, DOWN, {...B, x: 24, k: on(s, .6)}); g.fade(on(s, 1.6), () => sheet(g, UP, {...B, x: 412})); g.fade(on(s, 2.6), () => { g.arrow([238, 202], [398, 202], C.rust, 5); g.text(318, 172, '? flips', 27, C.brown); });
    g.say(on(s, .3), 320, 44, 'Bigger sheets have huge maps. How far apart can two folds be?', {w: 610, size: 20.5, tone: 'bare'});
    g.say(on(s, 5), 320, 324, '$\\operatorname{diam}\\mathrm{OFG}(M_{m,n})$', {size: 27, tone: 'green', w: 400});
    g.say(on(s, 5.8), 118, 384, '**diam**, the diameter: the longest distance on the map', {w: 220, size: 17, to: [214, 340], bend: -10}); g.say(on(s, 9), 330, 388, '**OFG**: the origami flip graph', {w: 170, size: 17, to: [322, 344]}); g.say(on(s, 11.8), 536, 384, '$M_{m,n}$: a sheet with $m$ rows of $n$ tiles', {w: 190, size: 17, to: [424, 342], bend: 10});
  }],
  /* 7 */ [25, 'Numbers on the tiles', (g, s) => {
    const o = sheet(g, MIXED, {...BIG, nums: 0}), order = [[0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [2, 0], [2, 1], [2, 2]]; order.forEach(([i, j], q) => g.fade(go(s, 5 + q * .7, 5.5 + q * .7), () => { const p = o.mid(i, j); g.disc(...p, 21, '#ffffffe8', C.line, 1.5); g.text(...p, MIXED[i][j], 26); }));
    years(g, on(s, .2), YEARS, 1);
    g.say(on(s, .3), 320, 40, 'In 2014 **Jessica Ginepro and Thomas Hull** matched folds with coloured grids.', {w: 610, size: 19.5, tone: 'bare'});
    g.say(on(s, 3.4), 512, 124, 'Numbers do the same job. Start anywhere, and step by 1 across each crease.', {w: 236, tone: 'gold'});
    g.say(on(s, 12), 512, 225, 'The crease says whether to go **up** or **down**.', {w: 236}); g.say(on(s, 15), 512, 310, 'For the slanted creases, up and down swap in every second row.', {w: 236, size: 17.5});
    g.say(on(s, 19), 196, 356, 'So a fold is a grid of numbers $h$ where touching tiles differ by exactly 1.', {w: 350, tone: 'green', size: 18});
  }],
  /* 8 */ [18, 'Numbers on the tiles', (g, s) => {
    const u = go(s, 9.4, 11.4), done = s > 12, h = done ? after(MIXED, [[1, 1]]) : MIXED, o = sheet(g, h, {...BIG, nums: 1, tile: s > 8.8 && !done ? [1, 1, u] : null, look: (i, j) => s > 3 && s < 8.8 ? (step(MIXED, i, j) < 0 ? C.sand : step(MIXED, i, j) > 0 ? C.sky : null) : null});
    g.halo(on(s, 9, 12.4), ...o.mid(1, 1), 22, s);
    g.say(on(s, .3), 320, 40, 'Now the flips are easy to see.', {w: 600, size: 21, tone: 'bare'});
    g.say(on(s, 2.8), 512, 106, '**Peak:** higher than every neighbour. It can flip down.', {w: 236, tone: 'gold'}); g.say(on(s, 5.6), 512, 200, '**Dip:** lower than every neighbour. It can flip up.', {w: 236, tone: 'blue'});
    g.say(on(s, 9), 512, 292, 'A flip changes one number by 2. This dip goes from $0$ to $2$.', {w: 236, tone: 'green'}); g.say(on(s, 13), 512, 380, 'All other tiles are stuck for now.', {w: 236});
  }],
  /* 9 */ [28, 'Numbers on the tiles', (g, s) => {
    const p = gaps(DOWN, UP).map(v => v + 2), K0 = s < 15.6 ? 0 : s < 18.6 ? 1 : 2, X = v => 84 + v * 66, H = {y: 84, w: 40, t: 38, slant: 11, thick: 2.4, nums: 1, size: 17};
    sheet(g, DOWN, {...H, x: 22}); sheet(g, UP, {...H, x: 238}); g.fade(on(s, .8), () => g.arrow([172, 141], [226, 141], C.rust, 4)); g.say(1, 82, 64, 'start $h$', {tone: 'bare', size: 17}); g.say(1, 304, 64, 'goal $h^\\prime$', {tone: 'bare', size: 17});
    g.say(on(s, .3), 320, 22, 'Distance becomes arithmetic. Compare two folds, tile by tile.', {w: 630, size: 19, tone: 'bare'});
    g.say(on(s, 3), 516, 92, '$\\displaystyle\\varphi=\\frac{h^\\prime-h}{2}$', {size: 21, tone: 'green', w: 220}); g.say(on(s, 4.4, 8.4), 516, 172, 'How many times must each tile go up?', {w: 236, size: 18});
    const used = {}; p.forEach((v, i) => { const l = used[v] = (used[v] ?? -1) + 1, k = go(s, 6.6 + i * .25, 7.4 + i * .25); g.fade(k, () => g.disc(X(v), 352 - l * 30, 13, v === K0 && s > 12 ? C.gold : C.mint, v === K0 && s > 12 ? C.brown : C.teal, 2.4)); });
    g.fade(on(s, 6.4), () => { g.line([[54, 370], [380, 370]], C.line, 3); span(5).forEach(v => g.text(X(v), 388, minus(v - 2), 18, C.soft)); });
    g.say(on(s, 8.8), 516, 196, 'One dot for each tile. Adding the same number to every tile changes nothing.', {w: 236, size: 17.5});
    if (s > 12) { const x = X(K0 < 1 ? 0 : K0 < 2 ? mix(0, 1, go(s, 15.6, 16.4)) : mix(1, 2, go(s, 18.6, 19.4))); g.line([[x, 246], [x, 396]], C.rust, 3, [6, 6]); g.text(x, 236, 'K', 19, C.brown); }
    [0, 1, 2].forEach(q => g.say(on(s, [12, 15.6, 18.6][q], [15.3, 18.3, undefined][q], .3), 516, 316, 'Bring all dots to $K=' + (q - 2) + '$:\n**' + cost(p, q) + ' steps**', {w: 236, tone: q === 2 ? 'gold' : ''}));
    g.say(on(s, 21.6), 320, 408, 'Gupta’s rule: $\\ \\operatorname{disp}(\\varphi)=\\min_K\\sum_v|\\varphi(v)-K|\\ $ is the distance.', {w: 610, tone: 'green', size: 18.5});
  }],
  /* 10 */ [22, 'The farthest folds', (g, s) => {
    const each = 1.45, from = 5, q = Math.max(0, Math.min(8, (s - from) / each)), i = Math.min(7, Math.floor(q)); sheet(g, after(DOWN, FAR.slice(0, q >= 8 ? 8 : i)), {...BIG, nums: 1, tile: s > from && q < 8 ? [...FAR[i], go(q - i, .1, .85)] : null});
    g.say(on(s, .3), 320, 40, 'Start with a slope, and turn it into the opposite slope.', {w: 600, size: 20.5, tone: 'bare'});
    g.say(on(s, 1.8), 512, 104, 'From $h=4-i-j$ to the pattern of $h^\\prime=i+j$.', {w: 236}); g.say(on(s, 2.8, 8), 512, 194, '$i$ is the row and $j$ the column, both counted from 0', {w: 236, tone: 'blue', size: 17.5});
    g.fade(on(s, from), () => { g.disc(512, 262, 40, C.sand, C.rust, 4); g.text(512, 262, Math.floor(q), 42, C.brown); }); g.say(on(s, from), 512, 324, 'flips so far', {tone: 'bare', size: 18});
    g.say(on(s, 17.4), 196, 392, 'Every crease has switched: **inside out in 8 flips**.', {w: 370, tone: 'green'}); g.say(on(s, 19), 512, 384, 'Can two folds be further apart than this?', {w: 236, tone: 'gold'});
  }],
  /* 11 */ [19, 'The farthest folds', (g, s) => {
    years(g, on(s, .2), YEARS, 3); const Z = 44; g.say(on(s, .3), 320, 40, 'In 2026 **Chakshu Gupta** named this distance $D(m,n)$ for every sheet.', {w: 610, size: 20, tone: 'bare'});
    RISK.forEach((r, i) => r.forEach((v, j) => g.fade(go(s, 1 + (i + j) * .3, 1.4 + (i + j) * .3), () => card(g, 80 + j * Z, 116 + i * Z, Z - 4, v, ...HUES[v === 2 ? 1 : 0], C.ink, 21))));
    g.say(on(s, 3), 402, 112, '$\\displaystyle D(m,n)=\\min_{K}\\sum_{i,j}|(i+j)-K|$', {w: 400, size: 21, tone: 'green'});
    g.say(on(s, 6), 402, 190, 'For $3\\times3$, take $K=2$: $\\ 2+1+1+0+0+0+1+1+2=8$', {w: 440, size: 18});
    g.say(on(s, 9.6), 170, 292, 'The two slopes really are this far apart. So the diameter is **at least** $D(m,n)$.', {w: 280}); g.say(on(s, 13.4), 476, 292, 'Gupta’s guess: nothing is further. The diameter is **exactly** $D(m,n)$.', {w: 280, tone: 'gold'});
  }],
  /* 12 */ [25, 'A rising flood', (g, s) => {
    const L = s < 6 ? -1 : Math.min(3, Math.floor((s - 6) / 2.6)), Z = 74, x = 40, y = 90; RISK.forEach((r, i) => r.forEach((v, j) => { const w = v <= L; card(g, x + (j + .5) * Z, y + (i + .5) * Z, Z - 5, v, w ? C.blue : C.paper, w ? '#254a7d' : C.line, w ? '#fff' : C.ink, 30); }));
    g.say(on(s, .3), 320, 40, 'To compare all possible $\\varphi$ at once, pour in water.', {w: 600, size: 20.5, tone: 'bare'});
    g.say(on(s, 2.4), 480, 104, 'Tiles with a number up to the water level $\\ell$ are under water. $c_\\ell$ counts them.', {w: 290, tone: 'blue'});
    DIAG.forEach((c, l) => { const k = on(s, 6 + l * 2.6), X = 360 + l * 72; g.fade(k, () => { g.box(X - 31, 186, 62, 104, l === L && s < 16.4 ? C.sand : C.paper, l === L && s < 16.4 ? C.rust : C.line, 9, 2); g.text(X, 206, 'level ' + l, 15, C.soft, 'center', 500); g.text(X, 236, c + ' wet', 18, C.blue); g.text(X, 268, Math.min(c, 9 - c), 24, C.brown); }); });
    g.say(on(s, 8), 480, 322, 'Below, in brown: wet or dry tiles, whichever is **fewer**.', {w: 300, size: 17.5});
    g.say(on(s, 16.8), 166, 376, '$1+3+3+1=8$ again!', {w: 280, size: 21, tone: 'gold'}); g.say(on(s, 19.6), 480, 390, '$\\displaystyle\\operatorname{disp}(\\varphi)=\\sum_\\ell\\min(c_\\ell,\\,N-c_\\ell)$', {w: 320, size: 19, tone: 'green'}); g.say(on(s, 21), 166, 414, '$N=mn$ is the number of tiles', {tone: 'bare', size: 16.5, w: 300});
  }],
  /* 13 */ [22, 'A rising flood', (g, s) => {
    [[STAIRS, 28], [BLOCK, 214]].forEach(([cells, x], q) => { const next = wet(cells, 5), a = q ? 9.4 : 6; pool(g, x, 92, 33, 5, (i, j) => { const e = cells.findIndex(c => c[0] === i && c[1] === j), f = next.findIndex(c => c[0] === i && c[1] === j); return e >= 0 ? [go(s, 1.4 + e * .2, 1.8 + e * .2), 0] : f >= 0 ? [go(s, a + f * .25, a + .4 + f * .25), 1] : null; }); g.say(on(s, a + 1.4), x + 82, 284, '$6\\to' + (6 + next.length) + '$ wet tiles', {tone: 'bare', size: 19}); });
    g.say(on(s, .3), 320, 40, 'The water can’t spread as it likes.', {w: 600, size: 21, tone: 'bare'});
    g.stack(s, [[2.8, 'Touching tiles differ by at most 1. So the next level must cover **every neighbour**.', {tone: 'blue'}], [8.6, 'Gupta showed: one corner is always enough.', {until: 12.2}], [12.8, 'The staircase spreads by 4. The block spreads by 5.'], [16, '$\\nu(s)$: the smallest number of wet tiles that can follow $s$ wet tiles', {tone: 'gold'}]], {x: 514, top: 66, w: 236, gap: 8});
    g.say(on(s, 18.6), 200, 366, '$c_{\\ell+1}\\ge\\nu(c_\\ell)$', {size: 26, tone: 'green', w: 300});
  }],
  /* 14 */ [21, 'A rising flood', (g, s) => {
    const row2 = (list, y, a, hue) => { g.line([[60, y], [560, y]], C.line, 3); span(10).forEach(v => { g.line([[60 + v * 55.5, y - 5], [60 + v * 55.5, y + 5]], C.line, 2.5); g.text(60 + v * 55.5, y + 20, v, 15, C.soft, 'center', 500); }); list.forEach((c, i) => { const k = go(s, a + i * .8, a + .5 + i * .8); g.fade(k, () => chip(g, 60 + c * 55.5, y, 15, Math.min(c, 9 - c), ...hue)); if (i) g.hop([60 + list[i - 1] * 55.5, y - 18], [60 + c * 55.5, y - 18], 11, go(s, a - .3 + i * .8, a + .4 + i * .8), hue[1], 2.6); }); };
    g.say(on(s, .3), 320, 34, 'So a flood is a chain of numbers $c_1<c_2<\\cdots$ between $0$ and $N$.', {w: 610, size: 20, tone: 'bare'});
    row2(DIAG, 112, 1.6, HUES[0]); g.say(on(s, 5), 320, 158, 'The diagonal flood scores $1+3+3+1=8$. The score of a step is in the circle.', {w: 580, size: 18, tone: 'bare'});
    row2(OTHER, 226, 7.6, HUES[1]); g.say(on(s, 10.6), 320, 272, 'This one starts better, with $2$ and $4$. But it ends at $2+4+1=7$.', {w: 580, size: 18, tone: 'bare'});
    g.say(on(s, 13.6), 320, 330, 'You can’t win by comparing step with step. The **whole** chain matters.', {w: 610, size: 18, tone: 'red'}); g.say(on(s, 16.6), 320, 390, 'Big sheets have far too many chains to try them all.', {w: 590, size: 19, tone: 'gold'});
  }],
  /* 15 */ [20, 'The question', (g, s) => {
    g.say(on(s, .3), 320, 40, 'Gupta’s **slowest-chain conjecture**, 2026', {tone: 'big', size: 23, w: 560});
    g.say(on(s, 1.6), 320, 104, 'If every step obeys $\\ c_{j+1}\\ge\\nu(c_j),\\ $ then', {w: 560, size: 20, tone: 'bare'}); g.say(on(s, 3.4), 320, 176, '$\\displaystyle\\sum_{j}\\min(c_j,\\,N-c_j)\\ \\le\\ D(m,n)$', {w: 460, size: 25, tone: 'green'});
    g.say(on(s, 6.4), 154, 278, 'In words: no flood scores more than the diagonal one.', {w: 250, tone: 'gold'}); g.say(on(s, 10), 484, 278, 'Gupta showed that this one line gives the diameter of **every** sheet.', {w: 270, tone: 'blue'});
    g.say(on(s, 14), 320, 372, 'For sheets with two rows, Thomas Hull and five co-authors found the answer $\\lceil n^2/2\\rceil$ in 2025.', {w: 520, size: 18.5});
  }],
  /* 16 */ [18, 'The question', (g, s) => {
    g.say(on(s, .2), 320, 36, 'The problem in one picture', {tone: 'big', size: 23, w: 500});
    [['1970', 'Miura’s fold packs a sheet flat'], ['2014', 'Folds become coloured grids, and then numbers'], ['2025', 'The longest distance is known for two rows'], ['2026', '**How far apart can two folds be, on any sheet?**']].forEach(([y, t], i) => { const a = 1 + i * 2.1, Y = 92 + i * 58, last = i === 3; g.fade(on(s, a), () => { g.box(50, Y - 20, 78, 40, last ? C.gold : C.mint, last ? C.brown : C.teal, 10, 2); g.text(89, Y, y, 20); if (i) g.arrow([89, Y - 38], [89, Y - 22], C.line, 3); }); g.say(on(s, a), 376, Y, t, {w: 470, size: 19.5, tone: last ? 'gold' : 'bare'}); });
    g.say(on(s, 11), 320, 356, 'Simon Watts answered it in a preprint in August 2026. **The next film shows how.**', {w: 500, size: 20, tone: 'green'});
  }]
]};
});
