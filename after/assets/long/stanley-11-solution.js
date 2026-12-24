longFilms.add('stanley-11-solution', K => {
const {span, sum, C, go, mix, on, card, chip, years, HUES, minus} = K;
/* ---- Lam's rule: diagrams, placements, the table and its odd rows ---- */
const W = s => [...s].map(Number), diagram = w => w.flatMap((a, i) => w.map((b, j) => i < j && a > b ? [i + 1, j + 1] : 0).filter(x => x));
const places = (u, v, w) => { const B = [...diagram(W(u)).map(b => [0, ...b]), ...diagram(W(v)).map(b => [1, ...b])], D = diagram(W(w)), out = []; if (B.length !== D.length) return []; const rec = (i, to) => { if (i === B.length) return void out.push(to); D.forEach((p, j) => { if (!to.includes(j) && p[0] <= B[i][1] && p[1] >= B[i][2]) rec(i + 1, [...to, j]); }); }; rec(0, []);
  return out.map(to => { const name = k => { const m = {}; B.forEach((b, i) => (m[b[0] + '' + b[k]] ??= []).push(D[to[i]][k - 1])); return Object.keys(m).sort().map(x => m[x].sort().join('')).join(' | '); }; return {to, row: name(1), col: name(2)}; }); };
const table = (u, v, w) => { const P = places(u, v, w), R = [...new Set(P.map(p => p.row))].sort(), Q = [...new Set(P.map(p => p.col))].sort(); return {rows: R, cols: Q, M: R.map(r => Q.map(c => P.filter(p => p.row === r && p.col === c).length))}; };
// A row is odd if some choice of columns has an odd sum here and even sums in all rows above. All choices are tried.
const pick = (M, i) => span(2 ** M[0].length).map(m => span(M[0].length).filter(c => m >> c & 1)).find(cs => M.every((r, k) => k > i || sum(cs.map(c => r[c])) % 2 === (k === i ? 1 : 0))), oddRows = M => span(M.length).filter(i => pick(M, i));
const A = table('132', '132', '231'), B = table('1324', '1324', '1423'), G = table('135246', '135246', '246135'), ODD = oddRows(G.M), PICKS = ODD.map(i => pick(G.M, i)), ALLPLACES = sum(G.M.flat());
/* ---- the squares of Spink and Tewari for 1423, 1423 and 2143 ---- */
const WAYS = [[0, 2, 2, 4], [1, 1, -2, 4], [2, 0, 2, 4]], SQUARES = sum(WAYS.map(([, , d, q]) => d * d / q)), FRONT = [4, 12];
const crooked = S => { const has = (a, b) => S.includes(a + '' + b); let t = 0; span(4).forEach(i => span(4).forEach(j => span(4).forEach(k => { if (i < j && j < k) { const l = has(i + 1, k + 1), a = has(i + 1, j + 1), b = has(j + 1, k + 1); if ((l && !a && !b) || (!l && a && b)) t++; } }))); return t; };
const YEARS = ['1963', '1982', '1999', '2026'];
// The triangular board above the diagonal; [row, column] to a point.
const board = (g, x, y, z, n, k = 1) => g.fade(k, () => { span(n - 1).forEach(i => span(n).forEach(j => { if (j > i) g.box(x + (j - 1) * z + 1, y + i * z + 1, z - 2, z - 2, C.paper, C.line, 4, 1.6); })); span(n - 1).forEach(i => { g.text(x - 14, y + (i + .5) * z, i + 1, 17, C.soft); g.text(x + (i + .5) * z, y - 13, i + 2, 17, C.soft); }); });
const cell = (x, y, z) => ([i, j]) => [x + (j - 1.5) * z, y + (i - .5) * z];
const grid = (g, T, x, y, z, {k = 1, row = () => null, col = () => 0, odd = 0} = {}) => g.fade(k, () => T.M.forEach((r, i) => r.forEach((v, j) => { const hot = row(i) || (col(j) ? [C.sky, C.blue] : [C.paper, C.line]); g.box(x + j * z, y + i * z, z - 3, z - 3, odd && v % 2 ? C.gold : hot[0], odd && v % 2 ? C.brown : hot[1], 5, 2); g.text(x + (j + .5) * z - 1.5, y + (i + .5) * z - 1.5, v, z * .5); })));
return {name: 'Multiplying shuffles: two answers', poster: 128, logic: {diagram, W, A, B, G, ODD, PICKS, ALLPLACES, WAYS, SQUARES, FRONT, crooked, table, oddRows}, scenes: [
  /* 1 */ [19, 'Two answers', (g, s) => {
    years(g, on(s, .2), YEARS, 3); g.say(on(s, .3), 320, 44, 'In December 2026 two answers appeared on arXiv, only days apart.', {w: 600, size: 19.5, tone: 'bare'});
    g.say(on(s, 2.4), 170, 140, '**Thomas Lam**: fill a table and count its odd rows.', {w: 270, tone: 'gold', size: 19.5}); g.say(on(s, 6), 470, 140, '**Hunter Spink** and **Vasu Tewari**: add up squares.', {w: 280, tone: 'blue', size: 19.5});
    g.say(on(s, 9.6), 320, 232, '$\\mathfrak S_u\\,\\mathfrak S_v=\\sum_w c^{\\,w}_{uv}\\,\\mathfrak S_w$', {w: 420, size: 22}); g.say(on(s, 12.4), 320, 316, 'Both give the numbers $c^{\\,w}_{uv}$, and both show that they are never negative. Both are **preprints**, not refereed yet.', {w: 600, size: 18.5, tone: 'green'});
  }],
  /* 2 */ [22, 'Lam: moving boxes', (g, s) => {
    const x = 74, y = 116, z = 56, c = cell(x, y, z); board(g, x, y, z, 4, on(s, 1)); diagram(W('1423')).forEach((b, i) => g.fade(on(s, 7 + i * 1.4), () => card(g, ...c(b), 48, '', ...HUES[1])));
    [...'1423'].forEach((d, i) => g.fade(on(s, 2.4), () => chip(g, 66 + i * 60, 336, 22, d, ...HUES[i === 1 || (s > 7 && i > 1) ? 1 : 0]))); g.say(on(s, 2.4), 156, 388, 'the shuffle $w=1423$', {tone: 'bare', size: 18, w: 280});
    g.say(on(s, .3), 320, 32, 'Lam first draws every shuffle as boxes.', {tone: 'bare', size: 21, w: 600});
    g.say(on(s, 2.4), 472, 100, 'Rows and columns stand for **places** in the shuffle.', {w: 296}); g.say(on(s, 6), 472, 180, 'Draw a box if a bigger number stands before a smaller one.', {w: 296, tone: 'gold'}); g.say(on(s, 10.4), 472, 270, 'The 4 at place 2 is before the 2 and the 3. So: boxes at $(2,3)$ and $(2,4)$.', {w: 296, tone: 'blue'});
    g.say(on(s, 16), 472, 360, 'All the boxes of $w$ together are called $D(w)$.', {w: 296, tone: 'green'});
  }],
  /* 3 */ [24, 'Lam: moving boxes', (g, s) => {
    const z = 50, q = s > 15 ? 1 : 0, a = q ? go(s, 15.6, 17) : go(s, 8, 9.6), U = cell(56, 108, z), V = cell(56, 262, z), D = cell(256, 182, z), to = q ? [[2, 3], [1, 3]] : [[1, 3], [2, 3]];
    board(g, 56, 108, z, 3, on(s, 1)); board(g, 56, 262, z, 3, on(s, 1.6)); board(g, 256, 182, z, 3, on(s, 3)); g.fade(on(s, 3), () => diagram(W('231')).forEach(b => { const p = D(b); g.box(p[0] - 23, p[1] - 23, 46, 46, null, C.rust, 5, 3.4); }));
    g.fade(on(s, 1), () => { g.text(180, 130, 'u', 21, C.brown); g.text(180, 284, 'v', 21, C.blue); }); g.fade(on(s, 3), () => g.text(306, 306, 'w', 21, C.rust));
    [[U, 1], [V, 2]].forEach(([c, h], i) => g.fade(on(s, 1 + i * .6), () => { const p = c([2, 3]), t = D(to[i]); card(g, mix(p[0], t[0], a), mix(p[1], t[1], a), 40, '', ...HUES[h]); }));
    g.say(on(s, .3), 320, 32, 'Example: $u=132$ and $v=132$, one box each. Take $w=231$.', {tone: 'bare', size: 19.5, w: 626});
    g.say(on(s, 4), 498, 96, 'Move the boxes onto the places of $D(w)$.', {w: 252}); g.say(on(s, 7.4), 498, 176, 'A box may only go **up** or **to the right**, or stay.', {w: 252, tone: 'gold'}); g.say(on(s, 11), 498, 250, 'This is a **placement**.', {w: 252, tone: 'blue'}); g.say(on(s, 16), 498, 326, 'There is a second one. The two boxes change places.', {w: 252, tone: 'green'});
  }],
  /* 4 */ [27, 'Lam: moving boxes', (g, s) => {
    g.say(on(s, .3), 320, 32, 'Now give every placement two names.', {tone: 'bare', size: 21, w: 600});
    [0, 1].forEach(q => { const x = 52 + q * 158, y = 100, z = 44, c = cell(x, y, z); board(g, x, y, z, 3, on(s, 1 + q * .5)); g.fade(on(s, 1.2 + q * .5), () => { card(g, ...c(q ? [2, 3] : [1, 3]), 36, 'u', ...HUES[1], C.ink, 18); card(g, ...c(q ? [1, 3] : [2, 3]), 36, 'v', ...HUES[2], C.ink, 18); }); g.fade(on(s, 3 + q), () => { g.text(x + 40, 218, 'rows ' + A.rows[q].replace(' | ', ', '), 18, C.brown); }); g.fade(on(s, 6.4), () => g.text(x + 40, 244, 'columns 3, 3', 18, C.blue)); });
    g.say(on(s, 2.6), 490, 96, 'The row name: the new rows, first for $u$, then for $v$.', {w: 280, tone: 'gold'}); g.say(on(s, 6.4), 490, 170, 'The column name works the same way.', {w: 280, tone: 'blue'});
    g.say(on(s, 10), 490, 253, 'Make a table: one line for each row name, one column for each column name.', {w: 280, size: 18}); g.fade(on(s, 11.4), () => { grid(g, A, 200, 282, 46, {row: i => s > 17 && i === 0 ? HUES[1] : null}); g.text(186, 304, '1, 2', 18, C.brown, 'right'); g.text(186, 350, '2, 1', 18, C.brown, 'right'); g.text(222, 392, '3, 3', 18, C.blue); });
    g.say(on(s, 15), 452, 334, 'The first row is **odd**. The second one brings nothing new.', {w: 330, tone: 'green'}); g.say(on(s, 20), 452, 398, 'One odd row: $c^{\\,w}_{uv}=1$. Correct!', {w: 330, tone: 'gold', size: 19});
  }],
  /* 5 */ [22, 'Lam: odd rows', (g, s) => {
    g.say(on(s, .3), 320, 32, 'What does “odd row” mean exactly? Take a bigger example.', {tone: 'bare', size: 20, w: 620});
    g.say(on(s, 1.4), 488, 84, '$u=v=135246$, $\\ w=246135$', {w: 300, tone: 'gold'}); g.say(on(s, 4), 488, 158, '3 boxes and 3 boxes move onto 6 places. That gives ' + ALLPLACES + ' placements.', {w: 300}); grid(g, G, 40, 82, 46, {k: on(s, 6)});
    g.say(on(s, 6), 488, 248, 'Sorted into the table by their names. The rows are in dictionary order.', {w: 300, tone: 'blue'}); g.say(on(s, 12), 488, 340, 'Now only one thing matters: is a number even or odd?', {w: 300, tone: 'green'}); if (s > 14) grid(g, G, 40, 82, 46, {k: on(s, 14), odd: 1}); g.say(on(s, 14), 178, 388, 'gold: odd numbers', {tone: 'bare', size: 18, w: 300});
  }],
  /* 6 */ [28, 'Lam: odd rows', (g, s) => {
    const q = s > 16 ? 1 : 0, i = ODD[q], cs = PICKS[q]; g.say(on(s, .3), 320, 32, 'When does a row bring something new?', {tone: 'bare', size: 21, w: 600});
    grid(g, G, 40, 82, 46, {col: j => s > 6 && cs.includes(j), row: r => (r === ODD[0] && s > 11) || (r === ODD[1] && s > 21) ? HUES[1] : null}); if (s > 6) G.M.forEach((r, k) => { if (k <= i) { const v = sum(cs.map(c => r[c])); g.fade(on(s, (q ? 16.6 : 7) + k * .6), () => { g.text(334, 82 + (k + .5) * 46, '= ' + v, 20, v % 2 ? C.brown : C.soft, 'left'); }); } });
    g.say(on(s, 2), 512, 108, 'Choose some columns and add along each row.', {w: 236, tone: 'blue'}); g.say(on(s, 6.4), 512, 214, 'A row is **odd** if its sum can be odd while **all sums above it are even**.', {w: 236, tone: 'gold'});
    g.say(on(s, 11), 512, 316, 'Row 1 is odd: nothing is above it.', {w: 236}); g.say(on(s, 21), 512, 392, 'Row 3 is odd too. No others!', {w: 236, tone: 'green'}); g.say(on(s, 23.6), 178, 392, '2 odd rows, so $c^{\\,w}_{uv}=\\mathbf 2$.', {w: 270, size: 19.5, tone: 'green'});
  }],
  /* 7 */ [22, 'Why Lam’s rule works', (g, s) => {
    const z = 50, c = cell(60, 124, z); g.say(on(s, .3), 320, 32, 'Why should this be right? Each shuffle gets a **space**.', {tone: 'bare', size: 20.5, w: 600}); board(g, 60, 124, z, 3, on(s, 1)); const up = s > 5 ? .5 - .5 * Math.cos((s - 5) * 1.3) : 0; g.fade(on(s, 1.4), () => card(g, c([2, 3])[0], mix(c([2, 3])[1], c([1, 3])[1], up), 42, '', ...HUES[1]));
    g.fade(on(s, 6), () => { g.text(178, c([1, 3])[1], 'x₁', 23, C.brown); }); g.fade(on(s, 5), () => g.text(178, c([2, 3])[1], 'x₂', 23, C.brown)); g.say(on(s, 1.6), 112, 266, '$D(132)$', {tone: 'bare', size: 19});
    g.say(on(s, 2), 440, 98, 'Push the boxes of $w$ upwards in all ways, and mix the results. That space is called $R_w$.', {w: 340}); g.say(on(s, 8), 440, 194, 'A box in row 1 counts as $x_1$, in row 2 as $x_2$. Add up: $\\ x_1+x_2=\\mathfrak S_{132}$.', {w: 340, tone: 'gold'});
    g.say(on(s, 14), 320, 346, 'This always works. Witold **Kraśkiewicz** and Piotr **Pragacz** had proved it before. So multiplying polynomials means putting two spaces together.', {w: 610, size: 18.5, tone: 'green'});
  }],
  /* 8 */ [24, 'Why Lam’s rule works', (g, s) => {
    g.say(on(s, .3), 320, 32, 'How many copies of $R_w$ hide inside $R_u$ and $R_v$ together?', {tone: 'bare', size: 20, w: 620});
    g.fade(on(s, 1), () => { g.box(40, 84, 240, 170, C.paper, C.teal, 12, 3); g.text(160, 104, 'u and v together', 17, C.soft); }); [[70, 126, 3], [70, 180, 2], [170, 126, 2], [170, 180, 3]].forEach(([x, y, h], i) => g.fade(on(s, 1.6 + i * .3), () => { g.box(x, y, 82, 44, ...HUES[i === 0 || i === 3 ? 1 : h], 8, 2.4); g.text(x + 41, y + 22, i === 0 || i === 3 ? 'w' : 't', 20); }));
    g.say(on(s, 2), 464, 98, 'Lam sends out **tests**: they move boxes to the right and look for $D(w)$.', {w: 310, tone: 'blue'}); g.say(on(s, 8), 464, 200, 'The number of tests that are really different is the number of odd rows.', {w: 310, tone: 'gold'});
    g.say(on(s, 13), 320, 296, '**Never too many:** each new test needs its own copy of $R_w$.', {w: 590, size: 19}); g.say(on(s, 17), 320, 370, '**Never too few:** he starts with easy big spaces, where all is known, and takes them apart piece by piece.', {w: 600, size: 18.5, tone: 'green'});
  }],
  /* 9 */ [22, 'Spink and Tewari: squares', (g, s) => {
    g.say(on(s, .3), 320, 34, 'The second answer looks completely different.', {tone: 'bare', size: 21, w: 600});
    [-3, -2, -1, 0, 1, 2, 3].forEach((v, i) => g.fade(on(s, 1 + i * .3), () => { const x = 74 + i * 82, z = Math.abs(v) * 15; g.box(x - z / 2, 164 - z, z, z, C.sky, C.blue, 3, 2.4); g.text(x, 184, minus(v), 18, v < 0 ? C.red : C.ink); g.text(x, 208, v * v, 19, C.blue); })); g.say(on(s, 4), 320, 256, 'A square is never negative, whatever number you start with.', {w: 580, size: 19.5, tone: 'blue'});
    g.say(on(s, 8.4), 320, 318, '$c=\\text{(a positive fraction)}\\times\\left(q_1d_1^2+q_2d_2^2+\\cdots\\right)$', {w: 600, size: 20.5, tone: 'gold'}); g.say(on(s, 13), 320, 388, 'All weights $q$ are positive. So the whole sum can’t be negative.', {w: 600, size: 19, tone: 'green'});
  }],
  /* 10 */ [25, 'Spink and Tewari: squares', (g, s) => {
    const row = (y, P, k, note) => g.fade(k, () => { P.forEach((t, i) => t && (g.box(60 + i * 62, y - 21, 52, 42, ...(t[0] === '1' ? HUES[1] : HUES[0]), 8, 2.6), g.text(86 + i * 62, y, t, 20))); if (note) g.text(66 + P.length * 62, y, note, 18, C.soft, 'left'); });
    g.say(on(s, .3), 320, 32, 'It starts with pairs of places, like Lam’s boxes.', {tone: 'bare', size: 21, w: 600}); row(96, ['23', '24'], on(s, 1.4)); g.say(on(s, 1.4), 486, 96, 'the pairs of $1423$', {w: 260});
    g.fade(on(s, 5), () => { g.arrow([116, 122], [90, 162], C.rust, 4); g.arrow([124, 122], [236, 162], C.rust, 4); }); row(188, ['13', '24', '', '23', '14'], on(s, 5.6)); g.say(on(s, 5), 502, 172, 'A move: in **one** pair, change 2 into 1. Do it in all ways.', {w: 236, tone: 'gold'});
    g.fade(on(s, 10), () => { g.arrow([90, 214], [112, 254], C.rust, 4); g.arrow([236, 214], [130, 254], C.rust, 4); }); row(280, ['13', '14'], on(s, 10.6), 'twice!'); g.say(on(s, 10), 502, 272, 'Move again. Both ways lead to the same pairs, so it counts 2.', {w: 236, tone: 'blue'});
    g.say(on(s, 16), 320, 372, 'A chain of such moves is a **route**. Swapping two pairs changes the sign, so the counts can be negative.', {w: 600, size: 18.5, tone: 'green'});
  }],
  /* 11 */ [28, 'Spink and Tewari: squares', (g, s) => {
    g.say(on(s, .3), 320, 32, 'Example: $u=v=1423$, and a third shuffle $2143$ with pairs $12,34$.', {tone: 'bare', size: 18.5, w: 626}); g.say(on(s, 2.4), 320, 82, 'Together, all six pairs $12,13,14,23,24,34$ must appear once.', {w: 600, size: 18.5, tone: 'gold'});
    const head = ['moves for u', 'moves for v', 'd', 'weight q', 'q × d²'], X = [80, 206, 306, 416, 540]; g.fade(on(s, 6), () => head.forEach((t, i) => g.text(X[i], 134, t, 18, C.soft))); WAYS.forEach(([a, b, d, q], i) => { const y = 172 + i * 44; [['none', 'one', 'two'][a], ['none', 'one', 'two'][b], minus(d), '1/' + q, d * d / q].forEach((t, j) => g.fade(on(s, 7 + i * 1.6 + j * .3), () => { if (j > 1) g.box(X[j] - 30, y - 18, 60, 36, ...HUES[j === 4 ? 1 : d < 0 && j === 2 ? 4 : 0], 7, 2.2); g.text(X[j], y, t, 20, d < 0 && j === 2 ? C.red : C.ink); })); });
    g.say(on(s, 14), 320, 320, 'Add up: $1+1+1=3$. The fraction in front is $\\frac{4}{12}=\\frac13$.', {w: 580, size: 19.5, tone: 'blue'}); g.say(on(s, 19), 320, 384, '$c=\\frac13\\cdot3=1$. The minus in $-2$ disappeared when it was squared!', {w: 600, size: 19.5, tone: 'green'});
  }],
  /* 12 */ [22, 'Spink and Tewari: squares', (g, s) => {
    const tri = (x, on1, t, k) => g.fade(k, () => { const P = [[x, 158], [x + 60, 96], [x + 120, 158]]; [[0, 1], [1, 2], [0, 2]].forEach(([a, b], i) => g.line([P[a], P[b]], on1[i] ? C.rust : C.faint, on1[i] ? 7 : 3, on1[i] ? undefined : [6, 7])); P.forEach((p, i) => chip(g, ...p, 15, 'ijk'[i], ...HUES[0])); g.text(x + 60, 194, t, 18, C.soft); });
    g.say(on(s, .3), 320, 32, 'And the weights $q$? They come from crooked triangles.', {tone: 'bare', size: 20.5, w: 600}); tri(70, [0, 0, 1], 'crooked', on(s, 1.4)); tri(260, [1, 1, 0], 'crooked', on(s, 2.4)); tri(450, [1, 1, 1], 'fine', on(s, 3.4));
    g.say(on(s, 4), 320, 242, 'Crooked: the long pair without the two short ones, or the two short ones without the long one.', {w: 600, size: 18.5, tone: 'gold'}); g.say(on(s, 10), 320, 314, 'After every move, count the crooked triangles. Multiply these counts and put 1 over the result: that is $q$.', {w: 600, size: 18.5, tone: 'blue'});
    g.say(on(s, 16), 320, 390, 'They prove that after a move there is always at least one. So $q>0$.', {w: 620, size: 18.5, tone: 'green'});
  }],
  /* 13 */ [18, 'Spink and Tewari: squares', (g, s) => {
    years(g, on(s, .2), YEARS, 0); g.say(on(s, .3), 320, 48, 'The key was more than sixty years old.', {w: 580, size: 21, tone: 'bare'});
    g.say(on(s, 2), 320, 122, 'In 1963 **Bertram Kostant** found the best formula for each shape in this geometry, the “harmonic” one.', {w: 580, size: 19.5, tone: 'gold'}); g.say(on(s, 7.6), 320, 216, 'It looks full of minus signs. Spink and Tewari saw that it is a sum of squares in disguise.', {w: 580, size: 19.5, tone: 'blue'}); g.say(on(s, 12.4), 320, 304, 'Squares times squares are squares again. That’s how the formula survives multiplying.', {w: 580, size: 19, tone: 'green'});
  }],
  /* 14 */ [23, 'What is sure, what is open', (g, s) => {
    g.say(on(s, .2), 320, 32, 'Where it stands', {tone: 'big', size: 23, w: 500});
    g.fade(on(s, 1), () => g.text(56, 92, '!', 34, C.rust)); g.say(on(s, 1), 346, 92, 'Both papers are preprints from December 2026. As far as we know, **no referee has checked them yet**. Both say that AI tools helped the authors.', {w: 520, tone: 'gold', size: 18});
    g.fade(on(s, 8), () => g.tick(56, 184, 13)); g.say(on(s, 8), 346, 184, 'This library tried Lam’s rule on 396 products and the squares on 340. All came out right. That is a test, not a proof.', {w: 520, tone: 'green', size: 18});
    g.fade(on(s, 14), () => g.text(56, 276, '?', 34, C.rust)); g.say(on(s, 14), 346, 276, 'Is there a list where you can check each member quickly, all by itself? Igor Pak thinks there isn’t. That is open.', {w: 520, tone: 'gold', size: 18}); g.say(on(s, 19), 320, 374, 'Odd rows and squares: two ways to never go below 0.', {w: 580, size: 20, tone: 'blue'});
  }]
]};
});
