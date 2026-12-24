films.add('opac-038', ({minus, sum, span, partitions, C, go, mix, centred, shape: shapeAt}) => {
// Murnaghan–Nakayama rule: slide one bead k places down and look at how many beads it passes.
function character(shape, mu) {
  if (!mu.length) return 1;
  const [k, ...rest] = mu, L = shape.length, beads = shape.map((v, i) => v + L - 1 - i);
  let total = 0;
  for (const x of beads) {
    if (x < k || beads.includes(x - k)) continue;
    const passed = beads.filter(y => y > x - k && y < x).length;
    const next = beads.map(y => y === x ? x - k : y).sort((a, b) => b - a).map((v, i) => v - (L - 1 - i)).filter(v => v);
    total += (passed % 2 ? -1 : 1) * character(next, rest);
  }
  return total;
}
// Every way to peel strips of the given lengths, one after another, off the edge of a shape. A strip runs along the edge
// from its lowest square to its highest, and each row after its first flips its sign.
function peels(shape, lengths) {
  if (!lengths.length) return [[]];
  const [k, ...rest] = lengths, L = shape.length, beads = shape.map((v, i) => v + L - 1 - i), all = [];
  for (const x of beads) if (x >= k && !beads.includes(x - k)) {
    const next = beads.map(y => y === x ? x - k : y).sort((a, b) => b - a).map((v, i) => v - (L - 1 - i));
    const cells = shape.flatMap((v, i) => span(v - next[i]).map(j => [i, next[i] + j])).sort((a, b) => a[1] - a[0] - b[1] + b[0]);
    const strip = {cells, sign: new Set(cells.map(c => c[0])).size % 2 ? 1 : -1};
    for (const way of peels(next.filter(v => v), rest)) all.push([strip, ...way]);
  }
  return all;
}
const signOf = way => way.reduce((v, s) => v * s.sign, 1);
// Share of the partitions of n with exactly j ones, for j = 0, 1, ..., top.
function onesShare(n, top) {
  const p = [1, ...Array(n).fill(0)];
  for (let k = 1; k <= n; k++) for (let i = k; i <= n; i++) p[i] += p[i - k];
  return span(top + 1).map(j => (p[n - j] - p[n - j - 1]) / p[n]);
}
const LIMIT = n => Math.round(16 / 25 * Math.sqrt(n)), THETA = 1 - Math.exp(-16 * Math.PI / (25 * Math.sqrt(6)));
const SEVEN = partitions(7), LISTS = [...SEVEN].reverse(), TABLE = SEVEN.map(s => LISTS.map(m => character(s, m))), MINUS = TABLE.map(r => r.filter(v => v < 0).length);
const ONES = onesShare(1000, 90), STOP = LIMIT(1000);
// The small example: the shape 2 + 1, and the three numbers in its row.
const SMALL = [2, 1], COLUMNS = [[1, 1, 1], [2, 1], [3]], ENTRY = COLUMNS.map(m => sum(peels(SMALL, m).map(signOf)));
const EXAMPLE = {shape: [4, 3], list: [3, 2, 2]}; EXAMPLE.ways = peels(EXAMPLE.shape, EXAMPLE.list).reverse();
const signed = v => (v < 0 ? '−' : '+') + Math.abs(v), tint = v => v < 0 ? [C.gold, C.brown] : v ? [C.mint, C.teal] : [C.paper, C.line];
// The row at the bottom. done: how many numbers are filled in. now: the column at work, from its progress k.
function smallRow(g, done, now = -1, k = 0) {
  g.line([[20, 268], [560, 268]], C.faint, 1.5); shapeAt(g, SMALL, 58, 304, 30);
  COLUMNS.forEach((m, i) => { const x = 215 + i * 122, known = i < done ? 1 : i === now ? k : 0, [fill, edge] = tint(ENTRY[i]);
    g.text(x + 45, 290, m.join(' + '), 19, i === now ? C.red : C.soft, 'center', i === now ? 700 : 500);
    g.box(x, 306, 90, 62, C.paper, i === now ? C.red : C.line, 7, i === now ? 2.5 : 1.4);
    if (known) g.fade(known, () => { g.box(x, 306, 90, 62, fill, edge, 7, 2); g.text(x + 45, 337, minus(ENTRY[i]), 32); }); else g.text(x + 45, 337, '?', 28, C.line);
  });
}
function strip(g, {cells, sign}, x, y, z, k, label) {
  const at = ([i, j]) => [x + (j + .5) * z, y + (i + .5) * z], [fill, edge] = sign < 0 ? [C.gold, C.brown] : [C.teal, '#fff'], far = (cells.length - 1) * k, whole = Math.floor(far);
  const line = cells.slice(0, whole + 1).map(at); if (whole < cells.length - 1) { const [a, b] = [at(cells[whole]), at(cells[whole + 1])]; line.push([mix(a[0], b[0], far - whole), mix(a[1], b[1], far - whole)]); }
  g.line(line, fill, z * .52); g.disc(...line[0], z * .26, fill); g.text(...line[0], label, z * .42, sign < 0 ? C.ink : '#fff', 'center', 700);
}
// A shape with its strips coming off in turn. k counts the strips taken so far.
function peeling(g, shape, way, x, y, z, k, label) {
  const gone = new Map(way.flatMap((s, q) => s.cells.map(c => [String(c), q])));
  shape.forEach((v, i) => { for (let j = 0; j < v; j++) { const off = go(k, gone.get(i + ',' + j) + .35, gone.get(i + ',' + j) + .8); g.box(x + j * z + .5, y + i * z + .5, z - 1, z - 1, C.paper, C.faint, 3); g.fade(1 - off, () => g.box(x + j * z + .5, y + i * z + .5, z - 1, z - 1, C.mint, C.teal, 3)); } });
  way.forEach((s, q) => { const on = go(k, q, q + .7); if (on > 0) strip(g, s, x, y, z, on, label(s, q)); });
}
// All 15 rows for 7 squares. rows: how many are shown. narrow: 0 with numbers, 1 as small squares that leave room for the bars.
function bigTable(g, rows, narrow, ring) {
  const w = mix(34, 20, narrow), left = mix(62, 84, narrow);
  TABLE.forEach((row, i) => g.fade(rows - i, () => { const y = 14 + i * 25, last = i === 14 && narrow > .5;
    centred(g, SEVEN[i], mix(30, 40, narrow), y + 10, 3.2, last ? C.gold : C.mint, last ? C.brown : C.teal);
    row.forEach((v, j) => { const [fill, edge] = tint(v); g.box(left + j * w, y, w - 2, 20, fill, v < 0 ? edge : C.line, 2, .8); g.fade(1 - 2 * narrow, () => g.text(left + j * w + w / 2 - 1, y + 10, minus(v), 16)); }); }));
  const i = SEVEN.findIndex(s => String(s) === String(EXAMPLE.shape)), j = LISTS.findIndex(s => String(s) === String(EXAMPLE.list));
  g.fade(ring, () => g.box(left + j * w - 3, 14 + i * 25 - 3, w + 4, 26, null, C.red, 4, 3));
}
function meter(g, y, share, marks) { g.box(20, y, 540, 22, C.paper, C.line, 4); if (share > 0) g.box(20, y, 540 * share, 22, C.gold, C.brown, 4); for (const [f, words, side] of marks) { g.line([[20 + 540 * f, y - 7], [20 + 540 * f, y + 32]], C.ink, 2.5); g.text(20 + 540 * f + (side === 'right' ? 4 : -4), y + 46, words, 19, C.soft, side, 500); } }
const TOWER = [[4, 250], [3, 200], [3, 155], [2, 112]];
return {name: 'The most minus signs', logic: {character, peels, signOf, SMALL, COLUMNS, ENTRY, EXAMPLE, TABLE, onesShare, LIMIT, THETA}, scenes: [
  [7.5, 'p', 'In the mathematics of shuffling, every shape made of squares has its own row of numbers. Here is how to work them out.', (g, s) => {
    g.fade(go(s, .1, .6), () => shapeAt(g, SMALL, 225, 60, 64)); g.fade(go(s, 1.2, 1.7), () => smallRow(g, 0));
  }],
  [10.5, 'p', 'Column 1 + 1 + 1: peel off one square at a time, so that a proper shape is always left. There are 2 ways, so the number is 2.', (g, s) => {
    const ways = peels(SMALL, COLUMNS[0]);
    ways.forEach((way, i) => g.fade(go(s, .3 + i * 3.4, .8 + i * 3.4), () => { const x = 96 + i * 254; g.text(x + 67, 36, i ? 'second way' : 'first way', 20, C.soft); peeling(g, SMALL, way, x, 60, 67, (s - 1 - i * 3.4) / .9, (_, q) => q + 1); g.fade(go(s, 3.8 + i * 3.4, 4.2 + i * 3.4), () => g.text(x + 67, 226, '+1', 30, C.deep, 'center', 700)); }));
    smallRow(g, 0, 0, go(s, 8, 8.5));
  }],
  [9.5, 'p', 'Column 2 + 1: first peel a strip of 2. Both tries leave a square out of place. There are no ways, so the number is 0.', (g, s) => {
    [[[0, 0], [0, 1]], [[0, 0], [1, 0]]].forEach((off, i) => g.fade(go(s, .3 + i * 3, .8 + i * 3), () => {
      const x = 96 + i * 254, k = go(s, 1.4 + i * 3, 2.4 + i * 3), dx = i ? -38 * k : 0, dy = i ? 0 : -38 * k, z = 67;
      for (const [a, b] of [[0, 0], [0, 1], [1, 0]]) { const out = off.some(c => c[0] === a && c[1] === b); g.fade(out ? 1 - .4 * k : 1, () => g.box(x + b * z + 1 + (out ? dx : 0), 60 + a * z + 1 + (out ? dy : 0), z - 2, z - 2, out ? C.sand : C.mint, out ? C.rust : C.teal, 4)); }
      g.fade(go(s, 2.5 + i * 3, 2.9 + i * 3), () => { const [a, b] = i ? [0, 1] : [1, 0], u = x + (b + .5) * z, v = 60 + (a + .5) * z; g.line([[u - 15, v - 15], [u + 15, v + 15]], C.red, 6); g.line([[u + 15, v - 15], [u - 15, v + 15]], C.red, 6); g.text(x + 67, 226, i ? 'gap on its left' : 'gap above it', 20, C.red); });
    }));
    smallRow(g, 1, 1, go(s, 7, 7.5));
  }],
  [9, 'p', 'Column 3: one strip of 3 takes the whole shape. It covers 2 rows, and that flips its sign. The number is −1.', (g, s) => {
    const [way] = peels(SMALL, COLUMNS[2]); peeling(g, SMALL, way, 150, 60, 67, (s - .8) / 2, () => '');
    [0, 1].forEach(i => g.fade(go(s, 2.9 + i * .8, 3.2 + i * .8), () => { g.line([[306, 93 + i * 67], [336, 93 + i * 67]], C.brown, 2.5); g.text(346, 93 + i * 67, i ? 'row 2 flips it: −1' : 'row 1 starts at +1', 21, i ? C.brown : C.deep, 'left'); }));
    smallRow(g, 2, 2, go(s, 6, 6.5));
  }],
  [8, 'p', 'Each extra row flips the sign again. In a longer way, multiply the signs of its strips. Then add up all the ways.', (g, s) => {
    [[[0, 0], [0, 1], [0, 2]], [[1, 0], [0, 0], [0, 1]], [[2, 0], [1, 0], [0, 0]]].forEach((cells, i) => { const one = {cells, sign: i % 2 ? -1 : 1}, z = 48, x = [40, 262, 462][i], w = [144, 96, 48][i];
      g.fade(go(s, .3 + i * 1.3, .7 + i * 1.3), () => { cells.forEach(([a, b]) => g.box(x + b * z + .5, 80 + a * z + .5, z - 1, z - 1, C.paper, C.line, 3)); strip(g, one, x, 80, z, go(s, .5 + i * 1.3, 1.4 + i * 1.3), ''); g.text(x + w / 2, 262, i ? i + 1 + ' rows' : '1 row', 21, C.soft); g.text(x + w / 2, 306, signed(one.sign), 40, i % 2 ? C.brown : C.deep, 'center', 700); }); });
  }],
  [11.5, 'p', 'Try 7 squares in rows of 4 and 3, with column 3 + 2 + 2. There are 3 ways, and they add up to −1.', (g, s) => {
    const {shape, list, ways} = EXAMPLE, z = 42; g.text(290, 30, 'strips of ' + list[0] + ', then ' + list[1] + ', then ' + list[2], 21, C.soft);
    ways.forEach((way, i) => { const x = 8 + i * 198, from = .4 + i * 2.7, total = signOf(way); g.fade(go(s, from, from + .4), () => { peeling(g, shape, way, x, 60, z, (s - from - .4) / .65, v => v.sign < 0 ? '−' : '+'); g.fade(go(s, from + 2.3, from + 2.6), () => { g.text(x + 84, 178, way.map(v => v.sign < 0 ? '(−1)' : '(+1)').join(' × '), 18, C.soft, 'center', 500); g.text(x + 84, 218, signed(total), 34, total < 0 ? C.brown : C.deep, 'center', 700); }); }); });
    const total = sum(ways.map(signOf)); g.fade(go(s, 8.7, 9.2), () => { g.text(268, 318, ways.map((v, i) => { const n = signOf(v); return i ? (n < 0 ? '− ' : '+ ') + 1 : minus(n); }).join(' ') + '  =', 34, C.ink, 'right'); g.box(290, 286, 90, 62, ...tint(total), 7, 2); g.text(335, 317, minus(total), 34); });
  }],
  [8, 'p', 'The same rule fills the whole table for 7 squares: 15 shapes, each with 15 numbers. The outlined −1 is the one you just saw.', (g, s) => bigTable(g, go(s, 0, 2.6) * 15, 0, go(s, 4, 4.6))],
  [8, 'p', 'Gold marks the minus signs. No row has more of them than the single column.', (g, s) => {
    bigTable(g, 15, go(s, .3, 1.5), 1 - go(s, 0, .3));
    TABLE.forEach((row, i) => { const y = 14 + i * 25, best = MINUS[i] === 7, w = go(s, 2.6 + i * .08, 3.2 + i * .08);
      g.fade(w, () => { g.box(400, y + 2, MINUS[i] * 17 * w, 16, best ? C.gold : C.faint, best ? C.brown : C.line, 2, 1); g.text(400 + MINUS[i] * 17 * w + 14, y + 10, MINUS[i], 17, best ? C.ink : C.soft, 'center', best ? 700 : 500); });
      if (i === 14) g.fade(go(s, 4.6, 5), () => g.box(80, y - 3, 308, 26, null, C.red, 4, 3)); });
  }],
  [7.5, 'p', 'Peeling the single column gives only +1 and −1, and never more than half are −1. With a huge number of squares, can any row beat it?', (g, s) => {
    span(9).forEach(i => g.box(268, 20 + i * 24, 23, 23, C.gold, C.brown, 3)); g.text(279, 250, '⋮', 30, C.brown);
    meter(g, 300, .5 * go(s, .3, 1.8), [[.5, 'half', 'center']]);
    g.fade(go(s, 3.4, 3.9), () => g.text(425, 150, '?', 90, C.rust));
  }],
  [7, 's', 'Simon Watts chose long, low shapes: blocks of equal rows, with one extra square underneath.', (g, s) => {
    let y = 40, r = 0;
    TOWER.forEach(([rows, w], b) => { for (let i = 0; i < rows; i++, r++) { const k = go(s, .3 + r * .22, .8 + r * .22), z = 12; g.fade(k, () => { for (let x = 0; x < w * 1.9 * k; x += z) g.box(40 + x, y, z - 1, 17, b % 2 ? C.mint : C.gold, b % 2 ? C.teal : C.brown, 2, .9); }); y += 19; } y += 9; });
    g.fade(go(s, 3.4, 3.8), () => g.box(40, y, 11, 17, C.deep, C.deep, 2));
    g.fade(go(s, 4.2, 4.7), () => g.text(290, 372, 'block after block, for ever larger shapes', 20, C.soft, 'center', 500));
  }],
  [9.5, 's', 'Each column is one list of strips. If the list has only a few 1s, the number is almost always negative.', (g, s) => {
    const X = j => 34 + j * 5.8, grow = go(s, .2, 1.8), line = STOP * go(s, 3.2, 6.6), top = Math.max(...ONES);
    ONES.forEach((v, j) => { const h = 210 * v / top * grow, on = j && s > 3.2 && j <= line; g.box(X(j), 250 - h, 4.8, h, j ? on ? C.gold : C.mint : C.faint, j ? on ? C.brown : C.teal : C.line, 0, .8); });
    g.line([[30, 251], [562, 251]], C.line, 2);
    for (const j of [0, 20, 40, 60, 80]) g.text(X(j) + 3, 268, j, 17, C.soft, 'center', 500);
    g.text(562, 292, 'how many 1s in the list, for 1,000 squares', 18, C.soft, 'right', 500);
    if (s > 3.2) { const x = X(Math.floor(line) + 1); g.line([[x, 30], [x, 250]], C.red, 3); g.fade(go(s, 6.6, 7), () => g.text(x + 10, 44, 'the limit', 20, C.red, 'left')); }
    const share = s > 3.2 ? sum(ONES.slice(1, Math.floor(line) + 1)) : 0; meter(g, 326, share, [[.5, 'half', 'center']]);
    if (s > 6.8) g.text(32 + 540 * share, 337, (100 * share).toFixed(1) + '%', 18, C.ink, 'left');
  }],
  [6.5, 's', 'As the shapes grow, the share of minus signs climbs towards 55.99%. So yes, the single column is beaten.', (g, s) => {
    const v = THETA * go(s, .3, 3);
    g.text(290, 130, (Math.floor(v * 1e4) / 100).toFixed(2) + '%', 84, v > .5 ? C.brown : C.ink, 'center', 700);
    g.text(290, 200, 'of the numbers in the row are negative', 21, C.soft, 'center', 500);
    meter(g, 280, v, [[.5, 'single column', 'right'], [THETA, 'Watts’s rows', 'left']]);
  }]
]};
});
