films.short('ss-04', ({span, mod, C, go, mix, unsolved}) => {
  // Where the hats lie: the best packings known for sheets of side 4, 6 and 8, from simons-six/experiments/hats.json.
  const PACK = {"4": [38, 45, 57, 75, 28, 63, 69, 34, 120, 129, 0], "6": [129, 99, 130, 350, 14, 64, 140, 169, 334, 33, 59, 191, 225, 391, 34, 80, 113, 121, 204, 90, 182, 408, 42, 325, 0], "8": [92, 235, 357, 30, 85, 155, 234, 307, 365, 13, 31, 78, 90, 177, 251, 302, 314, 343, 373, 659, 745, 12, 60, 97, 103, 143, 18, 112, 246, 326, 267, 360, 637, 711, 68, 160, 17, 55, 330, 382, 664, 127, 265, 130, 272, 513, 192]};
  const SIDES = [4, 8, 12, 20, 32, 52], KNOWN = [[4, 11, 8], [6, 25, 16], [8, 47, 8], [12, 106, 16]], corner = [[4, -2], [4, 2], [0, 4], [-4, 2], [-4, -2], [0, -4]], HAT = [[0, 0, 0], [0, 0, 1], [0, 0, 4], [0, 0, 5], [1, -1, 1], [1, -1, 2], [1, 0, 3], [1, 0, 4]];
  const HUES = ['#2f7f73', '#9fd3c3', '#f0c27a', '#5b7fa8', '#a3c3da', '#dba07e', '#bfbbd8'];
  // A kite is one sixth of the hexagon at (i, j). Units: 1/8 of a hexagon across and 1/(4√3) down.
  const kite = ([i, j, k]) => { const p = [8 * i + 4 * j, 6 * j], c = d => corner[mod(k + d, 6)].map((v, l) => p[l] + v), q = c(0), half = d => c(d).map((v, l) => (v + q[l]) / 2); return [p, half(-1), q, half(1)]; };
  const outline = parts => { const m = new Map(); for (const v of parts) v.forEach((p, i) => { const q = v[(i + 1) % 4], key = [String(p), String(q)].sort().join('|'); m.has(key) ? m.delete(key) : m.set(key, [p, q]); }); return [...m.values()]; };
  const made = {};
  function sheet(n) {
    if (made[n]) return made[n];
    const wrap = ([i, j, k]) => [mod(i, n), mod(j, n), k], used = new Set(), owner = new Map();
    const hats = PACK[n].map((id, t) => { const w = Math.floor(id / n / n), a = Math.floor(id / n) % n, b = id % n; const cells = HAT.map(([x, y, k]) => { if (w >= 6) { y = -x - y; k = mod(-k, 6); } for (let r = 0; r < w % 6; r++) { const u = -y; y += x; x = u; k = mod(k + 1, 6); } return [x + a, y + b, k]; }); return {cells: cells.map(wrap), whole: cells}; });
    hats.forEach((h, t) => { const near = new Set(); h.cells.forEach(([i, j, k]) => { [[i, j, mod(k + 1, 6)], [i, j, mod(k - 1, 6)]].forEach(q => near.add(owner.get(String(wrap(q))))); }); h.cells.forEach(([i, j]) => { for (const [x, y] of [[1, 0], [0, 1], [-1, 1], [-1, 0], [0, -1], [1, -1]]) for (let k = 0; k < 6; k++) near.add(owner.get(String(wrap([i + x, j + y, k])))); });
      let c = t % 4; for (let q = 0; q < 7 && near.has(c); q++) c = (c + 1) % 7; h.hue = HUES[c]; h.cells.forEach(x => { used.add(String(x)); owner.set(String(x), c); }); h.parts = h.cells.map(kite); h.edge = outline(h.parts); h.free = h.whole.map(kite); h.freeEdge = outline(h.free); });
    const empty = []; for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) for (let k = 0; k < 6; k++) if (!used.has(String([i, j, k]))) empty.push(kite([i, j, k]));
    const all = span(n * n).map(q => [Math.floor(q / n), q % n]).flatMap(([i, j]) => span(6).map(k => kite([i, j, k])));
    return made[n] = {hats, empty, all, edge: outline(all), covered: used.size};
  }
  // (cx, cy): the middle of the sheet. z: the width of one hexagon.
  const paint = (g, z, ox, oy) => { const P = ([x, y]) => [ox + x * z / 8, oy - y * z / (4 * Math.sqrt(3))], c = g.c; return {
    fill(parts, hue) { c.beginPath(); for (const v of parts) v.forEach((p, i) => { const q = P(p); i ? c.lineTo(q[0], q[1]) : c.moveTo(q[0], q[1]); }); c.fillStyle = c.strokeStyle = hue; c.lineWidth = .8; c.fill(); c.stroke(); },
    draw(lines, hue, w) { c.beginPath(); for (const [a, b] of lines) { const p = P(a), q = P(b); c.moveTo(p[0], p[1]); c.lineTo(q[0], q[1]); } c.strokeStyle = hue; c.lineWidth = w; c.lineCap = 'round'; c.stroke(); },
    dot([a, , b], r) { const p = P([(a[0] + b[0]) / 2, (a[1] + b[1]) / 2]); g.disc(p[0], p[1], r, C.red); }
  }; };
  function board(g, n, count, {z = 350 / n, cx = 290, cy = 178, gaps = 0} = {}) {
    const b = sheet(n), p = paint(g, z, cx - z * .75 * (n - 1), cy + z * Math.sqrt(3) * (n - 1) / 4);
    p.fill(b.all, '#eef2ee'); b.hats.slice(0, count).forEach(h => { p.fill(h.parts, h.hue); p.draw(h.edge, C.ink, 1.3); }); p.draw(b.edge, C.line, 2);
    if (gaps > 0) g.fade(gaps, () => { p.fill(b.empty, C.blush); b.empty.forEach(v => p.dot(v, Math.max(3, z / 13))); });
  }
  const NUM = Object.fromEntries([4, 6, 8].map(n => [n, [sheet(n).hats.length, sheet(n).covered, sheet(n).empty.length]]));
  return {name: 'Periodic patterns of hats', facts: {pack: PACK, num: NUM, known: KNOWN, sides: SIDES}, scenes: [
    [8, 'p', ['The hat: eight kites. It covers the plane without gaps.'], (g, s) => { const p = paint(g, 128, 240, 220), H = HAT.map(kite); H.forEach((v, i) => g.fade(go(s, .3 + i * .45, .7 + i * .45), () => { p.fill([v], i % 2 ? '#9fd3c3' : C.mint); p.draw(outline([v]), C.teal, 2); })); g.fade(go(s, 4.4, 5), () => p.draw(outline(H), C.ink, 6)); }],
    [8.5, 'p', ['But never periodically. So a repeated patch has gaps.'], (g, s) => { const n = 4, z = 46, b = sheet(n), c = g.c; c.save(); c.beginPath(); c.rect(20, 14, 540, 372); c.clip(); for (let a = -3; a <= 3; a++) for (let q = -3; q <= 3; q++) { const u = n * z * (a + q / 2) + 250, v = 230 - n * z * q * Math.sqrt(3) / 2; if (u < -330 || u > 640 || v < -200 || v > 620) continue; g.fade(go(s, .2 + (Math.abs(a) + Math.abs(q)) * .5, .8 + (Math.abs(a) + Math.abs(q)) * .5), () => { const p = paint(g, z, u, v); b.hats.forEach(h => { p.fill(h.parts, h.hue); p.draw(h.edge, C.ink, 1.1); }); p.fill(b.empty, C.blush); if (s > 4) b.empty.forEach(k => p.dot(k, 3.4)); }); } c.restore(); }],
    [9.5, 'p', ['A patch of side $4$: $11$ hats, and $8$ kites stay empty.'], (g, s) => { const k = Math.min(11, Math.floor(1 + (s - .4) / .55)); board(g, 4, Math.max(0, k), {gaps: go(s, 6.8, 7.4), cy: 172}); g.text(290, 372, k < 11 ? k + ' hats' : '11 hats, 8 empty kites', 25, k < 11 ? C.deep : C.red); }],
    [9.5, 'p', ['Side $8$: four times the area, but again only $8$ empty kites'], (g, s) => { const k = Math.min(47, Math.floor(1 + (s - .3) / .13)); board(g, 8, Math.max(0, k), {gaps: go(s, 7, 7.6), cy: 172}); g.text(290, 372, k < 47 ? k + ' hats' : '47 hats, 8 empty kites', 25, k < 47 ? C.deep : C.red); }],
    [9.5, 'p', ['Sides $4,8,12,20,32,52,\\dots$: each is the sum of the last two.', [4, 'The conjecture: one fixed number of gaps is enough for all.', 'gold']], (g, s) => { const w = v => v * 2.55; let x = 24; SIDES.forEach((v, i) => { const X = x; x += w(v) * 1.24 + 9; g.fade(go(s, .3 + i * .9, .8 + i * .9), () => { const h = w(v) * .87, k = w(v) * .24, y = 250; g.area([[X, y], [X + w(v), y], [X + w(v) + k, y - h], [X + k, y - h]], C.mint, C.teal, 2.5); g.text(X + w(v) / 2, y + 26, v, 22, C.deep); span(3).forEach(q => g.disc(X + (w(v) + k) * [.35, .62, .72][q], y - h * [.35, .7, .28][q], 2.6, C.red)); }); }); g.fade(go(s, 6.2, 6.8), () => g.text(290, 340, 'the same number of gaps for all?', 25, C.brown)); }],
    [8.5, 'k', ['$0$ is impossible. For even sides: a multiple of $8$'], (g, s) => { [0, 8, 16, 24].forEach((v, i) => g.fade(go(s, .3 + i * 1.1, .8 + i * 1.1), () => { const x = 95 + i * 130; g.box(x - 46, 110, 92, 92, v ? C.mint : C.blush, v ? C.teal : C.red, 12, 3); g.text(x, 156, v, 42, v ? C.ink : C.red, 'center', 700); if (v) g.tick(x, 236, 13, C.deep, 5); else g.cross(x, 236, 13, C.red, 5); })); g.text(290, 310, 'numbers of empty kites, for even sides', 22, C.soft); }],
    [9.5, 'o', ['For side $12$ it is $8$ or $16$. Nobody knows which.', [4.5, 'Left to do: this one, and a proof for all these sides', 'gold']], (g, s) => { KNOWN.forEach(([n, , e], i) => g.fade(go(s, .4 + i * 1.3, 1 + i * 1.3), () => { const x = 95 + i * 130, h = e * 13, open = n === 12; g.box(x - 34, 310 - h, 68, h, open ? C.sand : e > 8 ? C.gold : C.mint, open ? C.rust : e > 8 ? C.brown : C.teal, 5, 3); g.text(x, 292 - h, open ? '8 or 16' : e, 26); g.text(x, 338, 'side ' + n, 22, C.soft); })); g.line([[40, 311], [540, 311]], C.line, 3); g.text(290, 376, 'fewest empty kites', 20, C.soft, 'center', 500); }]
  ]};
});
