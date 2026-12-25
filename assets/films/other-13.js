films.add('other-13', ({mod, span, C, go, mix}) => {
const oldLimit = k => { let v = 1; for (let i = 1; i <= k; i++) v *= 2 * i; return v; }; // k! times 2 to the power k
const COLOURING = ['012', '110', '020', '221', '102', '001', '211', '202', '121'].map(s => [...s].map(Number));
const PETALS = [['2', '3'], ['4', '5'], ['6', '7']], HUES = [C.rust, C.blue, C.plum];
function mark(g, x, y, r, c) { if (c === 0) g.disc(x, y, r, HUES[0]); else if (c === 1) g.box(x - r * .88, y - r * .88, r * 1.76, r * 1.76, HUES[1], null, 1); else g.area([[x, y - r * 1.15], [x + r * 1.1, y + r * .8], [x - r * 1.1, y + r * .8]], HUES[2]); }
const curve = (g, k, wide = 4) => { const n = 9, pts = []; for (let i = 0; i <= n * k + 1e-9; i += .25) { const a = Math.floor(i), f = i - a, L = q => Math.log2(oldLimit(q)); pts.push([60 + i * 52, 350 - 9.5 * mix(L(a), L(Math.min(n, a + 1)), f)]); } if (pts.length > 1) g.line(pts, C.red, wide); };
const steady = (g, k, dash) => g.line([[60, 350], [60 + 468 * k, 350 - 9.5 * 14.4 * k]], C.deep, 5, dash);
const axes = g => { g.line([[60, 20], [60, 350], [548, 350]], C.line, 2.5); g.text(548, 374, 'size of each set', 19, C.soft, 'right', 500); g.text(70, 28, 'how many sets (each step up doubles)', 19, C.soft, 'left', 500); };
return {name: 'Sets without a sunflower', logic: {oldLimit, COLOURING}, scenes: [
  [7, 'p', 'Three sets make a sunflower when every pair shares exactly the same things. Here each pair shares only the 1.', (g, s) => {
    const cx = 190, cy = 205; PETALS.forEach((q, k) => { const a = -Math.PI / 2 + k * 2 * Math.PI / 3, b = go(s, .8 + k * .7, 1.6 + k * .7), c = g.c;
      if (b > 0) { c.save(); c.translate(cx, cy); c.rotate(a); c.beginPath(); c.ellipse(82 * b, 0, 92 * b, 56 * b, 0, 0, 7); c.fillStyle = 'rgba(234,180,95,.42)'; c.fill(); c.strokeStyle = C.brown; c.lineWidth = 2.5; c.stroke(); c.restore(); }
      g.fade(go(s, 1.3 + k * .7, 1.7 + k * .7), () => { q.forEach((v, i) => { const d = a + (i ? .24 : -.24); g.text(cx + 122 * Math.cos(d), cy + 122 * Math.sin(d), v, 28); }); g.text(480, 120 + k * 60, '{ 1, ' + q.join(', ') + ' }', 28, C.ink); }); });
    g.disc(cx, cy, 30, C.brown); g.text(cx, cy, '1', 30, '#fff');
  }],
  [7.5, 'p', 'How many sets can avoid one? In 1960 Paul Erdős and Richard Rado found a limit, but it grows faster and faster as the sets get bigger.', (g, s) => {
    span(5).forEach(i => { const k = i + 1, on = go(s, .4 + i * .8, 1.1 + i * .8), full = oldLimit(k), h = Math.min(310, full * .36) * on, x = 48 + i * 102; g.box(x, 350 - h, 74, h, full * .36 > 310 ? C.red : C.gold, full * .36 > 310 ? C.red : C.brown, 3);
      g.fade(on, () => { g.text(x + 37, full * .36 > 310 ? 62 : 350 - h - 18, oldLimit(k).toLocaleString('en-AU'), 23, full * .36 > 310 ? '#fff' : C.ink); if (full * .36 > 310) g.area([[x + 37, 12], [x + 54, 34], [x + 20, 34]], C.red); }); g.text(x + 37, 372, k, 21, C.soft); });
    g.line([[40, 351], [545, 351]], C.line, 2.5); g.text(40, 26, 'limit for sets of 1, 2, 3, 4 and 5 things', 20, C.soft, 'left', 500);
  }],
  [5.5, 'p', 'They asked if a steady limit is enough: multiply by the same number each time the sets get one bigger.', (g, s) => {
    axes(g); curve(g, go(s, .2, 1.8)); g.fade(go(s, 1.6, 2), () => g.text(420, 105, '1960 limit', 21, C.red, 'right'));
    const k = go(s, 2.2, 3.4); if (k > 0) steady(g, k, [10, 12]); g.fade(go(s, 3.4, 3.9), () => g.text(470, 278, 'steady limit?', 21, C.deep));
  }],
  [8.5, 's', 'OpenAI’s 2026 proof says yes. Colour things at random and keep the sets with one of each colour. For sets of 3, some colouring keeps at least 2 in 9.', (g, s) => {
    const done = s > 2.6; COLOURING.forEach((c, k) => { const x = 106 + k % 3 * 184, y = 74 + Math.floor(k / 3) * 126, keep = new Set(c).size === 3, k2 = go(s, 3.2, 4);
      g.fade(keep ? 1 : 1 - .78 * k2, () => { g.box(x - 78, y - 46, 156, 92, keep && k2 > 0 ? C.sand : C.paper, keep && k2 > 0 ? C.brown : C.line, 12, keep ? 1.6 + 2 * k2 : 1.6);
        c.forEach((v, i) => { const X = x + (i - 1) * 48; if (s < .7) g.disc(X, y, 14, C.faint); else mark(g, X, y, 15, done ? v : mod(v + i + k + Math.floor(s * 6), 3)); }); }); });
  }],
  [9, 's', 'Next, line up each set by colour, like a word. In a sunflower, every column is all the same or all different. Two the same spoils it.', (g, s) => {
    const second = s > 5, rows = second ? ['ADG', 'AEH', 'AEI'] : ['ADG', 'AEH', 'AFI'], tell = second ? go(s, 6, 6.5) : go(s, 1.8, 2.3) * (1 - go(s, 4.6, 5));
    for (let j = 0; j < 3; j++) { const x = 170 + j * 120, kinds = new Set(rows.map(r => r[j])).size, bad = kinds === 2; mark(g, x, 34, 14, j);
      g.fade(tell, () => g.box(x - 46, 62, 92, 246, bad ? '#fde8dc' : C.mint, bad ? C.red : C.teal, 12, 3));
      rows.forEach((r, i) => g.fade(go(s, .3 + .3 * i, .7 + .3 * i), () => g.text(x, 105 + i * 80, r[j], 48, second && i === 2 && j === 1 ? C.red : C.ink, 'center', 700)));
      g.fade(tell, () => g.text(x, 330, bad ? 'two the same' : kinds === 1 ? 'all the same' : 'all different', 17, bad ? C.red : C.teal)); }
    g.fade(tell, () => g.text(290, 372, second ? 'No sunflower' : 'A sunflower', 26, second ? C.red : C.deep));
  }],
  [8, 's', 'Then new algebra limits the words with no sunflower, however long the alphabet is. So a steady limit works, for every size of set.', (g, s) => {
    axes(g); curve(g, 1); g.text(420, 105, '1960 limit', 21, C.red, 'right');
    const k = go(s, .8, 3.2); if (k > 0) steady(g, k); g.fade(go(s, 3.2, 3.7), () => g.text(470, 278, 'steady limit ✓', 21, C.deep));
    g.fade(go(s, 4.4, 5), () => g.text(330, 330, 'the steady line is not to scale', 17, C.soft, 'center', 500));
  }]
]};
});
