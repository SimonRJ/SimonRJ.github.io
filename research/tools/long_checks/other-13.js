// Other-13: sunflowers. The families, the words, the rubber band prices of the drawing and the pairings, worked out again.
module.exports = ({film, ok, J, S, sum}) => {
const span = n => Array.from({length: n}, (_, i) => i), P = film('other-13-problem'), T = film('other-13-solution'), near = (a, b, e = 1e-9) => ok.ok(Math.abs(a - b) <= e * Math.max(1, Math.abs(b)), a + ' ' + b), fact = n => n ? n * fact(n - 1) : 1;
// a sunflower: an element in two of the sets is in all of them
const flower = F => { const n = {}; F.flat().forEach(v => { n[v] = (n[v] || 0) + 1; }); return Object.values(n).every(c => c === 1 || c === F.length); }, three = F => span(F.length).flatMap(a => span(a).flatMap(b => span(b).map(c => [F[a], F[b], F[c]])));
ok.ok(flower(J(P.FLOWER))); ok.ok(flower(J(P.APART))); ok.ok(!flower(J(P.BROKEN))); ok.ok(P.sunflower(J(P.FLOWER)) && P.sunflower(J(P.APART)) && !P.sunflower(J(P.BROKEN)));
/* pairs: 6 is the most, on any number of points (degree at most 2 and no three lines apart), checked on 4 to 7 points */
const six = J(P.SIX); ok.equal(new Set(six.map(S)).size, 6); ok.ok(three(six).every(f => !flower(f))); let top = 0; const grow = (F, rest) => { top = Math.max(top, F.length); rest.forEach((e, i) => { if (F.length + rest.length - i <= top) return; if (three([...F, e]).some(flower)) return; grow([...F, e], rest.slice(i + 1)); }); }; for (const n of [4, 5, 6, 7]) grow([], span(n).flatMap(a => span(a).map(b => [b, a]))); ok.equal(top, 6);
/* triples: two copies of ten */
const ten = J(P.TEN); ok.equal(new Set(ten.map(S)).size, 10); ok.ok(ten.every(a => a.length === 3 && ten.every(b => a.some(v => b.includes(v))))); const twenty = [...ten, ...ten.map(a => a.map(v => v + 6))]; ok.ok(three(twenty).every(f => !flower(f)));
/* the 1960 limit, the boxes and the two kinds of growth */
span(8).forEach(k => { ok.equal(P.limit(k), fact(k) * 2 ** k); ok.equal(P.limit(k, 5), fact(k) * 4 ** k); }); const D = J(P.GREEDY), hit = J(P.HIT); ok.deepEqual([...D[0], ...D[1]].sort(), hit); ok.ok(!D[0].some(v => D[1].includes(v))); ok.ok(D.every(a => a.some(v => hit.includes(v)))); ok.ok(!D.some((a, i) => i > 1 && [D[0], D[1]].every(b => !a.some(v => b.includes(v)))));
const boxes = J(P.BLOCKS).map(b => b.map((v, j) => 2 * j + v)); ok.equal(new Set(boxes.map(S)).size, 8); ok.ok(three(boxes).every(f => !flower(f))); const c = P.cross(10); ok.ok(fact(c) * 2 ** c > 10 ** c && fact(c - 1) * 2 ** (c - 1) <= 10 ** (c - 1)); for (let k = c; k < 60; k++) ok.ok(2 * k > 10); ok.deepEqual(J(P.pace).map(([k, a, b]) => [a === 2 * k, Math.round(b)]), [[true, 3], [true, 7], [true, 10], [true, 20]]);
/* colours and words */
let rain = 0; for (let i = 0; i < 27; i++) if (new Set([i % 3, Math.floor(i / 3) % 3, Math.floor(i / 9)]).size === 3) rain++; ok.equal(T.RAINBOW, rain); ok.equal(rain, 6); for (let k = 1; k < 100; k++) ok.ok(sum(span(k).map(i => Math.log((i + 1) / k))) > -k);
const sets = J(T.SETS); ok.ok(flower(sets.slice(0, 3))); ok.ok(!flower([sets[0], sets[1], sets[3]])); ok.ok(new Set(sets.map(s => S([...s].sort()))).size === 4);
// words: tags (column, letter) make sets, and good columns mean sunflower
for (let q = 0; q < 3000; q++) { const w = span(3 + q % 2).map((_, i) => span(3).map(j => (Math.imul(q + 7 * i + 31 * j + 1, 2654435761) >>> 9) % 3)); if (new Set(w.map(S)).size < w.length) continue; ok.equal(T.good(w), flower(w.map(r => r.map((v, j) => j + ':' + v)))); }
const W = J(T.WORDS), left = J(T.TRIPLES).filter((t, i) => { const a = t.map(k => W[k]), keep = [0, 1].every(j => { const n = new Set(a.map(w => w[j])).size; return n !== 2; }); ok.equal(J(T.LEFT)[i], keep); return keep; }); ok.equal(J(T.TRIPLES).length, 64); ok.deepEqual(left, [[0, 0, 0], [1, 1, 1], [2, 2, 2], [3, 3, 3]]);
/* rubber bands: half the way around = the average width, added up over all directions */
const band = pts => { const n = 20000; let t = 0; for (let i = 0; i < n; i++) { const a = Math.PI * (i + .5) / n, v = pts.map(([x, y]) => x * Math.cos(a) + y * Math.sin(a)); t += Math.max(...v) - Math.min(...v); } return t * Math.PI / n / 2; };
for (const Q of [[[0, 0]], [[0, 0], [0, 1]], [[0, 0], [3, 0], [0, 4]], [[0, 0], [1, 0], [1, 1], [0, 1], [.4, .3]]]) near(T.band(Q), band(Q), 1e-6); near(T.band([[0, 0], [3, 0], [0, 4]]), 6);
for (let r = 3; r < 12; r++) { const d = T.place(r), A = J(d.A), B = J(d.B), Z = J(d.Z), all = [...A, ...B, ...Z], b = q => T.band(q), full = b(all); near(b(A), 1); near(b(B), 1); near(full, 2 + d.eta); ok.ok(full - b(A) - b(B) > 0); ok.equal(Z.length, r - 2); near(d.eta, d.t * d.t / 4);
  Z.forEach((z, i) => { near(b([...A.slice(i + 2, i + 3), B[i + 2], z]), 1 + d.eta); ok.ok(b([...A, z]) + b(B) > full); ok.ok(b([...B, z]) + b(A) > full); for (let j = 0; j < i; j++) { const y = Z[j], p = [z, y], q = [A[i + 2], A[j + 2]]; ok.ok(b(p) + b(q) - b([...p, ...q]) >= d.t - 1e-12); } }); }
const V = T.place(5, .13, .16); ok.ok(T.band([...J(V.A), ...J(V.B)]) > 2);
/* pairings of the 8 names */
for (let x = 0; x < 8; x++) for (let y = 0; y < 8; y++) if (x !== y) { const h = J(T.hits(x, y)); ok.equal(h.length, 1); } for (let p = 1; p < 8; p++) { const seen = new Set(); span(8).forEach(x => { const y = span(8).find(v => J(T.hits(x, v)).includes(p)); ok.ok(y !== x && J(T.hits(y, x)).includes(p)); seen.add(y); }); ok.equal(seen.size, 8); }
near(sum(span(200).map(i => 190 * .66 ** i)), 190 / .34, 1e-6);
};
