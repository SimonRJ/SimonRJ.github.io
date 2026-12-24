// Other-17: Ramsey numbers. Colourings are turned into neighbour masks; cliques are counted by cutting masks, not by listing groups.
module.exports = ({film, ok, J, S, sum}) => {
const span = n => Array.from({length: n}, (_, i) => i), P = film('other-17-problem'), same = (a, b) => ok.deepEqual(J(a), J(b)), C = (n, k) => { let r = 1n; for (let i = 1n; i <= BigInt(k); i++) r = r * (BigInt(n) - i + 1n) / i; return Number(r); };
const masks = (n, col, v) => span(n).map(a => span(n).reduce((m, b) => a !== b && col(Math.min(a, b), Math.max(a, b)) === v ? m | 1n << BigInt(b) : m, 0n)), bits = m => { let c = 0; while (m) { m &= m - 1n; c++; } return c; };
const count = (n, k, col) => { let t = 0; [0, 1].forEach(v => { const M = masks(n, col, v), up = span(n).map(a => ((1n << BigInt(n)) - 1n) ^ ((1n << BigInt(a + 1)) - 1n)); const run = (m, left) => { if (left === 1) return bits(m); let c = 0; for (let a = 0; a < n; a++) if (m >> BigInt(a) & 1n) c += run(m & M[a] & up[a], left - 1); return c; }; t += run((1n << BigInt(n)) - 1n, k); }); return t; };
/* the three round colourings escape */
ok.equal(count(5, 3, P.five), 0); ok.equal(count(17, 4, P.seventeen), 0); ok.equal(count(41, 5, P.many), 0);
same(P.RING17, [...new Set(span(16).map(i => (i + 1) ** 2 % 17).map(r => Math.min(r, 17 - r)))].sort((a, b) => a - b)); [[5, P.RING5], [17, P.RING17], [41, P.RING41]].forEach(([n, L]) => ok.ok(J(L).every(d => d > 0 && d <= n >> 1)));
ok.ok(count(17, 3, P.seventeen) > 0); ok.equal(P.seventeen(0, 3), 0); ok.equal(P.seventeen(0, 16), 1);
/* six points: all 2^15 colourings hold a triangle; five points: some don't */
const tri = n => { const id = {}; let k = 0; span(n).forEach(a => span(n).forEach(b => { if (a < b) id[a * 9 + b] = k++; })); const T = []; span(n).forEach(a => span(n).forEach(b => span(n).forEach(c => { if (a < b && b < c) T.push(1 << id[a * 9 + b] | 1 << id[b * 9 + c] | 1 << id[a * 9 + c]); }))); let free = 0; for (let m = 0; m < 1 << k; m++) if (T.every(t => (m & t) && (m & t) !== t)) free++; return free; }; ok.equal(tri(6), 0); ok.ok(tri(5) > 0);
same(P.RAYS, [1, 0, 1, 0, 1]); same(P.REDS, span(5).filter(i => P.RAYS[i])); span(32).forEach(m => { const r = bits(BigInt(m)); ok.ok(Math.max(r, 5 - r) >= 3); });
/* the party: 1, 2 and 3 are the only three friends */
{ const F = new Set(J(P.GUESTS).map(e => e.join())), T = []; span(6).forEach(a => span(6).forEach(b => span(6).forEach(c => { if (a < b && b < c && F.has(a + ',' + b) && F.has(b + ',' + c) && F.has(a + ',' + c)) T.push([a, b, c]); }))); same(T, [[0, 1, 2]]); }
/* sizes */
same(P.LINES, [2, 3, 4, 5].map(n => C(n, 2))); ok.equal(C(17, 4), 2380); ok.equal(C(5, 3), 10); ok.equal(C(41, 2), 820); ok.equal(C(43, 2), 903); ok.equal(P.LINES43, 903); ok.equal(P.WAYS.length, 272); ok.equal(BigInt(P.WAYS), 1n << 903n);
/* Pascal bounds */
J(P.BOUND).forEach((r, i) => r.forEach((v, j) => ok.equal(v, C(i + j + 2, i + 1)))); [[1, 1, 6], [2, 2, 20], [3, 3, 70]].forEach(([i, j, v]) => ok.equal(P.BOUND[i][j], v)); for (let n = 2; n < 40; n++) ok.ok(C(2 * n - 2, n - 1) < 4 ** n);
/* 50 points: 49 lines force 25 of one colour, and 24 + 24 would be only 48 */
ok.equal(P.EASY, 2 * P.SMALL); ok.equal(Math.ceil((P.EASY - 1) / 2), P.SMALL);
/* coins */
ok.equal(P.GROUPS, C(11, 5)); ok.equal(P.GROUPS, 462); ok.equal(P.ODDS, 512); ok.ok(P.GROUPS < P.ODDS); ok.equal(P.COINS, 11); J(span(9)).forEach(i => { const t = P.THROWS[i]; ok.equal(t.bad.length, count(11, 5, t.col)); });
ok.equal(P.THROWS.length, 9); const hits = span(9).filter(i => P.THROWS[i].bad.length).length; ok.ok(hits > 0 && hits < 9); for (let n = 5; n < 60; n++) { const N = Math.floor(2 ** (n / 2)); let l = 1 - C2(n); for (let i = 0; i < n; i++) l += Math.log2((N - i) / (i + 1)); if (N >= n) ok.ok(l < 0); } function C2(n) { return n * (n - 1) / 2; }
ok.equal(P.LOW, 43); ok.equal(P.HIGH, 46); ok.ok(Math.abs(P.ROOT ** 2 - 2) < 1e-12); same(J(P.BASES).map(b => b[0]), [4, 3.8, 3.105]);
};
