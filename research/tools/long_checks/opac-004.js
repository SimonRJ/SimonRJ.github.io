// OPAC-004: cranks counted one partition at a time, the two ends moved, and the runs found by dividing.
module.exports = ({film, ok, J, sum, mod, parts}) => {
const crank = l => { let w = 0, b = 0; for (const v of l) if (v === 1) w++; if (!w) return Math.max(...l); for (const v of l) if (v > w) b++; return b - w; }, M = n => { const t = {}; for (const p of parts(n)) t[crank(p)] = (t[crank(p)] || 0) + 1; return t; }, tidy = t => Object.fromEntries(Object.entries(t).filter(e => e[1])), count = a => a.reduce((o, k) => (o[k] = (o[k] || 0) + 1, o), {});
const moved = (n, a) => { const t = M(n), add = (k, v) => { t[k] = (t[k] || 0) + v; }; add(n, -1); add(-n, -1); add(n - a, 1); add(a - n, 1); return tidy(t); };
const divide = (t, len, n) => { const r = {...t}, c = {}; for (let k = -n; k <= n; k++) { const v = r[k] || 0; if (v) { c[k] = v; for (let i = 0; i < len; i++) r[k + i] = (r[k + i] || 0) - v; } } ok.ok(Object.values(r).every(v => !v)); return c; };
const P = film('opac-004-problem'), S = film('opac-004-solution');
ok.deepEqual(J(P.NINE), M(9)); for (const [k, r, n, a, c] of [['F9', 'r9', 9, 5, 6], ['F12', 'r12', 12, 7, 11], ['F17', 'r17', 17, 11, 27]]) { ok.deepEqual(tidy(J(P[k])), moved(n, a)); ok.deepEqual(count(P[r]), divide(moved(n, a), a, n)); ok.equal(P[r].length, c); }
ok.deepEqual(J(P.r9), [-7, -5, -3, -1, 1, 3]); ok.deepEqual([Math.min(...P.r12), Math.max(...P.r12)], [-10, 4]); ok.deepEqual(divide(M(4), 5, 4), {'-4': 1, '-3': -1, '-2': 1, '-1': -1, 0: 1}); ok.deepEqual(divide(moved(4, 5), 5, 4), {'-2': 1});
for (const x of [...P.SIX, ...P.FOUR]) ok.equal(x[1], crank(x[0])); ok.equal(new Set(J(P.SIX).map(x => mod(x[1], 11))).size, 11); ok.equal(crank([2, 1, 1]), -2);
for (const [n, m] of [[9, 5], [14, 5], [19, 5], [12, 7], [19, 7], [6, 11], [17, 11]]) { const t = M(n), c = Array(m).fill(0); for (const k in t) c[mod(+k, m)] += t[k]; ok.equal(new Set(c).size, 1); ok.ok(!t[n - 1]); ok.equal(t[n], 1); }
const p = [1]; for (let i = 1; i < 60; i++) p[i] = 0; for (let k = 1; k < 60; k++) for (let i = k; i < 60; i++) p[i] += p[i - k]; ok.deepEqual([p[26], p[39], p[28]], [2436, 31185, 3718]);
ok.deepEqual(tidy(J(S.F9)), moved(9, 5)); ok.deepEqual(J(S.SQ), [0, 1, 4, 2, 2, 4, 1]); for (const a of [0, 1, 2, 4]) for (const b of [0, 1, 2, 4]) ok.equal((a + b) % 7 === 0, a + b === 0);
for (let i = 0; i < 20; i++) for (let j = 0; j < 20; j++) { const n = i * (i + 1) / 2 + j * (j + 1) / 2; ok.equal(8 * n + 2, (2 * i + 1) ** 2 + (2 * j + 1) ** 2); if (n % 7 === 5) ok.ok((2 * i + 1) % 7 === 0 && (2 * j + 1) % 7 === 0); }
ok.deepEqual(J(S.END), [1, 0, 1, 1, 2, 2, 4, 4, 7, 8, 12, 14, 21]); { const t = {}; const M44 = J(S.BIG); ok.equal(sum(Object.values(M44)), p[44]); for (let k = 2; k <= 12; k++) ok.equal(M44[44 - k], p[k] - p[k - 1]); for (let m = 0; m <= 42; m++) ok.ok(M44[m] >= M44[m + 1]); }
ok.deepEqual(J(S.LEFT), [0, 0, 1, 1, 2, 3, 4, 4, 7, 8, 12, 14]); const L = J(S.LEFT), b = []; L.forEach((v, i) => { b[i] = v - sum([1, 2, 3, 4].map(q => b[i - q] || 0)); }); ok.deepEqual(J(S.B), b); ok.deepEqual([b[6], J(S.STEP)[11], b[11]], [1, 2, 3]);
// The rebuilt problem film: the seesaw shapes, the rolling wheels, the roller, and the jump of 4 that spoils the colours.
for (const [l, c] of P.SCALE) { ok.equal(sum(l), 9); ok.equal(c, crank(l)); } for (const [m, n, q] of P.ROLL) { ok.equal(parts(n).length, q); ok.equal(q % m, 0); }
{ const h = {}; for (const [v, a] of P.WALK) for (let i = 0; i < 5; i++) h[a + i] = (h[a + i] || 0) + v; ok.deepEqual(tidy(h), M(4)); const c = Array(5).fill(0), t = M(9); for (const k in t) c[mod(+k === 9 ? 5 : +k, 5)] += t[k]; ok.deepEqual(c, [7, 6, 6, 6, 5]); }
// The rebuilt solution film: the red fields among the pairs, and the relay on the left end of size 44.
ok.deepEqual(J(S.HIT), [[3, 3], [3, 10], [10, 3], [10, 10]]); { const st = Array(12).fill(0), h = Array(12).fill(0); for (const a of J(S.LANES)) a.forEach((x, q) => { st[x]++; if (q) ok.equal(x - a[q - 1], 5); for (let i = x; i < Math.min(12, x + 5); i++) h[i]++; }); ok.deepEqual(st, J(S.B)); ok.deepEqual(h, J(S.LEFT)); }
};
