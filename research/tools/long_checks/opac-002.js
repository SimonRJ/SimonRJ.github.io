// OPAC-002: ranks counted one partition at a time, runs found by division, the hill by comparing heights.
module.exports = ({film, ok, J, sum, parts}) => {
const N = n => { const t = {}; for (const p of parts(n)) { const r = p[0] - p.length; t[r] = (t[r] || 0) + 1; } return t; }, fix = n => { const t = N(n); for (const s of [1, -1]) { t[s * (n - 1)]--; t[s * (n - 2)] = (t[s * (n - 2)] || 0) + 1; } return t; };
const tidy = t => Object.fromEntries(Object.entries(t).filter(e => e[1]).map(([k, v]) => [k, v])), same = (a, b) => ok.deepEqual(tidy(J(a)), tidy(b));
const divide = (t, m, n) => { const r = {...t}, c = {}; for (let k = -n; k <= n; k++) { const v = r[k] || 0; if (v) { c[k] = v; for (let i = 0; i < m; i++) r[k + i] = (r[k + i] || 0) - v; } } ok.ok(Object.values(r).every(v => !v)); return c; };
const count = a => a.reduce((o, k) => (o[k] = (o[k] || 0) + 1, o), {});
const P = film('opac-002-problem'), S = film('opac-002-solution');
same(P.RAW, N(9)); same(P.FIX, fix(9)); same(P.F14, fix(14)); same(P.F12, fix(12)); ok.equal(P.SHOW[0] - P.SHOW.length, 1);
ok.deepEqual(count(P.r9), divide(fix(9), 5, 9)); ok.deepEqual(count(P.r14), divide(fix(14), 5, 14)); ok.deepEqual(count(P.r12), divide(fix(12), 7, 12)); ok.deepEqual([P.r9.length, P.r14.length, P.r12.length], [6, 27, 11]);
ok.deepEqual(J(P.r9), [-7, -4, -2, -2, 0, 3]); ok.deepEqual(divide(N(9), 5, 9), {'-8': 1, '-7': -1, '-6': 1, '-4': 1, '-3': 1, '-1': 1, 0: 1, 2: 1, 3: -1, 4: 1});       // the two minus signs before the repair
same(S.FIX, fix(9)); same(S.T14, N(14)); same(S.BIG, N(39)); same(S.T38, N(38)); ok.equal(sum(Object.values(N(39))), 31185);
const up = n => { const t = N(n); for (let m = 0; m <= n - 3; m++) if ((t[m] || 0) < (t[m + 1] || 0)) return true; return false; }; ok.ok(up(14) && up(38)); for (let n = 39; n <= 46; n++) ok.ok(!up(n));
const p = [1]; for (let i = 1; i <= 99; i++) p[i] = 0; for (let k = 1; k <= 99; k++) for (let i = k; i <= 99; i++) p[i] += p[i - k]; ok.equal(p[99], 169229875); ok.deepEqual(J(S.PN), p.slice(0, 13));
const bend = (a, r) => p[a] - 2 * p[a + r] + p[a + 2 * r], drop = (m, n) => { let v = 0; for (let r = 1; ; r++) { const at = i => i < 0 ? 0 : p[i], w = n - 3 * r * r / 2 - (m + 1.5) * r; if (w + 2 * r < 0) return v; v += (r % 2 ? 1 : -1) * (at(w) - 2 * at(w + r) + at(w + 2 * r)); } };
ok.deepEqual([bend(6, 1), bend(0, 2)], [3, 2]); for (const n of [9, 14, 20]) { const t = N(n); for (let m = 0; m < n; m++) ok.equal(drop(m, n), (t[m] || 0) - (t[m + 1] || 0)); }
for (const [m, v] of Object.entries(S.START)) ok.equal(S.START[-4 - m], v);
// The rebuilt problem film: six teams of five real partitions, one rank up each step, and all six piles that are cut.
ok.equal(P.TEAMS.length, 6); const T = J(P.TEAMS), key = l => l.join(), rk = l => { const r = l[0] - l.length; return Math.abs(r) === 8 ? r / 8 * 7 : r; }; ok.equal(new Set(T.flat().map(key)).size, 30); ok.ok(T.flat().every(l => sum(l) === 9)); ok.ok(T.every(t => t.length === 5 && t.every((l, i) => rk(l) === rk(t[0]) + i)));
for (const [n, m, t, r] of P.SEVERAL) { same(t, fix(n)); const c = divide(fix(n), m, n); ok.ok(Object.values(c).every(v => v > 0)); ok.equal(sum(Object.values(c)), r); ok.equal(r * m, parts(n).length); }
// The rebuilt solution film: the dents from size 14 to 45, and the loudness round the circle, from the series itself.
for (const [n, d] of J(S.DENTS)) { const t = N(n); ok.deepEqual(d, Array.from({length: n - 2}, (_, m) => m).filter(m => (t[m] || 0) < (t[m + 1] || 0))); if (n > 38) ok.equal(d.length, 0); } ok.equal(S.DENTS.length, 32); ok.equal(J(S.DENTS).filter(v => v[1].length).at(-1)[0], 38);
const pp = [1, ...Array(400).fill(0)]; for (let k = 1; k <= 400; k++) for (let i = k; i <= 400; i++) pp[i] += pp[i - k]; [0, 180, 120].forEach((deg, i) => { let re = 0, im = 0; pp.forEach((v, n) => { const a = n * deg * Math.PI / 180, r = v * .8 ** n; re += r * Math.cos(a); im += r * Math.sin(a); }); ok.ok(Math.abs(Math.log(Math.hypot(re, im)) - S.ROUND[i]) < .01); });
};
