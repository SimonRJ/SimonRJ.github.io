// OPAC-031: sizes of the coinvariant rings by straight linear algebra, races with ties, staircases, and how a shuffle acts.
const PR = 1000003, span = n => [...Array(n).keys()], sum = a => a.reduce((x, y) => x + y, 0), inv = a => { let r = 1, e = PR - 2; a = (a % PR + PR) % PR; while (e) { if (e & 1) r = r * a % PR; a = a * a % PR; e >>= 1; } return r; };
const powers = (n, d) => n ? span(d + 1).flatMap(i => powers(n - 1, d - i).map(r => [i, ...r])) : d ? [] : [[]], cross = L => L.reduce((A, B) => A.flatMap(a => B.map(b => [...a, b])), [[]]);
// A monomial: one list of exponents for every set of letters. The last l sets change sign when two letters swap.
const mono = (n, k, deg) => cross(deg.map((d, a) => powers(n, d).filter(r => a < k || r.every(v => v < 2))));
const mul = (k, a, b) => { let s = 1; const seq = m => m.slice(k).flatMap((r, q) => r.flatMap((v, i) => v ? [q * 100 + i] : [])), S = [...seq(a), ...seq(b)]; if (new Set(S).size < S.length) return null; for (let i = 0; i < S.length; i++) for (let j = i + 1; j < S.length; j++) if (S[i] > S[j]) s = -s; return [s, a.map((r, q) => r.map((v, i) => v + b[q][i]))]; };
const gens = (n, k, deg) => deg.some((d, a) => a >= k && d > 1) ? null : span(n).map(i => deg.map(d => span(n).map(j => i === j ? d : 0)));
const degrees = (m, d) => powers(m, d);
function piece(n, k, l, deg, move) { // size of the quotient in one degree, and the trace of a shuffle on it
  const M = mono(n, k, deg), at = new Map(M.map((m, i) => [JSON.stringify(m), i])), rows = [], N = M.length; if (!N) return [0, 0];
  for (const e of cross(deg.map(d => span(d + 1)))) { const t = sum(e); if (!t || t > n) continue; const G = gens(n, k, e); if (!G) continue; for (const m of mono(n, k, deg.map((d, a) => d - e[a]))) { const r = Array(N).fill(0); for (const g of G) { const p = mul(k, m, g); if (p) r[at.get(JSON.stringify(p[1]))] += p[0]; } rows.push(r); } }
  const piv = new Map(); for (const r of rows) { for (const [c, q] of piv) if (r[c]) { const f = r[c]; for (let j = 0; j < N; j++) r[j] = ((r[j] - f * q[j]) % PR + PR) % PR; } const c = r.findIndex(v => (v % PR + PR) % PR); if (c < 0) continue; const f = inv(r[c]); for (let j = 0; j < N; j++) r[j] = ((r[j] % PR + PR) * f) % PR; for (const [, q] of piv) if (q[c]) { const h = q[c]; for (let j = 0; j < N; j++) q[j] = ((q[j] - h * r[j]) % PR + PR) % PR; } piv.set(c, r); }
  let tr = 0; if (move) M.forEach((m, i) => { if (piv.has(i)) return; const w = m.map(r => span(n).map(j => r[move.indexOf(j)])); let s = 1; m.slice(k).forEach(r => { const on = span(n).filter(j => r[j]).map(j => move[j]); on.forEach((a, x) => on.slice(x + 1).forEach(b => { if (a > b) s = -s; })); }); const c = at.get(JSON.stringify(w)); if (c === i) tr += s; else if (piv.has(c)) tr -= s * piv.get(c)[i]; });
  return [N - piv.size, ((tr % PR + PR + PR / 2 | 0) % PR) - (PR / 2 | 0)]; }
function size(n, k, l, move) { let tot = 0, tr = 0; const by = {}; for (let d = 0; ; d++) { let got = 0; for (const deg of degrees(k + l, d)) { const [a, b] = piece(n, k, l, deg, move); got += a; tr += b; if (a) by[deg] = a; } tot += got; if (!got) return {tot, tr, by}; } }
module.exports = ({film, ok, S: J, parts}) => {
const P = film('opac-031-problem'), Q = film('opac-031-partial'), T = (n, c) => ok.ok(c, n), size2 = (k, l) => size(2, k, l).tot;
P.SIZES.forEach(([t, k, l, v]) => T('size for ' + t, size(3, k, l).tot === v));
T('two labels', size2(1, 0) === 2 && size2(1, 1) === 3 && size2(2, 0) === 3);
const big = size(3, 1, 1, [1, 0, 2]), two = size(2, 1, 1, [1, 0]); T('degrees of the thirteen', J(Q.P3) === '[[1,2,2,1],[2,3,1],[1]]' && Q.P3.every((p, t) => p.every((v, d) => big.by[[d, t]] === v)) && Object.values(big.by).length === 8);
const fall = n => n ? span(n).reduce((a, k) => a + bin(n, k) * fall(k), 0) : 1, bin = (n, k) => k ? bin(n - 1, k - 1) * n / k : 1; T('races 1, 3, 13, 75, 541', J([1, 2, 3, 4, 5].map(fall)) === '[1,3,13,75,541]' && size(4, 1, 1).tot === 75 && Q.R3.length === 13 && new Set(Q.R3.map(r => J(r))).size === 13 && J(Q.GROUPS) === '[6,6,1]');
T('a swap acts with the sign turned', two.tr === -1 && big.tr === -3 && Q.FIXED.length === 3 && size(3, 1, 1, [1, 2, 0]).tr === 1);
const h = (n, S) => { let v = S.includes(1) ? 0 : 1; return span(n).map(i => i ? S.includes(i + 1) ? v : ++v : v); }; T('staircases', J(Q.SETS.map(([S, a]) => J(a) === J(h(3, S)) ? a.reduce((x, y) => x * y) : -1)) === '[6,2,4,1]' && [2, 3, 4, 5].every(n => sum(span(2 ** n).map(m => h(n, span(n).filter(i => m >> i & 1).map(i => i + 1)).reduce((x, y) => x * y))) === fall(n)));
T('staircase letters', J(P.STAIR.map(sum).sort()) === '[0,1,1,2,2,3]' && [0, 1, 2, 3].every(d => size(3, 1, 0).by[[d]] === P.STAIR.filter(e => sum(e) === d).length));
const parks = n => cross(span(n).map(() => span(n).map(v => [v + 1]))).filter(a => a.slice().sort().every((v, i) => v <= i + 1)).length; T('parked cars', J([1, 2, 3, 4].map(parks)) === '[1,3,16,125]' && P.PARK.length === 3);
};
