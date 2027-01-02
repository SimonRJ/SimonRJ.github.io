// Other-18: van der Waerden numbers. Red and blue numbers become bit masks; a mask cut with its own shifts shows every run of equal steps.
module.exports = ({film, ok, J, S, sum}) => {
const span = n => Array.from({length: n}, (_, i) => i), P = film('other-18-problem'), same = (a, b) => ok.deepEqual(J(a), J(b));
const runs = (c, k) => { const n = c.length, V = [...new Set(c)]; let t = 0; V.forEach(v => { const m = c.reduce((u, x, i) => x === v ? u | 1n << BigInt(i) : u, 0n); for (let d = 1; d * (k - 1) < n; d++) { let q = m; for (let i = 1; i < k && q; i++) q &= m >> BigInt(i * d); if (q) t += q.toString(2).replace(/0/g, '').length; } }); return t; };
/* small colourings */
ok.equal(runs(J(P.BAD), 3), J(P.single(P.BAD, 3)).length); ok.ok(runs(J(P.BAD), 3) > 0); same(P.HIT, [1, 4, 7]); ok.ok(J(P.HIT).every(i => P.BAD[i] === 1)); ok.equal(runs(J(P.GOOD), 3), 0);
ok.equal(P.TWELVE.length, 12); let c = 0; for (let m = 1; m < 7; m++) c += Math.min(m, 7 - m); ok.equal(c, 12); // count by the middle number
const grow = (r, k, n) => { let L = [[]]; const sizes = []; for (let m = 1; m <= n; m++) { L = L.flatMap(q => span(r).map(v => [...q, v])).filter(q => !runs(q, k)); sizes.push(L.length); if (!L.length) break; } return [L, sizes]; };
same([...J(P.LEFT)].map(String).sort(), grow(2, 3, 8)[0].map(String).sort()); ok.equal(P.LEFT.length, 6); ok.equal(P.EIGHT.length, 256); ok.equal(grow(2, 3, 9)[1][8], 0); J(P.LEFT).forEach(q => [0, 1].forEach(v => ok.ok(runs([...q, v], 3) > 0)));
/* 35: a search that puts one number after the other; also 27 with three colours */
const deepest = (r, k) => { let best = 0; const q = []; const free = v => { const m = q.length; for (let d = 1; m - (k - 1) * d >= 0; d++) { let i = 1; while (i < k && q[m - i * d] === v) i++; if (i === k) return false; } return true; }; const go = top => { best = Math.max(best, q.length); for (let v = 0; v < Math.min(r, top + 2); v++) if (free(v)) { q.push(v); go(Math.max(top, v)); q.pop(); } }; go(-1); return best + 1; };
same(P.KNOWN, [[3, 9], [4, 35], [5, 178], [6, 1132]]); ok.equal(deepest(2, 3), 9); ok.equal(deepest(2, 4), 35); ok.equal(deepest(3, 3), 27); ok.equal(P.THREE.length, 26); ok.equal(runs(J(P.THREE), 3), 0); same([...new Set(J(P.THREE))].sort(), [0, 1, 2]);
/* blocks */
ok.equal(P.BLOCKS.length, 33); const [i, j] = J(P.TWIN); ok.ok(i < j); same(P.BLOCKS[i], P.BLOCKS[j]); for (let a = 1; a <= 33; a++) for (let b = a + 1; b <= 33; b++) ok.ok(2 * b - a <= 65); ok.equal(65 * 5, 325);
[P.REDWAY, P.BLUEWAY].forEach((w, n) => { const [a, b, d] = J(w); ok.equal(b - a, d - b); ok.equal(d, 12); [a, b].forEach(x => ok.equal(P.PATTERN[x % 5], n ? 0 : 1)); });
span(32).forEach(m => { const q = span(5).map(x => m >> x & 1), e = [[0, 1], [0, 2], [1, 2]].find(([x, y]) => q[x] === q[y]); ok.ok(e && 2 * e[1] - e[0] < 5); });
/* colours from squares: Euler’s rule decides without listing the squares */
const pow = (b, e, m) => { let r = 1; b %= m; while (e) { if (e & 1) r = r * b % m; b = b * b % m; e >>= 1; } return r; }, prime = p => { for (let q = 2; q * q <= p; q++) if (p % q === 0) return false; return true; };
[[P.SMALL, P.TINY, 4, 3], [P.BIG, P.LONG, 7, 6]].forEach(([A, L, k, t]) => { const [p, n] = J(A), l = J(L); ok.ok(prime(p)); ok.equal(n, t * p + 1); ok.equal(l.length, n); l.forEach((v, x) => { if (x % p) ok.equal(v, pow(x, (p - 1) / 2, p) === 1 ? 1 : 0); }); ok.equal(runs(l, k), 0); }); same(P.squares(11), [1, 3, 4, 5, 9]); same([1, 4, 9, 16, 25].map(x => x % 11), [1, 4, 9, 5, 3]);
/* big numbers */
ok.equal(P.WAYS.length, 1116); ok.equal(BigInt(P.WAYS), 1n << 3704n); same(P.TOWER, [16, 65536, 19729]); ok.equal(Math.floor(65536 * Math.log10(2)) + 1, 19729); same(P.LOWER, [[4, 32], [5, 80], [6, 192], [7, 448]]); J(P.LOWER).slice(0, 3).forEach(([k, v]) => ok.ok(v < J(P.KNOWN).find(q => q[0] === k)[1])); ok.equal(P.DAYS, 253);
/* the partial film */
const Q = film('other-18-partial'), hist = (r, k) => grow(r, k, 60)[1].slice(0, -1), okay = (c, k, n) => { ok.equal(c.length, n); ok.equal(runs(c, k), 0); };
same(Q.R3, hist(2, 3)); same(Q.R3, [2, 4, 6, 10, 14, 20, 16, 6]); same(Q.R4, hist(2, 4)); ok.equal(Q.R4.length, 34); ok.equal(Math.max(...Q.R4), 1948); ok.equal(Q.R4[17], 1948); ok.equal(Q.R4[33], 28); ok.equal(Q.R33.length, 26); ok.equal(Math.max(...Q.R33), 95520); ok.equal(Q.R33[25], 48);
same([...J(Q.G34)].map(String).sort(), grow(2, 4, 34)[0].map(String).sort()); okay(J(Q.G26), 3, 26); ok.equal(new Set(J(Q.G26)).size, 3); same(span(9).map(d => J(Q.TREE).filter(t => t[0] === d && t[3]).length), [1, 2, 3, 5, 7, 10, 8, 3, 0]);
okay(J(Q.W34), 4, 34); okay(J(Q.W177), 5, 177); okay(J(Q.W1131), 6, 1131); okay(J(Q.W3703), 7, 3703);
J(Q.WHEELS).forEach(([k, p, n]) => { ok.equal(n, (k - 1) * p + 1); const c = J({34: Q.W34, 177: Q.W177, 1131: Q.W1131, 3703: Q.W3703}[n]); c.forEach((v, i) => { if (i % p && i + p < n) ok.equal(v, c[i + p]); }); });
same(J(Q.KNOWN).map(q => q.slice(0, 2)), P.KNOWN); same(Q.DIGITS, [9, 35, 178, 1132, 3704].map(n => Math.floor(n * Math.log10(2)) + 1)); same(Q.LOW, [3, 4, 5, 6, 7].map(k => k * 2 ** (k - 1)));
/* neighbouring remainders: the longest run of one colour, with multiples of p counted for either colour, is shorter than the progression */
[[11, 4, 0], [617, 7, 1]].forEach(([p, k, i]) => { let m = 0; [1, p - 1].forEach(v => { let r = 0; for (let x = 0; x < 2 * p; x++) { const e = x % p ? pow(x, (p - 1) / 2, p) : v; r = e === v ? r + 1 : 0; m = Math.max(m, r); } }); ok.equal(m, J(Q.RUNS)[i]); ok.ok(m < k); });
};
