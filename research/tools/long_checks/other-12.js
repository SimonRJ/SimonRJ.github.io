// Other-12: squares in arithmetic progressions. The counts, the five points on a circle and each small step of the argument, worked out again.
module.exports = ({film, ok, J, S: str, sum}) => {
const span = n => Array.from({length: n}, (_, i) => i), P = film('other-12-problem'), T = film('other-12-solution'), SQ = new Set(span(3000).map(i => i * i)), count = (a, q, n) => span(n).filter(j => SQ.has(a + q * j)).length, near = (a, b, e = 1e-9) => ok.ok(Math.abs(a - b) <= e * Math.max(1, Math.abs(b)), a + ' ' + b);
/* the lists of the problem film */
ok.deepEqual(J(P.JUMP), [1, 25, 49, 73, 97, 121]); ok.deepEqual(J(P.ROWS).map(([a, q]) => count(a, q, 6)), [2, 3, 4].map((v, i) => P.count(...J(P.ROWS)[i], 6))); ok.equal(count(1, 24, 6), 4); ok.equal(count(1, 1, 100), 10);
J(P.A).forEach((v, i) => ok.equal(v, count(1, 1, i + 1))); J(P.B).forEach((v, i) => ok.equal(v, count(1, 24, i + 1))); J(P.SHARE).forEach(([n, c]) => { let k = 0; for (let x = 1; x * x <= 1 + 24 * (n - 1); x++) if (x % 24 && (x * x - 1) % 24 === 0) k++; ok.equal(c, k); });
span(5000).forEach(x => ok.equal(x * x % 24 === 1, x % 2 > 0 && x % 3 > 0)); [5, 7, 11, 13, 17].forEach(r => ok.equal((r * r - 1) % 24, 0));
const pent = new Set(span(40).flatMap(k => [k * (3 * k - 1) / 2, k * (3 * k + 1) / 2])); ok.deepEqual(J(P.UPS), [...pent].map(v => v + 1).filter(n => n > 6 && n < 53).sort((a, b) => a - b)); ok.deepEqual(J(P.UPS), [8, 13, 16, 23, 27, 36, 41, 52]);
let c1 = 0, c2 = 0, top1 = 0, top2 = 0; for (let n = 1; n <= 200000; n++) { if (SQ.has(n)) c1++; if (SQ.has(1 + 24 * (n - 1))) c2++; top1 = Math.max(top1, c1 / Math.sqrt(n)); top2 = Math.max(top2, c2 / Math.sqrt(n)); } ok.ok(top1 <= 1 && top2 > 1 && top2 < 1.86); near(c2 / Math.sqrt(200000), Math.sqrt(8 / 3), .01);
// no four squares in a row, and no better list than 1, 25, 49, ... among many small ones
for (let a = 0; a < 400; a++) for (let b = a + 1; b < 700; b++) { const q = b * b - a * a; ok.ok(!(SQ.has(b * b + q) && SQ.has(b * b + 2 * q))); }
for (let q = 1; q <= 130; q++) for (let x = 0; x <= 15 * q; x++) { const c = count(x * x, q, 30); if (c > 7) ok.ok(c <= count(1, 24, 30)); let k = 0; for (let n = 6; n <= 12; n++) { k = count(x * x, q, n); if (k > 3) ok.ok(k <= count(1, 24, n)); } if (x > 40) x += 2; }
const omega = q => { let w = 0; for (let p = 2; p * p <= q; p++) if (q % p === 0) { w++; while (q % p === 0) q /= p; } return w + (q > 1); }, roots = (a, q) => span(q).filter(x => (x * x - a) % q === 0); ok.deepEqual(J(P.CLOCK), [1, 5, 7, 11, 13, 17, 19, 23]); ok.deepEqual(J(P.CLOCKS), [5, 24, 120, 840].map(q => [q, roots(1, q).length])); ok.deepEqual(J(P.PAST), [10000, 3981, 1000]); near(3981 ** 5, 1e18, .001);
/* the solution film: abc triples */
const rad = n => { let r = 1; for (let p = 2; p <= n; p++) if (n % p === 0) { r *= p; while (n % p === 0) n /= p; } return r; }; J(T.TRIPLES).forEach(([a, b, c, r]) => { ok.equal(a + b, c); ok.equal(rad(a * b * c), r); }); ok.deepEqual(J(T.TRIPLES).map(t => t[3]), [6, 42, 2310]); span(200).slice(1).forEach(n => { ok.ok(rad(n ** 4) <= n); });
/* equal totals */
ok.equal(1 + 169, 170); ok.equal(49 + 121, 170); for (let N = 1; N < 20000; N++) { const m = Math.floor(5 * Math.sqrt(N)) + 1; ok.ok(m * (m - 1) / 2 > 4 * (2 * N - 1)); }
const pts = J(T.POINTS), S = T.S, all = []; for (let x = 1; x * x < S; x++) for (let y = 1; y < x; y++) if (x * x + y * y === S) all.push([x, y]); ok.equal(str(all.reverse()), str(pts)); ok.equal(pts.length, 5); ok.equal(T.SUM, 677); let pairs = 0; for (let i = 0; 2 * i < 677; i++) if (SQ.has(1 + 24 * i) && SQ.has(1 + 24 * (677 - i))) pairs++; ok.equal(pairs, 5); J(T.PLACES).forEach(([a, b]) => { ok.equal(a + b, 677); ok.ok(Math.max(a, b) < 677 && SQ.has(1 + 24 * a) && SQ.has(1 + 24 * b)); });
/* four points: the identity, the hidden squares and the equation of fourth powers, in exact whole numbers */
const D = (i, j) => { const [[x, y], [u, v]] = [pts[i], pts[j]].map(p => p.map(BigInt)); return (x * x - y * y) * 2n * u * v - 2n * x * y * (u * u - v * v); }, N = 677;
for (const [a, b, c, d] of [[0, 1, 2, 3], [0, 1, 2, 4], [0, 2, 3, 4], [1, 2, 3, 4]]) ok.ok(D(a, b) * D(c, d) + D(a, d) * D(b, c) === D(a, c) * D(b, d));
// the shared factor: the largest norm of a Gaussian integer that divides both points
const divides = ([a, b], [x, y]) => { const n = a * a + b * b; return (x * a + y * b) % n === 0 && (y * a - x * b) % n === 0; }, common = (i, j) => { let best = 1; for (let a = 0; a < 128; a++) for (let b = 0; b < 128; b++) if (a * a + b * b > best && divides([a, b], pts[i]) && divides([a, b], pts[j])) best = a * a + b * b; return best; };
for (let i = 0; i < 5; i++) for (let j = i + 1; j < 5; j++) { const k = common(i, j); ok.equal(T.shared(i, j), k); ok.ok(D(i, j) > 0n && D(i, j) % (24n * BigInt(k) ** 2n) === 0n); const r = Number(D(i, j) / 24n / BigInt(k) ** 2n); ok.equal(T.rest(i, j), r); ok.ok(r <= N * N && k * k <= N * S); }
const Q = J(T.QUARTIC); ok.deepEqual(Q, [[7474866, 1], [420, 625], [6006, 169]]); ok.equal(7474866 * 1 ** 4 + 420 * 25 ** 4, 6006 * 13 ** 4); ok.ok(Q.every(([c, p]) => Number.isInteger(Math.sqrt(p)) && c < N ** 4));
J(T.SIDE).forEach((v, i) => ok.equal(v, divides([3, 2], pts[i]) ? 0 : divides([3, -2], pts[i]) || divides([2, 3], pts[i]) ? 1 : 2)); ok.equal(sum(J(T.SIDE)) * (5 - sum(J(T.SIDE))), 6);
const split = set => { let k = 0; for (let i = 0; i < 5; i++) for (let j = 0; j < i; j++) k += set.includes(i) !== set.includes(j); return k; }; ok.equal(split([0]), 4); ok.equal(split([1, 3]), 6); ok.equal(3 * 5 / 4, 15 / 4);
/* counting the roots */
const gcd = (a, b) => b ? gcd(b, a % b) : a; for (let q = 1; q < 260; q++) for (let a = 1; a < q; a += 1 + q % 7) if (gcd(a, q) === 1) { ok.ok(roots(a, q).length <= 2 * 2 ** omega(q)); for (const n of [10, 60]) ok.ok(count(a, q, n) <= 2 * 2 ** omega(q) * (1 + Math.sqrt(n / q))); }
for (let q = 1; q < 40000; q++) ok.ok(2 ** omega(q) <= 1.64 * Math.sqrt(q)); [2, 6, 30, 210, 2310, 30030].forEach((q, i) => ok.equal(2 ** omega(q), 2 ** (i + 1))); ok.equal(T.roots(24).length, 8);
};
