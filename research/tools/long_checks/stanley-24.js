// Stanley-24: permanents worked out by expanding along the first row, real zeros decided by exact Sturm chains, and the rule for staircases tested on all 350 of them.
module.exports = ({film, ok, J, S, sum}) => {
const range = n => Array.from({length: n}, (_, i) => i), near = (a, b, e = 1e-9) => ok.ok(Math.abs(a - b) < e, `${a} ${b}`), minor = (A, i, j) => A.filter((_, r) => r !== i).map(r => r.filter((_, c) => c !== j));
const plus = (p, q) => range(Math.max(p.length, q.length)).map(i => (p[i] || 0n) + (q[i] || 0n)), by = (p, q) => { const r = Array(p.length + q.length - 1).fill(0n); p.forEach((a, i) => q.forEach((b, j) => { r[i + j] += a * b; })); return r; };
const per = A => A.length ? A[0].reduce((t, v, j) => plus(t, by(v, per(minor(A, 0, j)))), [0n]) : [1n], shift = A => per(A.map(r => r.map(v => [BigInt(v), 1n]))), plain = p => p.map(Number);
const sign = x => x > 0n ? 1 : x < 0n ? -1 : 0, size = x => x < 0n ? -x : x, gcd = (a, b) => b ? gcd(b, a % b) : size(a), slim = p => { while (p.length && !p.at(-1)) p.pop(); const g = p.reduce((t, v) => gcd(t, v), 0n); return g > 1n ? p.map(v => v / g) : p; };
const real = p => { const chain = [slim([...p]), slim(p.slice(1).map((v, i) => v * BigInt(i + 1)))]; while (chain.at(-1).length > 1) { let a = [...chain.at(-2)]; const b = chain.at(-1), l = size(b.at(-1)), t = BigInt(sign(b.at(-1))); while (a.length >= b.length) { const f = a.at(-1) * t, s = a.length - b.length; a = a.map(v => v * l); b.forEach((v, i) => { a[i + s] -= f * v; }); a.pop(); } a = slim(a.map(v => -v)); if (!a.length) break; chain.push(a); } const change = side => { let c = 0, last = 0; chain.forEach(q => { const x = sign(q.at(-1)) * (side < 0 && q.length % 2 === 0 ? -1 : 1); if (last && x !== last) c++; last = x; }); return c; }; return change(-1) - change(1) === chain[0].length - chain.at(-1).length; };
const L = film('stanley-24-problem'), F = film('stanley-24-solution');
{
  ok.equal(L.per(J(L.FIRST)), 14); ok.equal(Number(per(J(L.FIRST).map(r => r.map(v => [BigInt(v)])))[0]), 14);
  for (const [A, P] of [[L.CROSS, L.P1], [L.SORTED, L.P2], [L.TEAM, L.P3]]) ok.deepEqual(plain(shift(J(A))), J(P)); ok.deepEqual(J(L.P1), [1, 2, 2]); ok.deepEqual(J(L.P2), [0, 2, 2]); ok.deepEqual(J(L.P3), [0, 36, 30, 6]); ok.ok(!real(shift(J(L.CROSS)))); ok.ok(real(shift(J(L.TEAM))));
  for (const z of [0, -2, -3]) ok.equal(J(L.P3).reduce((t, v, i) => t + v * z ** i, 0), 0); const z2 = [.25 - .25, -.5]; near(1 + 2 * -.5 + 2 * z2[0], 0); near(2 * .5 + 2 * z2[1], 0);
  // Rooks on the staircase: the same counts as shuffles by drops.
  const orders = a => a.length ? a.flatMap((x, i) => orders([...a.slice(0, i), ...a.slice(i + 1)]).map(r => [x, ...r])) : [[]], P = orders([1, 2, 3, 4]), drops = p => p.filter((x, i) => i < 3 && x > p[i + 1]).length; ok.deepEqual(range(4).map(k => P.filter(p => drops(p) === k).length), J(L.HITS)); ok.deepEqual(J(L.HITS), J(F.HILL)); ok.equal(sum(L.HITS), 24); ok.deepEqual(J(L.STAIR), range(4).map(i => range(4).map(j => +(j > i)))); ok.equal([1, 0, 3, 2].filter((j, i) => L.STAIR[i][j]).length, 2);
  ok.ok(real(J(L.HITS).map(BigInt))); ok.equal(range(10).reduce((t, i) => t * (i + 1), 1), 3628800);
  // If 4 starts a drop, 3 does not become more likely to start one, and so for all pairs.
  const tops = p => p.filter((x, i) => i < 3 && x > p[i + 1]); for (const a of [2, 3, 4]) for (const b of [2, 3, 4]) if (a !== b) { const A = P.filter(p => tops(p).includes(a)), both = A.filter(p => tops(p).includes(b)), B = P.filter(p => tops(p).includes(b)); ok.ok(both.length * 24 <= A.length * B.length); }
  // Random sorted tables have only real zeros, whole tables with negative numbers too. Upside down gives the same.
  let seed = 7; const rnd = n => (seed = seed * 16807 % 2147483647) % n; for (let t = 0; t < 250; t++) { const n = 2 + rnd(4), C = range(n).map(() => range(n).map(() => rnd(15) - 6).sort((a, b) => b - a)), A = range(n).map(i => C.map(c => c[i])), p = shift(A); ok.ok(real(p)); ok.deepEqual(plain(shift([...A].reverse())), plain(p)); }
}
{
  // Layers of the column 5, 3, 3, 1.
  ok.deepEqual(range(4).map(i => sum(J(F.LAYERS).map(l => l[i]))), J(F.COLUMN)); J(F.LAYERS).forEach(l => ok.deepEqual(l, [...l].sort((a, b) => b - a)));
  // Complex numbers: table with second column 1, 0 and the letter i there; the first column stands alone.
  const mul = ([a, b], [c, d]) => [a * c - b * d, a * d + b * c], f = (u, v) => { const a = mul([u, 0], [0, 1]), b = mul([v, 0], [1, 1]); return [a[0] + b[0], a[1] + b[1]]; }; for (const [k, u, v] of [['UPV', 1, 0], ['DOWNV', 0, 1], ['ONES', 1, 1]]) { const back = mul(J(F[k]), f(1, 1)), w = f(u, v); near(back[0], w[0]); near(back[1], w[1]); } ok.ok(F.UPV[1] > 0 && F.DOWNV[1] < 0); near(F.ONES[1], 0);
  J(F.ZEROS).forEach((t, i) => { ok.ok(t[1] < 0); const one = mul([-t[0], -t[1]], F.PULLS[i]); near(one[0], 1); near(one[1], 0); ok.ok(F.PULLS[i][1] < 0); }); near(F.TOTAL[1], sum(J(F.PULLS).map(v => v[1])));
  // Every staircase up to 5 by 5, at random points modulo a prime: per(B) = x_n (k P + y_n ∂P).
  const M = 1000003n, mod = v => (v % M + M) % M, det = A => A.length ? mod(A[0].reduce((t, v, j) => t + v * det(minor(A, 0, j)), 0n)) : 1n; let seed = 5, count = 0; const rnd = () => BigInt(seed = seed * 16807 % 2147483647) % M;
  for (let n = 1; n <= 5; n++) { const go = c => { if (c.length < n) { for (let v = c.length ? c.at(-1) : 0; v <= n; v++) go([...c, v]); return; } count++; const old = c, turned = c[n - 1] === n; if (turned) c = range(n).map(j => old.filter(v => v <= j).length); ok.ok(c[n - 1] < n); const x = range(n).map(rnd), y = range(n).map(rnd), B = (X, Y) => range(n).map(i => range(n).map(j => i < c[j] ? Y[j] : X[i])), small = (X, Y) => minor(B(X, Y), n - 1, n - 1); if (turned) ok.equal(det(B(x, y)), det(range(n).map(i => range(n).map(j => i < old[j] ? x[j] : y[i])))); const P = det(small(x, y)), k = n - c[n - 1]; let d = 0n; const step = (v, i) => v.map((a, j) => a + BigInt(i === j)); for (let i = 0; i < n - k; i++) d += det(small(step(x, i), y)) - P; for (let j = 0; j < n - 1; j++) d += det(small(x, step(y, j))) - P; ok.equal(det(B(x, y)), mod(x[n - 1] * mod(BigInt(k) * P + y[n - 1] * mod(d)))); }; go([]); } ok.equal(count, 350);
  ok.deepEqual(J(F.STAIR), [['x₁', 'y₂', 'y₃'], ['x₂', 'x₂', 'y₃'], ['x₃', 'x₃', 'x₃']]);
}
};
