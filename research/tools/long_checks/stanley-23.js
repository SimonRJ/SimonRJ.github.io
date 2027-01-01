// Stanley-23: calm groups counted again in another way, real zeros decided by exact Sturm chains, and the piece formula tested with whole numbers on every small graph.
module.exports = ({film, ok, J, S, sum}) => {
const range = n => Array.from({length: n}, (_, i) => i), near = (a, b, e = 1e-9) => ok.ok(Math.abs(a - b) < e, `${a} ${b}`);
// The polynomial by leaving out one dot at a time, with big whole numbers.
const poly = (V, E) => { if (!V.length) return [1n]; const [u, ...rest] = V, foes = new Set(E.flatMap(([a, b]) => a === u ? [b] : b === u ? [a] : [])), a = poly(rest, E), b = poly(rest.filter(v => !foes.has(v)), E), r = [...a]; b.forEach((v, i) => { r[i + 1] = (r[i + 1] || 0n) + v; }); return r; };
const at = (p, x) => p.reduceRight((t, v) => t * x + v, 0n), diff = p => p.slice(1).map((v, i) => v * BigInt(i + 1)), sign = x => x > 0n ? 1 : x < 0n ? -1 : 0, size = x => x < 0n ? -x : x, plain = p => p.map(Number);
const gcd = (a, b) => b ? gcd(b, a % b) : size(a), slim = p => { while (p.length && !p.at(-1)) p.pop(); const g = p.reduce((t, v) => gcd(t, v), 0n); return g > 1n ? p.map(v => v / g) : p; };
// Number of different real zeros, and whether these are all zeros (each counted as often as it occurs).
const real = p => { const chain = [slim([...p]), slim(diff(p))]; while (chain.at(-1).length > 1) { let a = [...chain.at(-2)]; const b = chain.at(-1), l = size(b.at(-1)), t = BigInt(sign(b.at(-1))); while (a.length >= b.length) { const f = a.at(-1) * t, s = a.length - b.length; a = a.map(v => v * l); b.forEach((v, i) => { a[i + s] -= f * v; }); a.pop(); } a = slim(a.map(v => -v)); if (!a.length) break; chain.push(a); } const change = side => { let c = 0, last = 0; chain.forEach(q => { const x = sign(q.at(-1)) * (side < 0 && q.length % 2 === 0 ? -1 : 1); if (last && x !== last) c++; last = x; }); return c; }; const distinct = p.length - chain.at(-1).length; return [change(-1) - change(1), distinct]; };
const joined = (E, a, b) => E.some(([x, y]) => (x === a && y === b) || (x === b && y === a)), claw = (n, E) => range(n).some(c => { const N = range(n).filter(v => v !== c && joined(E, c, v)); return N.some((a, i) => N.slice(i + 1).some((b, j) => !joined(E, a, b) && N.slice(i + j + 2).some(d => !joined(E, a, d) && !joined(E, b, d)))); });
const L = film('stanley-23-problem'), F = film('stanley-23-solution'), six = range(6).map(i => [i, (i + 1) % 6]), star = [[0, 1], [0, 2], [0, 3]];
{
  ok.deepEqual(plain(poly(range(6), six)), J(L.SIX)); ok.deepEqual(plain(poly(range(4), star)), J(L.CLAWS)); ok.deepEqual(J(L.SIX), [1, 6, 9, 2]); ok.deepEqual(J(L.CLAWS), [1, 4, 3, 1]); ok.deepEqual(real(poly(range(6), six)), [3, 3]); ok.deepEqual(real(poly(range(4), star)), [1, 3]);
  const val = (p, x) => p.reduce((t, v, i) => t + v * x ** i, 0); J(L.ROOTS6).forEach(r => near(val([1, 6, 9, 2], r), 0)); near(val([1, 4, 3, 1], L.LONE), 0); near(L.LONE, F.LONE); near(L.LONE, -.32, .005); near(L.ROOTS6[0], -3.73, .005); near(L.ROOTS6[2], -.27, .005);
  for (const [a, b] of [J(L.PAIR), [F.RE, F.IM]]) { const mul = (u, v) => [u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0]], z = [a, b], z2 = mul(z, z), z3 = mul(z2, z); near(1 + 4 * z[0] + 3 * z2[0] + z3[0], 0); near(4 * z[1] + 3 * z2[1] + z3[1], 0); near(2 * a, -2.68, .005); }
  // (1 + x)^3 + x is the claw; both parts have only real zeros.
  ok.deepEqual(J(L.SPLIT), [1, 3, 3, 1]); ok.deepEqual(J(L.SPLIT).map((v, i) => v + (i === 1)), [1, 4, 3, 1]);
}
{
  // Every graph with up to five dots: no claw means only real zeros, and the piece formula holds for whole numbers x and y.
  let graphs = 0; for (let n = 1; n <= 5; n++) { const P = range(n).flatMap(j => range(j).map(i => [i, j])); for (let m = 0; m < 2 ** P.length; m++) { graphs++; const E = P.filter((_, t) => m >> t & 1), I = poly(range(n), E), D = diff(I); if (!claw(n, E)) { const [r, d] = real(I); ok.equal(r, d); I.forEach((v, k) => { if (k && k < I.length - 1) ok.ok(v * v >= I[k - 1] * I[k + 1]); }); }
    const H = []; for (let w = 1; w < 2 ** n; w++) { const V = range(n).filter(i => w >> i & 1), c = {[V[0]]: 0}, q = [V[0]]; let good = true; for (const a of q) for (const b of V) if (joined(E, a, b)) { if (!(b in c)) { c[b] = 1 - c[a]; q.push(b); } else if (c[b] === c[a]) good = false; } if (!good || q.length < V.length) continue; const p = V.filter(v => c[v]).length, rest = range(n).filter(v => !V.includes(v) && !V.some(u => joined(E, u, v))); H.push([p, V.length - p, poly(rest, E)]); if (!claw(n, E)) ok.ok(Math.abs(2 * p - V.length) <= 1 && (V.length % 2 === 1 || 2 * p === V.length)); }
    for (const [x, y] of [[2n, 3n], [-1n, 4n], [5n, -2n]]) { const left = x * at(D, x) * at(I, y) - y * at(I, x) * at(D, y), right = H.reduce((t, [p, r, R]) => t + BigInt(p - r) * (x ** BigInt(p) * y ** BigInt(r) - x ** BigInt(r) * y ** BigInt(p)) * at(R, x) * at(R, y), 0n); ok.equal(left, right); } } } ok.equal(graphs, 1099);
}
{
  const E = J(F.RING), free = l => E.every(([a, b]) => !(l.includes(a) && l.includes(b))); for (const l of [F.A, F.B, F.A2, F.B2]) ok.ok(free(J(l))); ok.deepEqual(J(F.PIECES), [[0, 1, 2], [5, 6]]); ok.deepEqual([...J(F.A2), ...J(F.B2)].sort(), [...J(F.A), ...J(F.B)].sort()); ok.deepEqual(J(F.trade(J(F.A2), J(F.B2), [5, 6])), [J(F.A), J(F.B)]); ok.equal(F.A.length, 3); ok.equal(F.B.length, 2);
  J(F.FOUR).forEach(x => near(1 + 4 * x + 3 * x * x, 0)); ok.deepEqual(plain(poly(range(4), [[0, 1], [1, 2], [2, 3]])), [1, 4, 3]); ok.ok(claw(5, J(F.TAIL))); ok.deepEqual(plain(poly(range(5), J(F.TAIL))), J(F.TAILS)); ok.deepEqual(real(poly(range(5), J(F.TAIL))), [3, 3]);
  // Pair polynomials: the line graph of every graph with five dots has no claw.
  const P = range(5).flatMap(j => range(j).map(i => [i, j])); for (let m = 1; m < 1024; m += 7) { const l = P.filter((_, t) => m >> t & 1), e = range(l.length).flatMap(j => range(j).filter(i => l[i].some(v => l[j].includes(v))).map(i => [i, j])); ok.ok(!claw(l.length, e)); const [r, d] = real(poly(range(l.length), e)); ok.equal(r, d); }
}
{
  // Lines of the small ladder that do not touch, and the three zeros of (1 + x)^3 + t x.
  const G = J(L.GRID), e = range(7).flatMap(j => range(j).filter(i => G[i].some(v => G[j].includes(v))).map(i => [i, j])), p = poly(range(7), e); ok.deepEqual(plain(p), J(L.PAIRC)); ok.deepEqual(J(L.PAIRC), [1, 7, 11, 3]); ok.equal(L.PAIRS.length, 22); ok.ok(!claw(7, e)); const [r, d] = real(p); ok.equal(r, d);
  const mul = (u, v) => [u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0]], cube = ([a, b], t) => { const u = [1 + a, b], v = mul(u, mul(u, u)); return Math.hypot(v[0] + t * a, v[1] + t * b); }; for (let k = 1; k <= 20; k++) L.threeZeros(k / 20).forEach((z, i) => { ok.ok(cube(z, k / 20) < 1e-9); ok.equal(z[1] !== 0, i > 0); });
  // The sum over the pieces, divided by xi minus its mirror image, compared with the left side.
  const side = (c, a, b) => { let I = [0, 0], D = [0, 0]; c.slice().reverse().forEach((v, i) => { const k = c.length - 1 - i; D = mul(D, [a, b]); D = [D[0] + I[0], D[1] + I[1]]; I = mul(I, [a, b]); I = [I[0] + v, I[1]]; }); return mul(mul([a, b], D), [I[0], -I[1]])[1] / b; };
  for (const a of [-3, -1.34, -.6, .2, .9]) for (const b of [.1, .7, 1.16, 2]) { near(F.SUM6(a, b), side([1, 6, 9, 2], a, b), 1e-7); near(F.SUMC(a, b), side([1, 4, 3, 1], a, b), 1e-7); ok.ok(F.SUM6(a, b) > 0); } near(F.SUMC(F.RE, F.IM), 0); ok.ok(F.SUMC(F.RE - .15, F.IM) < 0);
}
};
