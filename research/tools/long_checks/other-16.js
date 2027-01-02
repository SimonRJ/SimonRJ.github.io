// Other-16: Dedekind numbers from truth tables. A table fits when it never drops from a set to a bigger one; bigger n come from pairs of smaller tables.
module.exports = ({film, ok, J, S, sum}) => {
const span = n => Array.from({length: n}, (_, i) => i), P = film('other-16-problem'), same = (a, b) => ok.deepEqual(J(a), J(b));
// tables[n]: every rising function of n switches as one whole number with 2^n bits
const tables = [[0n, 1n]]; for (let n = 1; n <= 5; n++) { const b = BigInt(2 ** (n - 1)), t = tables[n - 1], out = []; t.forEach(lo => t.forEach(hi => { if ((lo & hi) === lo) out.push(lo | hi << b); })); tables.push(out); }
same(tables.map(t => String(t.length)), J(P.KNOWN).slice(0, 6));
// M(6): for all pairs f, g of four switches, count what lies below both and above both
{ const t = tables[4], id = new Map(t.map((f, i) => [f, i])), down = t.map(f => t.filter(g => (g & f) === g).length), up = t.map(f => t.filter(g => (g & f) === f).length); let n = 0; t.forEach(f => t.forEach(g => { n += down[id.get(f & g)] * up[id.get(f | g)]; })); ok.equal(String(n), P.KNOWN[6]); }
/* collections: turn each one into its table; all tables come out once */
const tab = (c, n) => J(c).reduce((t, p) => span(2 ** n).reduce((u, a) => (a & p) === p ? u | 1n << BigInt(a) : u, t), 0n), holds = (a, b) => a !== b && (a | b) === b, fine = c => J(c).every(a => J(c).every(b => !holds(a, b)));
[[P.TWO, 2], [P.THREE, 3]].forEach(([L, n]) => { ok.equal(L.length, tables[n].length); L.forEach(c => ok.ok(fine(c))); same([...new Set(J(L).map(c => String(tab(c, n))))].sort(), tables[n].map(String).sort()); }); ok.ok(fine([1, 2]) && !fine([1, 3])); ok.ok(P.free([1, 2]) && !P.free([1, 3]));
/* lamp */
same(J(P.TABLE), span(8).map(a => (a & 3) === 3 || (a & 4) ? 1 : 0)); ok.ok(fine(P.LAMP)); same(P.LAMP, span(8).filter(a => P.TABLE[a] && span(3).every(i => !(a >> i & 1) || !P.TABLE[a ^ 1 << i])));
/* pairs of lamps */
ok.equal(sum(J(P.PAIRS).flat()), 20); J(P.TWO).forEach((a, i) => J(P.TWO).forEach((b, j) => { const f = tab(a, 2), g = tab(b, 2); ok.equal(P.PAIRS[i][j], (f | g) === g ? 1 : 0); }));
/* divisors: use the exponents of the primes; gcd takes the smaller one, lcm the larger one */
const close = L => { const p = [2, 3, 5, 7, 11, 13], v = L.map(n => p.map(q => { let e = 0; while (n % q === 0) { n /= q; e++; } return e; }).concat(n)), key = x => x.join(), all = new Map(v.map(x => [key(x), x])); v.forEach(x => ok.equal(x[6], 1)); for (let more = 1; more;) { more = 0; const l = [...all.values()]; l.forEach(x => l.forEach(y => [Math.min, Math.max].forEach(f => { const z = x.map((e, i) => f(e, y[i])); if (!all.has(key(z))) { all.set(key(z), z); more = 1; } }))); } return [...all.values()].map(x => p.reduce((n, q, i) => n * q ** x[i], 1)).sort((a, b) => a - b); };
same(close([6, 10]), [2, 6, 10, 30]); same(P.FROM2, [2, 6, 10, 30]); same(P.FROM3, close([42, 110, 195])); same(P.TRIO, [42, 110, 195]); ok.equal(P.FROM3.length, tables[3].length - 2);
/* the middle layer, the digits, the rest */
const bits = a => span(4).filter(i => a >> i & 1).length; same(P.MIDDLE, span(16).filter(a => bits(a) === 2)); ok.equal(P.MIDDLE.length, 6); span(64).forEach(m => ok.ok(fine(J(P.MIDDLE).filter((_, i) => m >> i & 1)))); ok.equal(P.INMIDDLE, 64); let c = 1; for (let i = 1; i <= 5; i++) c = c * (11 - i) / i; ok.equal(c, P.CHOOSE); ok.equal(P.LOWEST.length, 76); ok.equal(BigInt(P.LOWEST), 1n << 252n);
same(J(P.DIGITS), [1, 1, 1, 2, 3, 4, 7, 13, 23, 42, 79]); ok.equal((BigInt(Math.round(P.GUESS * 1e5)) * 10n ** 73n).toString().length, 79); ok.ok(BigInt(893345) * 10n ** 73n > 1n << 252n); same(P.REST, [106, 210]); ok.equal(210 % 10, 0); ok.equal(106 % 10, 6); ok.equal(79 - 4 - 1, 74);
// every known value lies above its own middle layer
J(P.KNOWN).forEach((v, n) => { let m = 1n; for (let i = 1n; i <= BigInt(n >> 1); i++) m = m * (BigInt(n) - i + 1n) / i; ok.ok(BigInt(v) >= 1n << m); });
/* two steps at once, from one switch to three; and the sizes of the squares shown */
same(P.DOUBLE, [[3, 2, 1], [2, 4, 2], [1, 2, 3]]); ok.equal(sum(J(P.DOUBLE).flat()), 20); { const t = tables[1]; t.forEach((f, i) => t.forEach((g, j) => ok.equal(P.DOUBLE[i][j], t.filter(e => (e & f & g) === e).length * t.filter(e => (e & (f | g)) === (f | g)).length))); } same([4, 6, 8].map(n => String(BigInt(P.KNOWN[n]) ** 2n).length), [5, 14, 46]);
};
