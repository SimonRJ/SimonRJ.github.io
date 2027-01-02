// Other-08: distances in exact whole numbers instead of decimals; lonely times found from the ends of blocked stretches; the four-runner proof repeated.
module.exports = ({film, ok, J, S, sum}) => {
const span = n => Array.from({length: n}, (_, i) => i), P = film('other-08-problem'), T = film('other-08-partial'), same = (a, b) => ok.deepEqual(J(a), J(b)), near = (a, b, e = 1e-9) => ok.ok(Math.abs(a - b) <= e * Math.max(1, Math.abs(b)), a + ' ' + b), gcd = (a, b) => { while (b) [a, b] = [b, a % b]; return Math.abs(a); };
// distance of the fraction a/b to the nearest whole number, times b
const off = (a, b) => { a = Math.abs(a) % b; return a * 2 > b ? b - a : a; }, clear = (v, a, b, k) => v.every(w => off(w * a, b) * k >= b);
// all moments at which a blocked stretch of |v|/k begins or ends: the only candidates for first and last lonely times
const ends = (v, k) => { const D = v.reduce((l, w) => l * w / gcd(l, w), 1) * k, set = new Set(); v.forEach(w => { const unit = D / (w * k); for (let q = 0; q <= w; q++) [q * k - 1, q * k + 1].forEach(e => { const a = e * unit; if (a >= 0 && a <= D) set.add(a); }); }); return [[...set].sort((a, b) => a - b), D]; };
const free = (v, k) => { const [E, D] = ends(v, k), out = []; E.forEach((a, i) => { if (!clear(v, a, D, k)) return; const l = out[out.length - 1], mid = i && clear(v, E[i - 1] + a, 2 * D, k); if (l && mid && l[1] === E[i - 1] / D) l[1] = a / D; else out.push([a / D, a / D]); }); return out; };
const rel = (v, i) => v.filter((_, j) => j !== i).map(w => Math.abs(w - v[i]));
/* 1, 2, 4 laps a minute */
const three = J(P.THREE); same(J(P.ALONE).map(([i, t]) => [three[i], Math.round(60 * t)]), [[4, 10], [2, 20], [1, 30]]); J(P.FREE3).forEach((f, i) => { const g = free(rel(three, i), 3); ok.equal(f.length, g.length); f.forEach(([a, b], j) => { ok.ok(Math.abs(a - g[j][0]) < 1e-3 && Math.abs(b - g[j][1]) < 1e-3); }); }); ok.ok(clear(rel(three, 2), 1, 6, 3)); ok.ok(clear(rel(three, 1), 1, 3, 3)); ok.ok(clear(rel(three, 0), 1, 2, 3)); near(free(rel(three, 2), 3)[0][0], 1 / 6); near(free(rel(three, 1), 3)[0][0], 1 / 3);
for (let a = 0; a <= 1200; a++) ok.ok(![0, 1, 2].every(i => clear(rel(three, i), a, 1200, 3)));
// speeds 0 to k−1: exactly 1/k
const top = v => { let best = [0, 1]; const T = new Set(); v.forEach(a => v.forEach(b => { T.add(a + b); if (a !== b) T.add(Math.abs(a - b)); })); T.forEach(d => { for (let q = 1; q < d; q++) { const m = Math.min(...v.map(w => off(w * q, d))); if (m * best[1] > best[0] * d) best = [m, d]; } }); return best[0] / best[1]; };
for (let k = 2; k <= 9; k++) near(top(span(k - 1).map(i => i + 1)), 1 / k); same(P.FOUR, [0, 1, 2, 3]); J(P.BEST).forEach(([v, b]) => { near(top(v), b); ok.ok(b >= .25 - 1e-12); }); ok.equal(J(P.BEST).filter(([, b]) => b < .2501).length, 1); J(P.TIGHT).forEach(v => near(top(v), 1 / (v.length + 1)));
{ const ten = J(P.TEN), [i, t] = J(P.TENMOMENT); ok.equal(ten.length, 10); ok.equal(new Set(ten).size, 10); ok.ok(clear(rel(ten, i), Math.round(100 * t), 100, 10)); for (let a = 1; a < 100; a++) ok.ok(!clear(rel(ten, i), a, 1000, 10)); }
{ const v = J(P.REL); same(free(v, 5).map(([a, b]) => { near(a, b); return Math.round(5 * a); }), [1, 2, 3, 4]); same(J(P.LEFT).map(t => Math.round(5 * t)), [1, 2, 3, 4]); J(P.BUSY).forEach(b => near(sum(b.map(([x, y]) => y - x)), 2 / 5)); }
// the ray with directions 1 and 2 meets the boxes [i+1/3, i+2/3] only in corners
{ let hits = 0; for (let a = 0; a <= 1800; a++) { const x = a % 1200, y = 2 * a % 1200, inX = x >= 400 && x <= 800, inY = y >= 400 && y <= 800; if (inX && inY) { hits++; ok.ok((x === 400 || x === 800) && (y === 400 || y === 800)); } } ok.equal(hits, 3); }
/* the limits, with whole numbers of any length */
const limit = n => [BigInt(n * (n + 1) / 2) ** BigInt((n - 1) * n), BigInt(n) ** BigInt(n)], digits = n => { const [a, b] = limit(n); return String((a + b - 1n) / b).length; };
J(P.WIDTH).forEach(([k, d]) => ok.equal(digits(k - 1), d)); ok.equal(Number(limit(3)[0] / limit(3)[1]), 1728); ok.equal(T.LIMIT, 1728); same(J(T.DIGITS).map(([k, a]) => [k, a]), [14, 15].map(k => [k, digits(k - 1)])); same(J(T.DIGITS).map(d => d[2]), [341.031991, 414.7794].map(x => Math.ceil(x / Math.log(10))));
/* four runners, start to finish */
ok.equal(J(T.FORCED)[0], 12); ok.ok(J(T.FORCED).reduce((a, b) => a * b) === 4620 && 4620 > T.LIMIT); [2, 3, 4].forEach(d => span(d).slice(1).forEach(r => ok.ok(off(r, d) * 4 >= d)));
const lists = (p, m) => { const N = p * m, unit = span(Math.floor(N / 2) + 1).filter(r => r % p), out = []; unit.forEach((a, i) => unit.slice(i).forEach((b, j) => unit.slice(i + j).forEach(c => out.push([a, b, c])))); return out; }, verdict = (v, p, m) => { const N = p * m; for (let t = 1; t < N; t++) if (clear(v, t, N, 4)) return 'time'; return v.some((_, i) => { const [x, y] = v.filter((_, j) => j !== i); return gcd(gcd(x, y), m) > 1; }) ? 'shared' : 'bad'; };
{ const L = lists(5, 8), V = L.map(v => verdict(v, 5, 8)); ok.equal(L.length, 816); same(V, T.ALL); ok.equal(V.filter(x => x === 'time').length, T.TIME); ok.equal(V.filter(x => x === 'shared').length, T.SHARED); ok.equal(T.TIME + T.SHARED, 816); ok.ok(L.every((v, i) => V[i] === 'time' || v.filter(w => w % 2 === 0).length >= 2)); }
[7, 11].forEach(p => ok.ok(lists(p, 4).every(v => verdict(v, p, 4) !== 'bad')));
J(T.SMALL).forEach(([v, r]) => { same(r, [1, 2].map(a => Math.min(...v.map(w => off(w * a, 5))))); ok.equal(r.some(q => 4 * q >= 5), v[0] === v[2]); }); ok.ok(clear(J(T.EXAMPLE), T.WHEN, 40, 4)); for (let a = 1; a < T.WHEN; a++) ok.ok(!clear(J(T.EXAMPLE), a, 40, 4));
{ const v = J(T.PAIR); near(T.T0, 1 / 24); ok.ok(clear(v.slice(0, 2), 1, 24, 3)); ok.ok(!clear(v, 1, 24, 4)); ok.ok(clear(v, 13, 24, 4)); }
// every list of three speeds up to 40 has a lonely time, as the proof says
for (let a = 1; a <= 24; a++) for (let b = a + 1; b <= 32; b++) for (let c = b + 1; c <= 40; c++) { const v = [a, b, c]; if (gcd(gcd(a, b), c) === 1) { let good = false; for (const x of v) { for (let q = 0; q <= x && !good; q++) for (const e of [4 * q - 1, 4 * q + 1]) if (e > 0 && clear(v, e, 4 * x, 4)) { good = true; break; } if (good) break; } ok.ok(good, S(v)); } }
/* 14 and 15 runners: the two lists that resist reach exactly 1/14; enough primes lie below the largest one used */
J(T.RESIST).forEach(v => { ok.equal(v.length, 13); near(top(v), 1 / 14); }); J(T.MORE).forEach(([, n, m]) => { const q = span(m + 1).filter(x => x > 1 && span(Math.floor(Math.sqrt(x)) + 1).slice(2).every(d => x % d)); ok.equal(q[q.length - 1], m); ok.ok(q.length >= n); });
/* eight runners */
{ const prime = n => { for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return n > 1; }, L = span(164).filter(n => n >= 31 && prime(n) && n !== 41); same(T.PRIMES, L); ok.equal(L.length, 27); const f = L.reduce((a, p) => a * BigInt(p), 840n), [a, b] = limit(7); ok.ok(f * b > a); ok.equal(String(f).length, 56); ok.equal(String(a / b).length, 55); ok.ok(String(f).startsWith('182')); near(T.EIGHT.limit, 54 + Math.log10(Number(a / b / 10n ** 40n) / 1e14), 1e-6); ok.equal([2, 3, 4, 5, 6, 7, 8].reduce((l, d) => l * d / gcd(l, d)), 840); }
};
