// OPAC-038: character values by beta numbers, the counts of minus signs, the hook row, the share of ones and the constant.
module.exports = ({film, ok, J, sum, parts}) => {
const P = film('opac-038-problem'), S = film('opac-038-solution'), span = n => Array.from({length: n}, (_, i) => i), memo = new Map();
const chi = (beta, mu) => { if (!mu.length) return 1; const key = beta + '|' + mu; if (memo.has(key)) return memo.get(key); const [k, ...rest] = mu; let t = 0; for (const b of beta) if (b >= k && !beta.includes(b - k)) t += (-1) ** beta.filter(x => x > b - k && x < b).length * chi(beta.map(x => x === b ? b - k : x).sort((x, y) => y - x), rest); memo.set(key, t); return t; }, ch = (l, m) => chi(l.map((v, i) => v + l.length - 1 - i), m);
const T = n => parts(n).map(l => parts(n).reverse().map(m => ch(l, m))); ok.deepEqual(J(P.T3), T(3)); ok.deepEqual(J(P.TABLE), T(7)); ok.deepEqual(J(P.MINUS), T(7).map(r => r.filter(v => v < 0).length)); ok.equal(Math.max(...P.MINUS), 7); ok.equal(P.MINUS[14], 7);
for (const n of span(11).slice(2)) { memo.clear(); const L = parts(n), c = L.map(l => L.filter(m => ch(l, m) < 0).length); ok.equal(Math.max(...c), c.at(-1)); }
const strict = n => parts(n).filter(p => new Set(p).size === p.length && p.every(v => v % 2)).length; for (const [n, p, m] of P.COUNT) { ok.equal(p, parts(n).length); ok.equal(m, parts(n).filter(x => ch(Array(n).fill(1), x) < 0).length); ok.equal(m, (p - strict(n)) / 2); ok.ok(2 * m <= p); }
ok.deepEqual(J(P.EX.ways).map(w => w.reduce((a, s) => a * s.sign, 1)), [1, -1, -1]); ok.equal(ch([4, 3], [3, 2, 2]), -1); ok.deepEqual([ch([2, 1], [1, 1, 1]), ch([2, 1], [2, 1]), ch([2, 1], [3])], [2, 0, -1]);
const p = [1n, ...Array(4000).fill(0n)]; for (let k = 1; k <= 4000; k++) for (let i = k; i <= 4000; i++) p[i] += p[i - k]; ok.equal(p[100], 190569292n); const share = (a, b) => Number(a * 10n ** 12n / b) / 1e12;
ok.equal(S.HOOK.length, 11); for (const [l, f, v] of S.HOOK) { ok.equal(v, ch([5, 1], J(l))); ok.equal(v, f - 1); ok.equal(sum(J(l)), 6); }
S.ONES.forEach((v, j) => ok.ok(Math.abs(v - share(p[1000 - j] - p[999 - j], p[1000])) < 1e-9)); ok.equal(S.STOP, Math.round(.64 * Math.sqrt(1000))); for (const [n, v] of S.BIGS) { const k = Math.round(.64 * Math.sqrt(n)); ok.ok(Math.abs(v - share(p[n - 1] - p[n - k - 1], p[n])) < 1e-6); } ok.ok(S.BIGS[1][1] > .5 && Math.round(100 * S.BIGS[1][1]) === 53);
ok.ok(S.THETA > .5599345843 && S.THETA < .5599345845); ok.ok(Math.abs(1 - 1 / Math.E - .632) < .001); ok.equal(Math.round(.8 * 1e12 ** .25), 800);
};
