// OPAC-020: the small table, the average of traces, the hook rule and the statement on two-letter blocks.
module.exports = ({film, ok, S: J, sum, parts}) => {
const P = film('opac-020-problem'), Q = film('opac-020-partial'), span = n => [...Array(n).keys()];
const perms = n => n ? perms(n - 1).flatMap(p => span(n).map(i => [...p.slice(0, i), n - 1, ...p.slice(i)])) : [[]];
const type = p => { const seen = new Set(), t = []; p.forEach((_, i) => { let k = 0, j = i; while (!seen.has(j)) { seen.add(j); j = p[j]; k++; } if (k) t.push(k); }); return t; };
const S3 = perms(3), T = S3.map(type), T0 = (n, c) => ok.ok(c, n), sgn = c => c.reduce((a, k) => a * (k % 2 ? 1 : -1), 1), fix = c => c.filter(k => k === 1).length;
const CHI = [() => 1, c => fix(c) - 1, sgn];
// Semistandard tableaux give each family honestly: a permutation's trace is found from power sums of its eigenvalues.
const chi = (mu, c) => { const n = sum(c); if (!n) return 1; const k = c[0], b = mu.map((m, i) => m + mu.length - 1 - i); let r = 0; b.forEach((v, i) => { const w = v - k; if (w < 0 || b.includes(w)) return; const h = b.filter(x => x > w && x < v).length, nb = b.map((x, j) => j === i ? w : x).sort((p, q) => q - p); r += (h % 2 ? -1 : 1) * chi(nb.map((x, j) => x - (nb.length - 1 - j)), c.slice(1)); }); return r; };
const fact = n => n ? n * fact(n - 1) : 1, z = c => { const m = {}; c.forEach(k => m[k] = (m[k] || 0) + 1); return Object.entries(m).reduce((a, [k, e]) => a * k ** e * fact(e), 1); };
const p = (k, c) => sum(c.map(d => k % d ? 0 : d)), trace = (l, c) => Math.round(sum(parts(sum(l)).map(r => chi(l, r) / z(r) * r.reduce((a, k) => a * p(k, c), 1))));
T0('table for three letters', P.ROWS.length === 6 && P.ROWS.every(([l, d, v]) => d === trace(l, [1, 1, 1]) && CHI.every((f, j) => v[j] === sum(T.map(c => trace(l, c) * f(c))) / 6) && d === v[0] + 2 * v[1] + v[2]));
const M2 = [[2, 0, 0], [0, 2, 0], [0, 0, 2], [1, 1, 0], [0, 1, 1], [1, 0, 1]], stays = s => M2.filter(m => s.every((j, i) => m[i] === m[j])).length;
T0('six products: 6, 2, 0 stay', [[0, 1, 2], [1, 0, 2], [1, 2, 0]].every((s, i) => stays(s) === [6, 2, 0][i] && P.traces[i] === [6, 2, 0][i]));
// The hook rule against characters for all shapes with up to 5 boxes.
const mark = r => { const e = r.at(-1), i = r.indexOf(e); return e % 2 ? r.length - 1 : i && r[i - 1] === e - 1 ? i - 1 : i; };
const count = (mu, bars, w) => { const cells = mu.flatMap((r, i) => span(r).map(j => [i, j])), F = mu.map(r => Array(r)); let n = 0; const f = (q, b, v) => { if (b > bars || v > w) return; if (q === cells.length) { n += b === bars && v === w && F.at(-1)[mark(F.at(-1))] % 2; return; } const [i, j] = cells[q]; for (let x = 0; x < 2 * w + 2; x++) { const l = j ? F[i][j - 1] : -1, u = i ? F[i - 1][j] : -1; if (x < l || x < u || x === l && x % 2 || x === u && x % 2 === 0) continue; F[i][j] = x; f(q + 1, b + x % 2, v + (x >> 1)); } }; f(0, 0, 0); return n; };
let good = 0, bad = 0; for (const n of [2, 3, 4, 5]) for (const mu of parts(n)) for (const k of [0, 1, 2, 3]) for (const l of [0, 1, 2]) { const h = [k + 1, ...Array(l).fill(1)], r = Math.round(sum(parts(n).map(c => trace(h, c) * chi(mu, c) / z(c)))); r === count(mu, l + 1, k) ? good++ : bad++; }
T0('hook rule in ' + good + ' cases', bad === 0 && good > 150);
T0('fillings shown', Q.ALL.every((row, a) => row.every((L, b) => L.length === count(Q.MU[b], Q.HOOKS[a][1] + 1, Q.HOOKS[a][0]))) && J(Q.ALL.map(r => r.map(L => L.length))) === '[[2,2,0],[3,3,1],[1,3,1]]');
T0('marked boxes', J(Q.ROWS.map(([r]) => mark(r))) === J(Q.ROWS.map(r => r[1])) && J(Q.ROWS.map(([r, i]) => r[i] % 2)) !== '[1,1,1]');
// Blocks of degree 2 with at most three columns: s_mu[h_2] holds each such shape 0 or 1 times, and the columns are the sums of two rows.
let blocks = 0, wrong = 0; for (const n of [1, 2, 3, 4]) for (const mu of parts(n)) for (const lam of parts(2 * n).filter(l => l[0] <= 3)) { const val = sum(parts(n).map(c => chi(mu, c) / z(c) * inner(lam, c))); const m = [0, 1, 2].map(i => mu[i] || 0), cols = [m[0] + m[1], m[0] + m[2], m[1] + m[2]], lc = [0, 1, 2].map(j => lam.filter(r => r > j).length); blocks++; if (Math.round(val) !== +(mu.length < 4 && J(cols) === J(lc))) wrong++; }
// <s_lam, product over c of (p_k^2 + p_2k)/2>
function inner(lam, c) { let t = [[[], 1]]; for (const k of c) t = t.flatMap(([r, v]) => [[[...r, k, k], v / 2], [[...r, 2 * k], v / 2]]); return sum(t.map(([r, v]) => v * chi(lam, r.slice().sort((a, b) => b - a)))); }
T0('two-letter blocks: 0 or 1 in ' + blocks + ' cases', wrong === 0 && J(Q.COMP) === '[[2,1,0],[3,2,1]]');
// The long sum for five letters, and the still pieces of degree d in three letters.
T0('five letters', (() => { const L = parts(5).map(c => [c, fact(5) / z(c) * trace(P.BIG.l, c) * chi(P.BIG.m, c)]), o = new Map(L.map(([c, v]) => [J(c), v])); return P.BIG.terms.length === L.length && P.BIG.terms.every(([c, v]) => Math.round(o.get(J(c))) === v) && sum(L.map(v => v[1])) / 120 === P.BIG.value && L.some(v => v[1] < 0); })());
T0('still pieces', P.STILL.every(([d, v]) => v === Math.round(sum(parts(3).map(c => trace([d], c) / z(c)))) && v === parts(d).filter(q => q.length < 4).length));
// The change of colour: blue marks with b red numbers and weight w match red marks with b + 1 red numbers and weight w - 1. All fillings count the two hooks.
const every = (mu, bars, w) => { const cells = mu.flatMap((r, i) => span(r).map(j => [i, j])), F = mu.map(r => Array(r)), out = []; const f = (q, b, v) => { if (b > bars || v > w) return; if (q === cells.length) { if (b === bars && v === w) out.push(F.map(r => [...r])); return; } const [i, j] = cells[q]; for (let x = 0; x < 2 * w + 2; x++) { const l = j ? F[i][j - 1] : -1, u = i ? F[i - 1][j] : -1; if (x < l || x < u || x === l && x % 2 || x === u && x % 2 === 0) continue; F[i][j] = x; f(q + 1, b + x % 2, v + (x >> 1)); } }; f(0, 0, 0); return out; }, isRed = F => F.at(-1)[mark(F.at(-1))] % 2 === 1, flip = F => { const R = F.map(r => [...r]), r = R.at(-1), i = mark(r); r[i] += r[i] % 2 ? 1 : -1; return R; };
let moved = 0; for (const n of [1, 2, 3, 4, 5]) for (const mu of parts(n)) for (const b of [1, 2, 3]) for (const w of [0, 1, 2, 3, 4]) { const A = every(mu, b, w).filter(F => !isRed(F)), B = w ? every(mu, b + 1, w - 1).filter(isRed) : []; ok.deepEqual(A.map(F => J(flip(F))).sort(), B.map(F => J(F)).sort(), 'colour change'); A.forEach(F => { ok.equal(J(flip(flip(F))), J(F)); ok.equal(mark(flip(F).at(-1)), mark(F.at(-1))); }); moved += A.length; } ok.ok(moved > 400);
T0('the fillings shown change colour', J(Q.ONE) === J(every([2, 1], 1, 2)) && Q.TOG.length > 0 && Q.TOG.every(([A, B]) => !isRed(A) && isRed(B) && J(flip(A)) === J(B)));
T0('the shape 4,2', Q.LAST.every(([m, v]) => v === Math.round(sum(parts(3).map(c => trace([4, 2], c) * chi(m, c) / z(c))))) && Math.round(trace([4, 2], [1, 1, 1])) === 27 && Math.round(3 * trace([4, 2], [2, 1])) === 9);
};
