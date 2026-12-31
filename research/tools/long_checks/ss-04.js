// SS-04: every hat laid down again from the rules in simons-six/experiments, and the steps around the circle.
const fs = require('fs');
module.exports = ({film, ok, J, mod}) => {
const P = film('ss-04-problem'), data = JSON.parse(fs.readFileSync('simons-six/experiments/hats.json', 'utf8')), base = [[0, 0, 0], [0, 0, 1], [0, 0, 4], [0, 0, 5], [1, -1, 1], [1, -1, 2], [1, 0, 3], [1, 0, 4]]; ok.deepEqual(J(P.HAT), base);
const lay = (n, ids) => { const used = new Set(); for (const id of ids) { const m = Math.floor(id / (6 * n * n)), r = Math.floor(id / (n * n)) % 6, a = Math.floor(id / n) % n, b = id % n; for (let [i, j, k] of base) { if (m) [i, j, k] = [i, -i - j, -k]; for (let t = 0; t < r; t++) [i, j, k] = [-j, i + j, k + 1]; const key = [mod(i + a, n), mod(j + b, n), mod(k, 6)].join(); ok.ok(!used.has(key), 'overlap'); used.add(key); } } return used.size; };
for (const n of [4, 6, 8]) { ok.deepEqual(J(P.PACK)[n], data[n]); const u = lay(n, data[n]); ok.deepEqual(J(P.NUM)[n], [data[n].length, u, 6 * n * n - u]); } ok.equal(lay(12, data[12]), 848);
for (const [n, k, h, e] of P.KNOWN) { ok.equal(k, 6 * n * n); ok.equal(h, data[n].length); ok.equal(e, k - 8 * h); } for (let n = 2; n < 60; n += 2) ok.equal(6 * n * n % 8, 0);
const F = [1, 1]; while (F.length < 12) F.push(F.at(-1) + F.at(-2)); ok.deepEqual(J(P.SIDES), F.slice(1, 7).map(v => 4 * v)); ok.deepEqual(P.NEAR.map(x => x[0]), F.slice(2, 8)); const g = 2 / (1 + Math.sqrt(5)), dist = n => Math.abs(n * g - Math.round(n * g)); P.NEAR.forEach(([n, d], i) => { ok.ok(Math.abs(Math.abs(d) - dist(n)) < 1e-12); for (let m = 1; m < n; m++) ok.ok(dist(m) > dist(n)); });
// The round patch without a gap: no two hats overlap, and every kite of every hexagon within seven steps is covered.
const far = (i, j) => Math.max(Math.abs(i), Math.abs(j), Math.abs(i + j)), got = new Set(); for (const v of P.PATCH) { const w = Math.floor(v / 1681), a = Math.floor(v / 41) % 41 - 20, b = v % 41 - 20; for (let [i, j, k] of base) { if (w >= 6) [i, j, k] = [i, -i - j, -k]; for (let t = 0; t < w % 6; t++) [i, j, k] = [-j, i + j, k + 1]; const key = [i + a, j + b, mod(k, 6)].join(); ok.ok(!got.has(key), 'patch overlap'); got.add(key); } }
for (let i = -P.R; i <= P.R; i++) for (let j = -P.R; j <= P.R; j++) if (far(i, j) <= P.R) for (let k = 0; k < 6; k++) ok.ok(got.has([i, j, k].join()), 'gap in the patch'); ok.equal(P.SAME, P.PATCH.length); ok.deepEqual(J(P.SETS).map(x => x[2]), [20426, 6, 2, 1]);
ok.ok(/26/.test(fs.readFileSync('simons-six/experiments/results/hat_search.txt', 'utf8')));
};
