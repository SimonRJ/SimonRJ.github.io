"""Numbers quoted on the Other-04 page and video.
1. Constants: alpha = pi/sqrt6, theta = 1-exp(-16 alpha/25), 1-1/e, gamma for Theorem A,
   the obstruction threshold 129 alpha/200, and the length constant sqrt(gamma/alpha).
2. P(f1 >= j) = p(n-j)/p(n) exactly for a uniform partition of n (brute force, n <= 30),
   and p(n - ceil(x s))/p(n) -> exp(-x), s = sqrt(n)/alpha (exact p(n) up to n = 40000).
3. Fraction of partitions of n with fewer than g*s ones, for the video's bar."""
from math import pi, sqrt, exp, ceil, log
alpha = pi / sqrt(6)
print("alpha =", alpha)
gA = 16 * alpha / 25
print("Theorem A gamma = 16 alpha/25 =", gA, " -> theta = 1-exp(-gamma) =", 1 - exp(-gA))
print("1 - 1/e =", 1 - exp(-1))
print("obstruction: 129 alpha/200 =", 129 * alpha / 200, "(paper's formal example gamma = 9/10)")
for g in (0.5, gA, 0.9, 0.99):
    print(f"gamma={g:.4f}: limit 1-e^-gamma = {1-exp(-g):.6f}, length constant sqrt(gamma/alpha) = {sqrt(g/alpha):.6f}")
print("sqrt(gA/alpha) =", sqrt(gA / alpha), "(should be 4/5)")

N = 40000
p = [0] * (N + 1); p[0] = 1
for n in range(1, N + 1):
    s, k = 0, 1
    while True:
        g1 = k * (3 * k - 1) // 2
        if g1 > n: break
        sg = 1 if k % 2 else -1
        s += sg * p[n - g1]
        g2 = k * (3 * k + 1) // 2
        if g2 <= n: s += sg * p[n - g2]
        k += 1
    p[n] = s
assert p[100] == 190569292 and p[200] == 3972999029388

def parts(n, mx=None):
    if mx is None: mx = n
    if n == 0: yield (); return
    for k in range(min(n, mx), 0, -1):
        for q in parts(n - k, k): yield (k,) + q
for n in (10, 20, 30):
    ps = list(parts(n)); assert len(ps) == p[n]
    for j in range(0, n + 1):
        cnt = sum(1 for q in ps if q.count(1) >= j)
        assert cnt == p[n - j], (n, j)
print("P(f1 >= j) = p(n-j)/p(n): exact for n = 10, 20, 30 and every j")

for n in (100, 1000, 10000, 40000):
    s = sqrt(n) / alpha
    row = []
    for x in (0.5, gA, 1.0):
        j = ceil(x * s)
        row.append(f"x={x:.3f}: {p[n-j]/p[n]:.4f} vs e^-x {exp(-x):.4f}")
    print(f"n={n}: s={s:.2f}; " + "; ".join(row))

# share of partitions of n whose number of ones is below gamma*s (= 1 - P(f1 >= ceil(gamma s)))
for n in (1000, 10000, 40000):
    s = sqrt(n) / alpha
    for g in (gA, 0.999):
        j = ceil(g * s)
        print(f"n={n}, gamma={g:.3f}: share with fewer than gamma*s ones = {1 - p[n-j]/p[n]:.4f}  (limit {1-exp(-g):.4f})")
