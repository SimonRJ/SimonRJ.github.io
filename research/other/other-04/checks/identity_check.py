"""Check identity (2) of Watts's OPAC-038 preprint (Zenodo 25224583), Section 1:
   D * chi^lambda(mu) = f1*A - B,
for rows lambda = (H_0^{N_0},...,H_L^{N_L},1) with H_0>...>H_L>1 and columns mu with f1>=1,
where A = CT F, B = CT(Q F) as defined in (1). chi is computed independently by the
Murnaghan-Nakayama rule. Exhaustive for all such rows with n <= NMAX."""
import sys
from functools import lru_cache
from itertools import combinations
from math import factorial
from collections import defaultdict

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 12

def partitions(n, mx=None):
    if mx is None: mx = n
    if n == 0: yield (); return
    for k in range(min(n, mx), 0, -1):
        for p in partitions(n - k, k): yield (k,) + p

@lru_cache(maxsize=None)
def chi(lam, mu):
    # Murnaghan-Nakayama via beta-sets: remove a rim hook of length mu[0]
    if not mu: return 1 if not lam else 0
    k, rest = mu[0], mu[1:]
    m = len(lam)
    beta = [lam[i] + (m - 1 - i) for i in range(m)]
    bs = set(beta); tot = 0
    for b in beta:
        c = b - k
        if c >= 0 and c not in bs:
            sign = (-1) ** sum(1 for x in beta if c < x < b)
            nb = sorted([x for x in beta if x != b] + [c], reverse=True)
            new = tuple(x for x in (nb[i] - (m - 1 - i) for i in range(m)) if x > 0)
            tot += sign * chi(new, rest)
    return tot

def mul(P, Q):
    R = defaultdict(int)
    for a, x in P.items():
        for b, y in Q.items():
            R[tuple(i + j for i, j in zip(a, b))] += x * y
    return {e: c for e, c in R.items() if c}

def AB(blocks, mu):
    # blocks: list of (H_l, N_l); mu: partition with f1>=1
    h = [H for H, N in blocks for _ in range(N)]
    lab = [l for l, (H, N) in enumerate(blocks) for _ in range(N)]
    r = len(h)
    unit = lambda e: {tuple(e): 1}
    def mono(i, k):
        e = [0] * r; e[i] = k; return e
    F = unit([-x for x in h])
    f = defaultdict(int)
    for p in mu: f[p] += 1
    f1 = f[1]
    b = dict(f); b[1] -= 1
    for k, bk in b.items():
        if bk > 0:
            Sk = {tuple(mono(i, k)): 1 for i in range(r)}
            for _ in range(bk): F = mul(F, Sk)
    for i in range(r):
        for j in range(i + 1, r):
            fwd = {tuple([0]*r): 1, tuple(mono(j,1)[t]-mono(i,1)[t] for t in range(r)): -1}
            F = mul(F, fwd)
            if lab[i] == lab[j]:
                bwd = {tuple([0]*r): 1, tuple(mono(i,1)[t]-mono(j,1)[t] for t in range(r)): -1}
                F = mul(F, bwd)
    zero = tuple([0] * r)
    A = F.get(zero, 0)
    S1 = {tuple(mono(i, 1)): 1 for i in range(r)}
    Sm1 = {tuple(mono(i, -1)): 1 for i in range(r)}
    QF = mul(mul(F, S1), Sm1)
    B = QF.get(zero, 0)
    return f1, A, B

def block_rows(n):
    # rows (H_0^{N_0},...,H_L^{N_L},1), H_0>...>H_L>=2
    for p in partitions(n - 1):
        if p and p[-1] >= 2:
            blocks = []
            for x in p:
                if blocks and blocks[-1][0] == x: blocks[-1][1] += 1
                else: blocks.append([x, 1])
            yield [tuple(t) for t in blocks], p + (1,)

checked = 0; bad = 0
for n in range(3, NMAX + 1):
    for blocks, lam in block_rows(n):
        D = 1
        for H, N in blocks: D *= factorial(N)
        for mu in partitions(n):
            if 1 not in mu: continue
            f1, A, B = AB(blocks, mu)
            lhs = D * chi(lam, mu)
            checked += 1
            if lhs != f1 * A - B:
                bad += 1; print("MISMATCH", lam, mu, lhs, f1, A, B)
print(f"identity (2) checked on {checked} (row, column) pairs for 3 <= n <= {NMAX}: {bad} mismatches")
