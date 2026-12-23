# Independent check of rowfrac.cpp for small n: characters from the Frobenius formula
# chi^lambda(mu) = [x^(lambda+delta)] a_delta(x) * p_mu(x), with l = n variables.
import sys, itertools
from collections import defaultdict
def partitions(n, m=None):
    if m is None: m = n
    if n == 0: yield (); return
    for k in range(min(n, m), 0, -1):
        for r in partitions(n-k, k): yield (k,) + r
def mul(A, B):
    C = defaultdict(int)
    for a, x in A.items():
        for b, y in B.items():
            C[tuple(i+j for i, j in zip(a, b))] += x*y
    return {k: v for k, v in C.items() if v}
def show(p):
    out=[]; i=0
    while i < len(p):
        j=i
        while j < len(p) and p[j]==p[i]: j+=1
        out.append(str(p[i]) + (f"^{j-i}" if j-i>1 else "")); i=j
    return " ".join(out)
def table(n):
    l = n
    # a_delta = sum over permutations sign * x^(sigma(delta))
    delta = list(range(l-1, -1, -1))
    ad = {}
    for perm in itertools.permutations(range(l)):
        inv = sum(1 for i in range(l) for j in range(i+1, l) if perm[i] > perm[j])
        e = tuple(delta[perm[i]] for i in range(l))
        ad[e] = (-1)**inv
    lams = list(partitions(n)); res = {lam: [0, 0] for lam in lams}
    for mu in partitions(n):
        P = ad
        for k in mu:
            pk = {tuple(k if i == j else 0 for i in range(l)): 1 for j in range(l)}
            P = mul(P, pk)
        for lam in lams:
            lp = list(lam) + [0]*(l-len(lam))
            v = P.get(tuple(lp[i] + delta[i] for i in range(l)), 0)
            if v < 0: res[lam][0] += 1
            elif v == 0: res[lam][1] += 1
    return res
rowsdir = sys.argv[1]
for n in range(1, int(sys.argv[2]) + 1):
    res = table(n)
    mine = {}
    for line in open(f"{rowsdir}/rows_{n}.tsv"):
        s, a, b = line.rstrip("\n").split("\t"); mine[s] = [int(a), int(b)]
    ok = all(mine[show(lam)] == v for lam, v in res.items()) and len(mine) == len(res)
    print(n, "OK" if ok else "MISMATCH")
