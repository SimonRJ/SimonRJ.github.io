"""Checks for the Stanley-25 page: log-concavity for matroids and the Chow ring.
Run: python3 research/tools/originals/checks/stanley_25.py"""
from itertools import combinations, product
from math import comb
import random
import numpy as np

class Matroid:
    def __init__(s, n, indep, name):
        s.n, s.name = n, name; s.rk = {}
        for S in range(1 << n):
            s.rk[S] = bin(S).count('1') if indep(S) else max(s.rk[S & ~(1 << i)] for i in range(n) if S >> i & 1)
        s.E = (1 << n)-1; s.r = s.rk[s.E]-1
        s.flats = [S for S in range(1 << n) if all(S >> i & 1 or s.rk[S | 1 << i] > s.rk[S] for i in range(n))]
        s.mu = {}
        for F in sorted(s.flats, key=lambda F: s.rk[F]): s.mu[F] = 1 if not s.rk[F] else -sum(s.mu[G] for G in s.flats if G != F and G & ~F == 0)
        s.w = [0]*(s.r+2)
        for F in s.flats: s.w[s.rk[F]] += abs(s.mu[F])
        s.f = [0]*(s.r+2)
        for S, k in s.rk.items():
            if k == bin(S).count('1'): s.f[k] += 1
        m = [1]
        for k in range(1, s.r+1): m.append(s.w[k]-m[-1])
        s.m = m
def vectors(V, p, name):
    n = len(V)
    def indep(S):
        R = [list(V[i]) for i in range(n) if S >> i & 1]; r = 0
        for c in range(len(V[0])):
            q = next((i for i in range(r, len(R)) if R[i][c] % p), None)
            if q is None: continue
            R[r], R[q] = R[q], R[r]; v = pow(R[r][c], -1, p); R[r] = [x*v % p for x in R[r]]
            for i in range(len(R)):
                if i != r and R[i][c] % p: R[i] = [(a-R[i][c]*b) % p for a, b in zip(R[i], R[r])]
            r += 1
        return r == len(R)
    return Matroid(n, indep, name)
def graphic(n, E, name): return vectors([[(1 if x == a else -1 if x == b else 0) for x in range(n)] for a, b in E], 10007, name)
def paving(n, r, blocks, name):
    B = [sum(1 << i for i in b) for b in blocks]
    return Matroid(n, lambda S: bin(S).count('1') < r or bin(S).count('1') == r and not any(S & ~b == 0 for b in B), name)
low = lambda S: (S & -S).bit_length()-1
def flags(M, k, initial=True):
    P = [F for F in M.flats if F and F != M.E]
    def rec(F, left):
        if not left: yield (); return
        for G in P:
            if (F is None or G != F and F & ~G == 0 and low(G) < low(F)) and low(G) > 0 and (not initial or M.rk[G] == k-left+1):
                for t in rec(G, left-1): yield (G,)+t
    return rec(None, k)
def redchar(M, A, B):
    """|coefficients| of the reduced characteristic polynomial of the interval [A,B] of flats"""
    mu = {}; d = M.rk[B]-M.rk[A]; w = [0]*(d+1)
    for F in sorted((F for F in M.flats if A & ~F == 0 and F & ~B == 0), key=lambda F: M.rk[F]):
        mu[F] = 1 if F == A else -sum(mu[G] for G in mu if G != F and G & ~F == 0); w[M.rk[F]-M.rk[A]] += abs(mu[F])
    m = [1]
    for k in range(1, d): m.append(w[k]-m[-1])
    return m
class Deg:
    """degree of a product of variables on a chain of flats"""
    def __init__(s, M): s.M, s.c = M, {}
    def red(s, A, B):
        if (A, B) not in s.c: s.c[A, B] = redchar(s.M, A, B)
        return s.c[A, B]
    def __call__(s, fl):
        M = s.M; F = sorted(set(fl), key=lambda x: M.rk[x])
        if any(a & ~b for a, b in zip(F, F[1:])): return 0
        t = 0; v = (-1)**(M.r-len(F))
        for i, x in enumerate(F):
            d = fl.count(x); t += d; j = t-M.rk[x]
            if j < 0 or j > d-1: return 0
            m = s.red(x, F[i+1] if i+1 < len(F) else M.E); v *= comb(d-1, j)*(m[j] if j < len(m) else 0)
        return v
def conc(a): return all(a[i]**2 >= a[i-1]*a[i+1] for i in range(1, len(a)-1))
def main():
    K4 = [(a, b) for a, b in combinations(range(4), 2)]; F7 = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1), (1, 1, 1)]
    L = [graphic(4, K4, 'K4'), graphic(5, list(combinations(range(5), 2))[:9], 'K5 minus a line'), graphic(5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 2)], 'five-cycle with a chord'),
         vectors(F7, 2, 'Fano'), paving(9, 3, [(0, 1, 2), (3, 4, 5), (0, 4, 8), (0, 5, 7), (1, 3, 8), (1, 5, 6), (2, 3, 7), (2, 4, 6)], 'non-Pappus'),
         paving(8, 4, [(0, 1, 2, 3), (0, 1, 4, 5), (0, 1, 6, 7), (2, 3, 4, 5), (2, 3, 6, 7)], 'Vamos'), paving(6, 4, [], 'uniform 4 of 6'), paving(4, 3, [], 'uniform 3 of 4')]
    random.seed(1); rng = np.random.default_rng(1)
    for M in L:
        P = [F for F in M.flats if F and F != M.E]; r = M.r; deg = Deg(M)
        assert conc(M.w) and conc(M.f) and conc(M.m)
        assert M.m[1:] == [sum(1 for _ in flags(M, k)) for k in range(1, r+1)]           # Lemma 9.3
        # independent sets through one more element
        X = 1 << M.n
        def ind(S, M=M, X=X):
            T = S & ~X; nul = bin(T).count('1')-M.rk[T]; return nul == 0 if S & X else nul <= 1
        if M.n <= 9:
            C = Matroid(M.n+1, ind, 'coextension'); assert C.m == M.f, (M.name, C.m, M.f)
        ch = {F: [G for G in P if G & ~F == 0 or F & ~G == 0] for F in P}
        # the degree respects the linear relations (tested on all monomials of degree r-1, or 200 random ones)
        def chains(k):
            if not k: return [()]
            return [c+(F,) for c in chains(k-1) for F in P if not c or (c[-1] & ~F == 0)]
        test = chains(r-1); test = random.sample(test, min(200, len(test)))
        for c in test:
            v = [sum(deg(list(c)+[F]) for F in P if F >> i & 1) for i in range(M.n)]; assert len(set(v)) == 1
        fl = [c for c in (random.choice(P),)]
        al = {F: int(F & 1) for F in P}; be = {F: 1-int(F & 1) for F in P}
        def prod(vs):
            t = 0
            def rec(k, ch, x):
                nonlocal t
                if k == len(vs): t += x*deg(ch); return
                for F in P:
                    if vs[k].get(F) and all(F & ~G == 0 or G & ~F == 0 for G in ch): rec(k+1, ch+[F], x*vs[k][F])
            rec(0, [], 1); return t
        assert [prod([al]*(r-k)+[be]*k) for k in range(r+1)] == M.m                      # Proposition 9.5
        # Hodge-Riemann in degree 1 for random strictly submodular functions
        sig = set()
        for _ in range(3):
            n = M.n; w = rng.random(n)+.2; g = lambda S: sum(w[i] for i in range(n) if S >> i & 1); tot = g(M.E)
            l = {F: g(F)*(tot-g(F)) for F in P}
            Q = np.zeros((len(P), len(P)))
            for a, F in enumerate(P):
                for b, G in enumerate(P):
                    if b < a or (F & ~G and G & ~F): continue
                    if r == 2: v = deg([F, G])
                    else: v = sum(l[H]*deg([F, G, H]) for H in P if not (H & ~F and F & ~H) and not (H & ~G and G & ~H))
                    Q[a, b] = Q[b, a] = v
            ev = np.linalg.eigvalsh(Q); big = abs(ev).max()*1e-9; sig.add((int((ev > big).sum()), int((ev < -big).sum())))
        assert len(sig) == 1 and list(sig)[0] == (1, len(P)-M.n), (sig, len(P))
        print(M.name, '| elements', M.n, 'rank', r+1, '| w', M.w, '| reduced', M.m, '| independent', M.f, '| signature on degree 1', sig)
if __name__ == '__main__': main()
