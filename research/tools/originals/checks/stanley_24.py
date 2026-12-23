"""Checks for the Stanley-24 page: permanents of matrices with sorted columns.
Run: python3 research/tools/originals/checks/stanley_24.py"""
from fractions import Fraction as Fr
from itertools import permutations, product
from math import factorial, prod, comb
import random, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stanley_23 import realrooted

def per(M):
    if not M: return 1
    return sum(M[0][j]*per([r[:j]+r[j+1:] for r in M[1:]]) for j in range(len(M)) if M[0][j])
def pmul(a, b):
    r = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i+j] += x*y
    return r
def line(A):
    """coefficients of per(z+a_ij)"""
    n = len(A); r = [0]*(n+1)
    for s in permutations(range(n)):
        p = [1]
        for i in range(n): p = pmul(p, [A[i][s[i]], 1])
        r = [a+b for a, b in zip(r, p)]
    return r
def ferrers(n):
    """top ones per column, weakly increasing from left to right"""
    def rec(k, lo):
        if not k: yield (); return
        for t in range(lo, n+1):
            for r in rec(k-1, t): yield (t,)+r
    for t in rec(n, 0): yield [[int(i < t[j]) for j in range(n)] for i in range(n)]
B = lambda A, x, y: [[y[j] if A[i][j] else x[i] for j in range(len(A))] for i in range(len(A))]
def cyc(s):
    seen = set(); c = 0
    for i in range(len(s)):
        if i not in seen:
            c += 1
            while i not in seen: seen.add(i); i = s[i]
    return c
def aper(M, a): return sum(a**cyc(s)*prod(M[i][s[i]] for i in range(len(M))) for s in permutations(range(len(M))))
def main():
    random.seed(3); cnt = 0
    for n in range(1, 6):
        for A in ferrers(n):
            x = [random.randint(-9, 9) or 1 for _ in range(n)]; y = [random.randint(-9, 9) or 2 for _ in range(n)]; al = Fr(random.randint(1, 9), 3)
            dual = [[1-A[j][i] for j in range(n)] for i in range(n)]
            assert per(B(dual, y, x)) == per(B(A, x, y))
            if A[-1][-1]: A, x, y = dual, y, x
            assert not A[-1][-1]; k = sum(1-A[i][-1] for i in range(n)); Ao = [r[:-1] for r in A[:-1]]; cnt += 1
            for f, c in ((per, k), (lambda M: aper(M, al), al+k-1)):
                P = f(B(Ao, x[:-1], y[:-1])); d = 0
                for v, m in ((x, n-k), (y, n-1)):         # multiaffine: derivative = difference
                    for i in range(m):
                        w = v[i]; v[i] = w+1; d += f(B(Ao, x[:-1], y[:-1]))-P; v[i] = w
                assert f(B(A, x, y)) == c*x[-1]*P+x[-1]*y[-1]*d
            assert realrooted(line(A))
    print('recursion (also with cycles) and real zeros for all', cnt, 'staircase matrices up to 5 x 5')
    c = 0
    for _ in range(300):
        n = random.randint(2, 5); A = list(map(list, zip(*[sorted((random.randint(0, 9) for _ in range(n)), reverse=True) for _ in range(n)]))); c += 1
        p = line(A); assert realrooted(p), (A, p)
        one = lambda S: [[1 if j in S else A[i][j] for j in range(n)] for i in range(n)]
        i, j = random.sample(range(n), 2); S = {k for k in range(n) if k not in (i, j) and random.random() < .5}
        assert per(one(S | {i}))*per(one(S | {j})) >= per(one(S | {i, j}))*per(one(S))
        assert per(A)*n**n <= factorial(n)*prod(sum(A[r][q] for r in range(n)) for q in range(n))
    print('random sorted matrices', c)
    # unsorted matrices
    for n in (2, 3):
        bad = [A for t in product((0, 1), repeat=n*n) for A in [[list(t[i*n:i*n+n]) for i in range(n)]] if not realrooted(line(A))]
        print('0/1 matrices of size', n, 'with a non-real zero:', len(bad), 'of', 2**(n*n), bad[:2], [line(b) for b in bad[:2]])
    print('identity 3', line([[1, 0, 0], [0, 1, 0], [0, 0, 1]]))
    # Eulerian polynomials
    for n in range(1, 7):
        exc = {}; des = {}; same = True; joint = {}; J2 = {}
        for s in permutations(range(1, n+1)):
            e = frozenset(s[i] for i in range(n) if s[i] > i+1); d = frozenset(s[i] for i in range(n-1) if s[i] > s[i+1])
            exc[e] = exc.get(e, 0)+1; des[d] = des.get(d, 0)+1
            # the word of the cycles, smallest element of each cycle last
            seen = set(); w = []
            for m in range(1, n+1):
                if m not in seen:
                    q = s[m-1]; c = []
                    while q != m: c.append(q); q = s[q-1]
                    c.append(m); seen |= set(c); w += c
            dw = {w[i] for i in range(n-1) if w[i] > w[i+1]}; assert dw == {a for a in range(1, n+1) if s[a-1] < a}; same &= len(dw) == len(e)
        assert exc == des
        top = lambda T: sum(c for d, c in des.items() if T <= d)
        for i in range(2, n+1):
            for j in range(i+1, n+1): assert top({i})*top({j}) >= factorial(n)*top({i, j})
        E = [sum(c for d, c in des.items() if len(d) == k) for k in range(n)]; assert realrooted(E); print(n, E, 'number of rises = number of drops for each single permutation:', same)
    # the constant in Lemma 4.5
    for n in range(1, 5):
        z = [random.randint(-5, 5) for _ in range(n)]; w = [random.randint(6, 12) for _ in range(n)]; f = [1]; g = [1]
        for a in z: f = pmul(f, [-a, 1])
        for a in w: g = pmul(g, [-a, 1])
        L = sum((-1)**(n-k)*Fr(f[k]*g[n-k], comb(n, k)) for k in range(n+1)); P = per([[a-b for b in z] for a in w]); print('n', n, 'sum/per =', L/P)
if __name__ == '__main__': main()
