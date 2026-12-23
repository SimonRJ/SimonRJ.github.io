"""Checks for the Stanley-25B page: flats of theta graphs and of q-lifts.
Run: python3 research/tools/originals/checks/stanley_25b.py"""
from itertools import combinations, product
from math import comb
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

def mul(a, b):
    r = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i+j] += x*y
    return r
def theta(t, paths=3):
    """flats by rank of the graph with paths of length t and one single line between two points"""
    r = paths*(t-1)+1; W = [0]*(r+1)
    any_ = [0]+[comb(t, a) for a in range(1, t+1)]; two = [0, 0]+[comb(t, a) for a in range(2, t+1)]
    # complement S uses all classes and the single line: nullity |S|-rank, the dual has rank `paths`
    p = [1]
    for _ in range(paths): p = mul(p, any_)
    for m, c in enumerate(p):
        if c: W[r-(m+1-paths)] += c
    # otherwise u long classes, at least two lines from each
    q = [1]
    for u in range(0, paths+1):
        for m, c in enumerate(q):
            if c: W[r-(m-u)] += comb(paths, u)*c
        q = mul(q, two)
    return W
def brute(n, E):
    """flats of a graph by rank: partitions into connected classes, found through closure"""
    out = {}
    for S in range(1 << len(E)):
        p = list(range(n))
        def f(x):
            while p[x] != x: x = p[x]
            return x
        rk = 0
        for k, (a, b) in enumerate(E):
            if S >> k & 1 and f(a) != f(b): p[f(a)] = f(b); rk += 1
        if all(S >> k & 1 or f(a) != f(b) for k, (a, b) in enumerate(E)): out[rk] = out.get(rk, 0)+1
    return [out[i] for i in range(max(out)+1)]
def lift(W, q): return [1]+[q**i*(W[i] if i < len(W) else 0)+W[i-1] for i in range(1, len(W)+1)]
unim = lambda a: not any(a[i] < min(max(a[:i]), max(a[i+1:])) for i in range(1, len(a)-1))
conc = lambda a: all(a[i]**2 >= a[i-1]*a[i+1] for i in range(1, len(a)-1))
def flats_vec(V, q):
    """flats by rank of a list of vectors over the prime field with q elements"""
    d = len(V[0]); spans = {frozenset([(0,)*d])}; W = [1]
    while True:
        new = {}
        for U in spans:
            for v in V:
                if v not in U: new.setdefault(frozenset(tuple((a+c*b) % q for a, b in zip(u, v)) for u in U for c in range(q)), 1)
        # two spaces count as the same flat if they hold the same vectors of V; spans of flats are equal then
        if not new: return W
        spans = set(new); W.append(len(spans))
def main():
    for t in (2, 3, 4):
        E = [(0, 1)]; n = 2
        for _ in range(3):
            last = 0
            for j in range(t-1): E.append((last, n)); last = n; n += 1
            E.append((last, 1))
        assert brute(n, E) == theta(t), t
    print('count of flats agrees with a full search for t = 2, 3, 4:', theta(2), theta(3))
    a, b, c = theta(26)[-4:-1]; print('t=26:', a, b, c, a*c/b**2)
    first = next(t for t in range(2, 60) if not conc(theta(t))); print('first t without log-concavity:', first)
    for t in range(2, 60):
        W = theta(t); r = len(W)-1
        assert W[r-1] == 3*comb(t, 2)+t**3 and W[r-2] == 3*comb(t, 3)+3*comb(t, 2)**2+3*t*t*comb(t, 2)
        assert W[r-3] == 3*comb(t, 4)+6*comb(t, 3)*comb(t, 2)+comb(t, 2)**3+3*t*t*comb(t, 3)+3*t*comb(t, 2)**2
    # lifts, checked by brute force on small examples
    K4 = [tuple(1 if x == a else -1 if x == b else 0 for x in range(1, 4)) for a, b in combinations(range(4), 2)]
    for q in (2, 3):
        V = [tuple(x % q for x in v) for v in K4]; L = [(1, 0, 0, 0)]+[(s,)+v for v in V for s in range(q)]
        assert flats_vec(V, q) == [1, 6, 7, 1] and flats_vec(L, q) == lift([1, 6, 7, 1], q); print('q', q, 'lift of the network with four points', lift([1, 6, 7, 1], q))
    pr = [p for p in range(2, 400) if all(p % d for d in range(2, p))]; pp = sorted({p**k for p in pr for k in range(1, 9) if p**k < 400})
    best = None
    for t in range(20, 140):
        W = theta(t); bad = [q for q in pp if not unim(lift(W, q))]
        if bad: best = (t, bad); break
    print('smallest t with a non-unimodal lift', best)
    t, bad = best; q = bad[0]; W = theta(t); r = len(W)-1; L = lift(W, q); k = r-2
    print('elements', 3*t+1, 'rank', r, 'lift: elements', q*(3*t+1)+1, 'rank', r+1, 'k', k)
    print('W', W[k-2:k+2], 'ratio', W[k-1]/W[k], W[k]/W[k+1]); s = q**k
    print('lift divided by q^k', [L[i]/s for i in range(k-2, k+2)], L[k-1] > L[k] < L[k+1])
    for paths in range(2, 7):
        hit = next(((t, q) for t in range(2, 90) for q in pp if not unim(lift(theta(t, paths), q))), None); lc = next((t for t in range(2, 90) if not conc(theta(t, paths))), None)
        print('paths', paths, 'first t not log-concave', lc, 'first non-unimodal lift', hit, 'elements', hit and hit[1]*(paths*hit[0]+1)+1)
if __name__ == '__main__': main()
