"""Checks for the Stanley-23 page: Bencs's identities for independence polynomials.
Run: python3 research/tools/originals/checks/stanley_23.py"""
from fractions import Fraction as Fr
from itertools import combinations
import random

def poly(adj, S, memo):
    """coefficients of I(G[S],x); S is a bit mask"""
    if S in memo: return memo[S]
    if not S: return (1,)
    v = S.bit_length()-1; a = poly(adj, S & ~(1 << v), memo); b = (0,)+poly(adj, S & ~(1 << v) & ~adj[v], memo)
    m = max(len(a), len(b)); r = tuple((a[i] if i < len(a) else 0)+(b[i] if i < len(b) else 0) for i in range(m)); memo[S] = r; return r
ev = lambda p, x: sum(c*x**i for i, c in enumerate(p))
der = lambda p: tuple(i*c for i, c in enumerate(p))[1:] or (0,)
def bip(adj, n):
    """all induced connected bipartite subgraphs as (mask, side0, side1, dist)"""
    out = []
    for S in range(1, 1 << n):
        s = S.bit_length()-1; side = {s: 0}; q = [s]; ok = True
        for x in q:
            for y in range(n):
                if S >> y & 1 and adj[x] >> y & 1:
                    if y in side: ok &= side[y] != side[x]
                    else: side[y] = 1-side[x]; q.append(y)
        if ok and len(side) == bin(S).count('1'):
            N = S
            for x in side: N |= adj[x]
            out.append((S, N, side))
    return out
def claw(adj, n):
    for v in range(n):
        nb = [i for i in range(n) if adj[v] >> i & 1]
        for a, b, c in combinations(nb, 3):
            if not (adj[a] >> b & 1 or adj[a] >> c & 1 or adj[b] >> c & 1): return True
    return False
def realrooted(p):
    """exact Sturm count: all roots real (with multiplicity)"""
    p = [Fr(x) for x in p]
    def rem(a, b):
        a = a[:]
        while len(a) >= len(b):
            f = a[-1]/b[-1]
            for i in range(len(b)): a[len(a)-len(b)+i] -= f*b[i]
            a.pop()
        while a and a[-1] == 0: a.pop()
        return a
    if len(p) == 1: return True
    ch = [p, [i*c for i, c in enumerate(p)][1:]]
    while True:
        r = rem(ch[-2], ch[-1])
        if not r: break
        ch.append([-x for x in r])
    def var(s):
        s = [x for x in s if x]; return sum(a*b < 0 for a, b in zip(s, s[1:]))
    distinct = var([q[-1]*(-1)**(len(q)-1) for q in ch])-var([q[-1] for q in ch])
    return distinct == (len(p)-1)-(len(ch[-1])-1)
def graph(n, bits):
    adj = [0]*n
    for k, (a, b) in enumerate(combinations(range(n), 2)):
        if bits >> k & 1: adj[a] |= 1 << b; adj[b] |= 1 << a
    return adj
def check(adj, n):
    F = (1 << n)-1; memo = {}; I = lambda S: poly(adj, S, memo); B = bip(adj, n); x, y = 3, Fr(-2, 5)
    a = {S: ev(I(F & ~N), x) for S, N, _ in B}; b = {S: ev(I(F & ~N), y) for S, N, _ in B}; i = I(F)
    for u in range(n):
        s = t = c = 0; fu = I(F & ~(1 << u))
        for S, N, side in B:
            if u in side:
                p = sum(v == side[u] for v in side.values()); r = len(side)-p
                s += a[S]*b[S]*(x**p*y**r-x**r*y**p); c += (r-p)*x**(p+r)*a[S]**2
        assert ev(i, x)*ev(fu, y)-ev(fu, x)*ev(i, y) == s                       # Theorem 1.4
        assert x*ev(der(fu), x)*ev(i, x)-x*ev(fu, x)*ev(der(i), x) == c          # Corollary 1.6, first part
        for v in range(u):
            l = ev(fu, x)*ev(I(F & ~(1 << v)), x)-ev(i, x)*ev(I(F & ~(1 << u) & ~(1 << v)), x)
            assert l == sum((1 if side[u] != side[v] else -1)*x**len(side)*a[S]**2 for S, N, side in B if u in side and v in side)
    s = c = 0
    for S, N, side in B:
        p = sum(side.values()); r = len(side)-p; s += (p-r)*a[S]*b[S]*(x**p*y**r-x**r*y**p); c += (p-r)**2*x**(p+r)*a[S]**2
    l = x*ev(der(i), x)*ev(i, y)-y*ev(i, x)*ev(der(i), y)
    assert l == s; assert not s or -l != s                                       # Theorem 1.7 holds with the opposite sign
    assert x*x*ev(der(i), x)**2-x*x*ev(der(der(i)), x)*ev(i, x)-x*ev(der(i), x)*ev(i, x) == -c
    cf = not claw(adj, n)
    if cf:
        assert realrooted(i)
        for S, N, side in B: assert all(bin(adj[v] & S).count('1') <= 2 for v in side)
    return cf, realrooted(i)
def dist(adj, u, v):
    d, S = 0, 1 << u; seen = S
    while not S >> v & 1:
        T = 0
        for i in range(len(adj)):
            if S >> i & 1: T |= adj[i]
        S = T & ~seen; seen |= T; d += 1
        if not S: return None
    return d
def main():
    tot = cfn = nr = 0
    for n in range(1, 6):
        for bits in range(1 << n*(n-1)//2):
            c, r = check(graph(n, bits), n); tot += 1; cfn += c; nr += not r
    print('all labelled graphs up to 5 vertices', tot, 'claw-free', cfn, 'with a non-real zero', nr)
    random.seed(5); cf = 0
    for _ in range(250):
        n = random.choice((6, 7, 8)); p = random.random(); g = graph(n, sum((random.random() < p) << k for k in range(n*(n-1)//2))); cf += check(g, n)[0]
    print('250 random graphs with 6 to 8 vertices, claw-free among them', cf)
    # Merrifield-Simmons at x=1: smallest graph where the sign does not follow the parity of the distance
    for n in range(2, 7):
        hits = []
        for bits in range(1 << n*(n-1)//2):
            adj = graph(n, bits); F = (1 << n)-1; memo = {}; J = lambda S: sum(poly(adj, S, memo)); u, v = 0, 1; d = dist(adj, u, v)
            if d is None: continue
            l = J(F & ~1)*J(F & ~2)-J(F)*J(F & ~3)
            if (l > 0) != (d % 2 == 1) or l == 0: hits.append((bin(bits).count('1'), d, l, [e for k, e in enumerate(combinations(range(n), 2)) if bits >> k & 1]))
        print('n', n, 'exceptions', len(hits), min(hits) if hits else '')
        if hits: break
    P5 = graph(5, sum(1 << k for k, e in enumerate(combinations(range(5), 2)) if e[1]-e[0] == 1)); print('path 5', poly(P5, 31, {}))
if __name__ == '__main__': main()
