"""Recalculate the examples and numbers shown in the partial-solution films. Plain Python only.

    python3 research/tools/films/partial_check.py
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import e, exp, factorial, pi, sqrt


def parts(n, m=None):
    if n == 0: yield (); return
    for k in range(min(n, m or n), 0, -1):
        for r in parts(n-k, k): yield (k,)+r
def solve(M, b):
    """One solution of a square or tall system over the rationals (unique by construction)."""
    A = [[F(x) for x in r]+[F(y)] for r,y in zip(M,b)]; n = len(M[0]); r = 0
    for c in range(n):
        p = next(i for i in range(r,len(A)) if A[i][c]); A[r],A[p] = A[p],A[r]
        A[r] = [x/A[r][c] for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c]: A[i] = [x-A[i][c]*y for x,y in zip(A[i],A[r])]
        r += 1
    return [A[i][-1] for i in range(n)]
def rank2(rows, p=1000003):
    """Rank modulo a large prime of sparse rows (dicts)."""
    piv = {}
    for r in rows:
        r = {k:v%p for k,v in r.items() if v%p}
        while r:
            k = min(r)
            if k not in piv:
                q = pow(r[k],-1,p); piv[k] = {a:b*q%p for a,b in r.items()}; break
            c = r[k]
            for a,b in piv[k].items():
                v = (r.get(a,0)-c*b)%p
                if v: r[a] = v
                else: r.pop(a,None)
    return len(piv)


# OPAC-017 -------------------------------------------------------------------------------
def cycle_type(w):
    seen, out = set(), []
    for i in range(len(w)):
        k = 0
        while i not in seen: seen.add(i); i = w[i]-1; k += 1
        if k: out.append(k)
    return tuple(sorted(out, reverse=True))
def des(w): return frozenset(i+1 for i in range(len(w)-1) if w[i] > w[i+1])
def rotates(cls, n):
    """Is there a family of marked circles that turns, with the right drops and never all or none marked?

    c(S) circles have marks S. It must be the same for all turns of S, and c(S)+c(S+{n}) must count the drops S."""
    want = Counter(des(w) for w in cls)
    sets = [frozenset(s) for k in range(n) for s in combinations(range(1,n),k)]
    c = {frozenset(): 0}
    full = frozenset(range(1,n+1))
    turn = lambda S: frozenset(i%n+1 for i in S)
    # c(empty)=0 gives c({n}), hence all singletons, and so on by size.
    for S in sorted(sets, key=len):
        T = S|{n}; v = want[S]-c.get(S,0)
        if S not in c and S: return None
        U = T
        for _ in range(n):
            if c.setdefault(U, v) != v: return False
            U = turn(U)
    return c[full] == 0 and min(c.values()) >= 0
def cgdes(pairs, n):
    mate = {}
    for a,b in pairs: mate[a] = b; mate[b] = a
    out = set()
    for i in range(1,n+1):
        j = i%n+1
        if j not in mate: continue
        if i not in mate or mate[i] == j: out.add(i); continue
        a,b = sorted((i,mate[i])); x,y = mate[j],j
        if (a < x < b) != (a < y < b): out.add(i)
    return out
def check017():
    fam = {t:[w for w in permutations((1,2,3,4)) if cycle_type(w) == t] for t in parts(4)}
    got = {t:bool(rotates(c,4)) for t,c in fam.items()}
    assert got == {(4,):True,(3,1):True,(2,2):False,(2,1,1):True,(1,1,1,1):False}
    pics = [((a,b),) for a,b in combinations(range(1,5),2)]
    marks = [cgdes(p,4) for p in pics]
    drops = Counter(des(w) for w in fam[2,1,1])
    assert Counter(frozenset(m-{4}) for m in marks) == drops
    turn = lambda ps,n: tuple(sorted(tuple(sorted((a%n+1,b%n+1))) for a,b in ps))
    for n,ps in ((4,p) for p in pics): assert cgdes(turn(ps,n),n) == {i%n+1 for i in cgdes(ps,n)}
    big = ((1,4),(2,6)); assert cgdes(turn(big,7),7) == {i%7+1 for i in cgdes(big,7)}
    print('017', got, 'big', cgdes(big,7), [(p,sorted(m)) for p,m in zip(pics,marks)], {tuple(k):v for k,v in drops.items()})

# OPAC-020 -------------------------------------------------------------------------------
def supertableaux(mu, barred, weight):
    """Entries are (value, colour), colour 1 is barred."""
    cells = [(r,c) for r,m in enumerate(mu) for c in range(m)]
    alphabet = [(v,b) for v in range(weight+1) for b in (0,1)]
    for f in product(alphabet, repeat=len(cells)):
        T = dict(zip(cells,f))
        if sum(v for v,_ in f) != weight or sum(b for _,b in f) != barred: continue
        if any((r,c+1) in T and (T[r,c] > T[r,c+1] or T[r,c] == T[r,c+1] and T[r,c][1]) for r,c in cells): continue
        if any((r+1,c) in T and (T[r,c] > T[r+1,c] or T[r,c] == T[r+1,c] and not T[r,c][1]) for r,c in cells): continue
        row = [T[len(mu)-1,c] for c in range(mu[-1])]; last = row[-1]
        if not last[1]:
            i = row.index(last)
            last = row[i-1] if i and row[i-1] == (last[0]-1,1) else row[i]
        if last[1]: yield [[T[r,c] for c in range(m)] for r,m in enumerate(mu)]
def check020():
    got = {mu:list(supertableaux(mu,1,1)) for mu in parts(3)}
    assert [len(got[m]) for m in ((3,),(2,1),(1,1,1))] == [2,2,0]    # 6 products = 2*1 + 2*2
    print('020', got)

# OPAC-031 -------------------------------------------------------------------------------
def check031():
    def dims(n):
        """Sizes of superspace modulo symmetric expressions, by x-degree and theta-degree."""
        def monos(d,k):
            for es in product(range(d+1), repeat=n):
                if sum(es) == d:
                    for S in combinations(range(n),k): yield es,S
        gens = []   # p_k(x) and sum x_i^k theta_i generate the invariants with no constant term
        for k in range(1,n+1): gens.append((k,0,[(tuple(k*(i==j) for i in range(n)),()) for j in range(n)]))
        for k in range(n): gens.append((k,1,[(tuple(k*(i==j) for i in range(n)),(j,)) for j in range(n)]))
        out = {}
        for d in range(n*(n-1)//2+2):
            for k in range(n+1):
                rows = []
                for a,b,terms in gens:
                    if a > d or b > k: continue
                    for es,S in monos(d-a,k-b):
                        r = Counter()
                        for f,T in terms:
                            if T and T[0] in S: continue
                            U = tuple(sorted(S+T)); s = (-1)**sum(x > T[0] for x in S) if T else 1
                            r[tuple(x+y for x,y in zip(es,f)),U] += s
                        rows.append(r)
                v = len(list(monos(d,k)))-rank2(rows)
                if v: out[d,k] = v
        return out
    a, b = dims(2), dims(3)
    assert a == {(0,0):1,(1,0):1,(0,1):1} and sum(b.values()) == 13
    assert b == {(0,0):1,(1,0):2,(2,0):2,(3,0):1,(0,1):2,(1,1):3,(2,1):1,(0,2):1}
    def races(xs):
        if not xs: yield (); return
        for k in range(1,len(xs)+1):
            for g in combinations(xs,k):
                for r in races([x for x in xs if x not in g]): yield (g,)+r
    assert [len(list(races(list(range(n))))) for n in (1,2,3,4)] == [1,3,13,75]
    print('031', b, list(races(list('ABC'))))

# Stanley-04 -----------------------------------------------------------------------------
def check_s04():
    loop = lambda n: [1,n-2,1]
    score = lambda h: (-1)**(len(h)//2)*sum((-1)**i*x for i,x in enumerate(h))
    assert [score(loop(n)) for n in range(3,9)] == [-1,0,1,2,3,4]
    def join(a,b):
        out = [0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): out[i+j] += x*y
        return out
    assert all(score(join(loop(m),loop(n))) == (m-4)*(n-4) for m in range(4,9) for n in range(4,9))
    print('s04', join(loop(5),loop(6)), score(join(loop(5),loop(6))))

# Stanley-18 -----------------------------------------------------------------------------
@lru_cache(None)
def kostka(lam, mu):
    if not mu: return int(not lam)
    if sum(lam) != sum(mu): return 0
    tot = 0
    def strip(i, left, cur):
        nonlocal tot
        if i == len(lam):
            if left == 0: tot += kostka(tuple(x for x in cur if x), mu[:-1])
            return
        low = lam[i+1] if i+1 < len(lam) else 0
        for k in range(min(left,lam[i]-low)+1): strip(i+1, left-k, cur+[lam[i]-k])
    strip(0, mu[-1], [])
    return tot
def monomial_character(n):
    """phi^nu on cycle types, from: the average over S_mu is 1 for mu = nu and 0 otherwise."""
    P = list(parts(n)); rows = []
    for mu in P:
        c = Counter()
        for ws in product(*(list(permutations(range(1,k+1))) for k in mu)):
            c[tuple(sorted(sum((cycle_type(w) for w in ws),()), reverse=True))] += 1
        rows.append([c[r] for r in P])
    return {nu:dict(zip(P, solve(rows, [_f(mu) if mu == nu else 0 for mu in P]))) for nu in P}
def _f(mu):
    x = 1
    for k in mu: x *= factorial(k)
    return x
def immanant(lam, nu, skew=()):
    n = len(lam); phi = monomial_character(n)[nu]; skew = tuple(skew)+(0,)*(n-len(skew)); out = Counter()
    for w in permutations(range(1,n+1)):
        k = [lam[i]-skew[w[i]-1]-i+w[i]-1 for i in range(n)]
        if min(k) < 0: continue
        mu = tuple(sorted((x for x in k if x), reverse=True))
        for s in parts(sum(mu)): out[s] += phi[cycle_type(w)]*kostka(s,mu)
    return {s:int(v) for s,v in out.items() if v}
def check_s18():
    assert immanant((1,1,1),(2,1)) == {(3,):1,(2,1):4}
    a = {nu:immanant((2,2,1),nu) for nu in parts(3)}
    print('s18', a, immanant((3,2,1),(2,1)), immanant((2,2,2),(2,1)))
    assert all(v >= 0 for x in a.values() for v in x.values())

# Stanley-19 -----------------------------------------------------------------------------
def check_s19():
    p = lambda n: len(list(parts(n)))
    assert p(10)*factorial(10) == 152409600 and p(11)-11 == 45
    print('s19', p(11), sum(p(n)*factorial(n) for n in range(1,11)))

# Other-03 -------------------------------------------------------------------------------
def hooks(lam):
    conj = [sum(x > c for x in lam) for c in range(lam[0])]
    return [[lam[r]-c+conj[c]-r-1 for c in range(lam[r])] for r in range(len(lam))]
def is_core(lam, t): return all(h%t for r in hooks(lam) for h in r)
def character(lam, mu):
    """Murnaghan-Nakayama with beta-numbers."""
    beta = frozenset(x+len(lam)-1-i for i,x in enumerate(lam))
    @lru_cache(None)
    def go(b, mu):
        if not mu: return 1
        return sum((-1)**sum(x-mu[0] < y < x for y in b)*go(b-{x}|{x-mu[0]}, mu[1:]) for x in b if x >= mu[0] and x-mu[0] not in b)
    return go(beta, tuple(mu))
def share4(N):
    """Share of partitions of n with a part divisible by 4."""
    a = [1]+[0]*N; b = [1]+[0]*N
    for k in range(1,N+1):
        for i in range(k,N+1):
            a[i] += a[i-k]
            if k%4: b[i] += b[i-k]
    return [1-b[n]/a[n] for n in range(N+1)]
def check_o03():
    s = share4(1000)
    core = {n:[l for l in parts(n) if is_core(l,4)] for n in range(1,21)}
    assert all(core.values())
    lam = (5,2,1,1,1)
    print('o03', {n:round(100*s[n],1) for n in (4,10,20,50,100,200,400,1000)}, core[9], core[10], core[12])
    for l in core[10]:
        z = [character(l,m) for m in parts(10)]
        assert all(v == 0 for v,m in zip(z,parts(10)) if any(x%4 == 0 for x in m))
        print('   ', l, 'zeros', z.count(0), 'of', len(z), hooks(l))

# Other-04 -------------------------------------------------------------------------------
def check_o04():
    g = 16*pi/(25*sqrt(6))
    assert round(g,4) == .8208 and round(1-exp(-g),4) == .5599 and round(1-1/e,4) == .6321
    print('o04', g)

# Other-07 -------------------------------------------------------------------------------
def best(n):
    """A largest choice of cells in the clock table with no repeated row, column or symbol."""
    top = []
    def go(r, cells, cols, syms):
        nonlocal top
        if len(cells) > len(top): top = cells
        if r == n or len(cells)+n-r <= len(top): return
        for c in range(n):
            s = (r+c)%n
            if c not in cols and s not in syms: go(r+1, cells+[(r,c)], cols|{c}, syms|{s})
        go(r+1, cells, cols, syms)
    go(0, [], frozenset(), frozenset()); return top
def check_o07():
    a,b = best(6),best(7); assert len(a) == 5 and len(b) == 7; print('o07', a, b)

# Other-09 -------------------------------------------------------------------------------
def recipe(n):
    w = '1'
    for k in range(2,n+1):
        seen, out = set(), ''
        for i in range(len(w)-k+2):
            q = w[i:i+k-1]
            if len(set(q)) == k-1 and q not in seen:
                seen.add(q); block = q+str(k)+q
                o = next(j for j in range(min(len(out),len(block)),-1,-1) if out.endswith(block[:j]))
                out += block[o:]
        w = out
    return w
def check_o09():
    for n in range(1,8):
        w = recipe(n); assert len(w) == sum(factorial(j) for j in range(1,n+1))
        assert len({w[i:i+n] for i in range(len(w)-n+1) if len(set(w[i:i+n])) == n}) == factorial(n)
    print('o09', recipe(2), recipe(3), recipe(4), len(recipe(6)), len(recipe(7)))

# Other-10 -------------------------------------------------------------------------------
def strips(N):
    """Count legal stacks of a labelled strip by inserting one stamp at a time beside its neighbour."""
    out = []
    def legal(o):
        n = len(o); pos = {x:i for i,x in enumerate(o)}
        for side in (1,2):
            arcs = [sorted((pos[k],pos[k+1])) for k in range(side,n,2)]
            for (a,b),(c,d) in combinations(arcs,2):
                if a < c < b < d or c < a < d < b: return False
        return True
    level = [(1,)]
    for n in range(1,N+1):
        out.append(len(level))
        level = [q for o in level for i in range(n+1) for q in (o[:i]+(n+1,)+o[i:],) if legal(q)]
    return out
STRIPS = [1,2,6,16,50,144,462,1392,4536,14060,46310,146376]
def check_o10():
    assert strips(9) == STRIPS[:9]; print('o10', [round(b/a,3) for a,b in zip(STRIPS,STRIPS[1:])])

# Other-11 -------------------------------------------------------------------------------
def three_free(pts): return all((b[0]-a[0])*(c[1]-a[1]) != (b[1]-a[1])*(c[0]-a[0]) for a,b,c in combinations(pts,3))
def two_per_row(n):
    def go(r, pts, cols):
        if r == n: return pts
        for a,b in combinations(range(n),2):
            if cols[a] == 2 or cols[b] == 2: continue
            new = [(r,a),(r,b)]
            if all((p[0]-q[0])*(z[1]-q[1]) != (p[1]-q[1])*(z[0]-q[0]) for z in new for p,q in combinations(pts,2)):
                c = list(cols); c[a] += 1; c[b] += 1
                x = go(r+1, pts+new, c)
                if x: return x
    return go(0, [], [0]*n)
def check_o11():
    x = two_per_row(10); assert len(x) == 20 and three_free(x); print('o11', x)

# Other-14 -------------------------------------------------------------------------------
def check_o14():
    assert abs((3-sqrt(5))/2-.381966) < 1e-6 and .4042 < 2807169/6944990 < .4043
    fam = [frozenset(s) for s in ('','ab','bc','abc','c')]
    fam = set(fam)
    assert all(a|b in fam for a in fam for b in fam)
    print('o14', {x:sum(x in s for s in fam) for x in 'abc'}, len(fam))


if __name__ == '__main__':
    for f in (check017,check020,check031,check_s04,check_s18,check_s19,check_o03,check_o04,check_o07,check_o09,check_o10,check_o11,check_o14): f()
    print('All shown numbers recalculated.')
