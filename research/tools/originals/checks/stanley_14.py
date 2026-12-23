"""Checks for the Stanley-14 explanation: fillings, cancellations, symmetry and the consequences."""
import itertools, random, sys
from collections import defaultdict
from fractions import Fraction as F
from math import factorial, prod
from stanley_13 import parts, chars, ctype, kostka
# cells (row, column), row 0 at the bottom; negative letters are written as negative numbers
def cells(mu): return [(i,j) for i,r in enumerate(mu) for j in range(r)]
def order(mu): return sorted(cells(mu),key=lambda c:(-c[0],c[1]))
def key1(a): return (abs(a),a<0)             # 1 < -1 < 2 < -2 ...
def key2(a): return (0,a) if a>0 else (1,a)  # 1 < 2 < ... < -2 < -1
def I(x,y,key=key1): return 1 if key(x)>key(y) or (x==y and x<0) else 0
def leg(mu,c): return sum(r>c[1] for r in mu[c[0]+1:])
def arm(mu,c): return mu[c[0]]-c[1]-1
def attacks(u,v):
    """u before v in reading order: same row, or v one row lower and strictly to the left."""
    return (u[0]==v[0] and u[1]<v[1]) or (u[0]==v[0]+1 and v[1]<u[1])
def stats(mu,s,key=key1):
    O=order(mu); Des=[u for u in O if u[0]>0 and I(s[u],s[(u[0]-1,u[1])],key)]
    inv=sum(I(s[u],s[v],key) for u in O for v in O if attacks(u,v))-sum(arm(mu,u) for u in Des)
    return inv,sum(leg(mu,u)+1 for u in Des)
def triples(mu,s,key=key1):
    n=sum(I(s[(0,i)],s[(0,j)],key) for i in range(mu[0]) for j in range(i+1,mu[0]))
    for (i,j) in cells(mu):
        if i:
            for k in range(j+1,mu[i]):
                v=I(s[(i,j)],s[(i,k)],key)+I(s[(i,k)],s[(i-1,j)],key)-I(s[(i,j)],s[(i-1,j)],key); assert v in (0,1); n+=v
    return n
def words(c):
    l=[i+1 for i,k in enumerate(c) for _ in range(k)]; return set(itertools.permutations(l))
def coef(mu,c):
    """Coefficient of x^c: dict (q power, t power) -> count."""
    O=order(mu); o=defaultdict(int)
    for w in words(c): o[stats(mu,dict(zip(O,w)))]+=1
    return dict(o)
def kostka_numbers(n):
    """K[lam][rho]: Schur into monomials."""
    P=list(parts(n)); T=chars(n)
    def ssyt(lam,rho):
        if not rho: return 1
        k=rho[-1]; tot=0
        for new in itertools.product(*[range(lam[i+1] if i+1<len(lam) else 0,lam[i]+1) for i in range(len(lam))]):
            if sum(lam)-sum(new)==k: tot+=ssyt(tuple(new),rho[:-1])
        return tot if sum(lam)==sum(rho) else 0
    return {l:{r:ssyt(l,r) for r in P} for l in P}
def schur(mu):
    n=sum(mu); K=kostka_numbers(n); left={r:defaultdict(int,coef(mu,r)) for r in parts(n)}; out={}
    for l in parts(n):       # from the largest in dictionary order downwards
        c={k:v for k,v in left[l].items() if v}; out[l]=c
        for r in left:
            for k,v in c.items(): left[r][k]-=v*K[l][r]
    assert all(not v for r in left for v in left[r].values()); return out
def psi(mu,s):
    O=order(mu); A=[(u,v) for u in O for v in O if attacks(u,v) and abs(s[u])==abs(s[v])]
    if not A: return s
    a=min(abs(s[u]) for u,v in A); v=max((v for u,v in A if abs(s[u])==a),key=O.index); u=max((u for u,w in A if w==v),key=O.index)
    return {**s,u:-s[u]}
def phi(mu,s):
    O=order(mu); B=[u for u in O if abs(s[u])<u[0]+1]
    if not B: return s
    a=min(abs(s[u]) for u in B); u=next(u for u in O if abs(s[u])==a); return {**s,u:-s[u]}
def yamanouchi(w):
    c=defaultdict(int)
    for x in reversed(w):
        c[x]+=1
        if x>1 and c[x]>c[x-1]: return False
    return True
if __name__=='__main__':
    for n in range(1,6):
        for mu in parts(n):
            S=schur(mu)
            if 1<n<5:
                _,K=kostka(mu)
                for l in S: assert {(t,q):v for (q,t),v in S[l].items()}==K.get(l,{}),(mu,l)
            assert all(v>=0 for l in S for v in S[l].values())
            B=[(j,i) for i,r in enumerate(mu) for j in range(r)]   # q^j t^i
            for d in range(n):                                   # hook shapes
                h=(n-d,)+(1,)*d; e=defaultdict(int)
                for c in itertools.combinations([b for b in B if b!=(0,0)],d): e[(sum(x for x,_ in c),sum(y for _,y in c))]+=1
                assert dict(e)==S[h],(mu,h)
        print('size',n,': Schur coefficients and hook formula agree')
    for n in range(2,7):
        for mu in parts(n):
            if mu[0]<=2:
                S=schur(mu); O=order(mu)
                for l in S:
                    o=defaultdict(int)
                    for w in words(l):
                        if yamanouchi(w): o[stats(mu,dict(zip(O,w)))]+=1
                    assert dict(o)==S[l],(mu,l)
    print('two-column rule: all shapes up to size 6')
    random.seed(1); cnt=0
    for mu in [m for n in range(2,6) for m in parts(n)]:
        O=order(mu); A=[a for a in range(-3,4) if a]
        for s in (itertools.product(A,repeat=len(O)) if len(O)<5 else (tuple(random.choice(A) for _ in O) for _ in range(3000))):
            s=dict(zip(O,s)); m=sum(x<0 for x in s.values())
            i,j=stats(mu,s,key1); assert i==triples(mu,s,key1); z=psi(mu,s); assert psi(mu,z)==s
            if z!=s:
                a,b=stats(mu,z,key1); k=sum(x<0 for x in z.values()); assert (i-m,j)==(a-k,b) and abs(k-m)==1
            i,j=stats(mu,s,key2); assert i==triples(mu,s,key2); z=phi(mu,s); assert phi(mu,z)==s
            if z!=s:
                a,b=stats(mu,z,key2); k=sum(x<0 for x in z.values()); assert (i,j-m)==(a,b-k) and abs(k-m)==1
            cnt+=1
    print('both cancellations checked on',cnt,'fillings')
    for _ in range(300):
        n=random.randint(1,8); b=sorted(random.uniform(0,3) for _ in range(n)); o=defaultdict(int)
        for w in itertools.product((1,2),repeat=n): o[(w.count(1),sum(w[i]>w[j] and b[j]-b[i]<1 for i in range(n) for j in range(i+1,n)))]+=1
        assert all(o.get((n-k,e),0)==v for (k,e),v in o.items())
    print('two-letter lemma: 300 random cases')
    # integral form: J_mu from the definition (power sums) against the sum over non-attacking fillings
    for n in range(1,5):
        T=chars(n); K=kostka_numbers(n); z=lambda r:prod(k**r.count(k)*factorial(r.count(k)) for k in set(r))
        for mu in parts(n):
            q,t=F(3,7),F(2,5); S=schur(mu); H={l:sum(v*q**a*t**-b for (a,b),v in S[l].items()) for l in S}
            p={r:sum(H[l]*T[l][r] for l in S)*prod(1-t**k for k in r)/z(r) for r in parts(n)}
            sc={l:sum(p[r]*T[l][r] for r in p) for l in S}; nm=sum(i*x for i,x in enumerate(mu))
            conj=tuple(sum(x>j for x in mu) for j in range(mu[0])); O=order(conj)
            for r in parts(n):
                want=t**nm*sum(sc[l]*K[l][r] for l in sc); got=0
                for w in words(r):
                    s=dict(zip(O,w))
                    if any(attacks(u,v) and s[u]==s[v] for u in O for v in O): continue
                    i,j=stats(conj,s); x=q**j*t**(nm-i)
                    for u in O: x*=(1-q**(leg(conj,u)+1)*t**(arm(conj,u)+1)) if u[0] and s[u]==s[(u[0]-1,u[1])] else 1-t
                    got+=x
                assert got==want,(mu,r)
        print('integral form, size',n,'agrees')
