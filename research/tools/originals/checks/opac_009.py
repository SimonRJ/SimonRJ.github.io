"""Check the identities and examples on the OPAC-009 page. The finite test of the theorem itself is research/opac/opac-009/check-opac-009.py."""
from collections import Counter
from itertools import combinations
from fractions import Fraction
def pol(p):
    """One factor as a polynomial in h_1,h_2,...: a dictionary from sorted index tuples to numbers."""
    if len(p)==1: return {(p[0],):1}
    a,b=p; r=Counter({(b,a):1}); r[tuple(sorted(i for i in (a+1,b-1) if i))]-=1
    return {k:v for k,v in r.items() if v}
def mul(f,g):
    r=Counter()
    for x,u in f.items():
        for y,v in g.items(): r[tuple(sorted(x+y))]+=u*v
    return {k:v for k,v in r.items() if v}
def prod(A):
    r={():1}
    for p in A: r=mul(r,pol(p))
    return r
def add(f,g):
    r=Counter(f)
    for k,v in g.items(): r[k]+=v
    return {k:v for k,v in r.items() if v}
def cross(p,q):
    if len(p)==len(q)==1: return True
    if len(p)==1: p,q=q,p
    if len(q)==1: return p[0]>p[1] and p[0]>=q[0]>=p[1]
    return any(a>d>=b>e for (a,b),(d,e) in ((p,q),(q,p)))
def split(p,q):
    """Two positive products that add up to s_p s_q when the members interlace."""
    if len(p)==len(q)==1:
        c,d=max(p[0],q[0]),min(p[0],q[0]); return [((c,d),),((c+1,),(d-1,)) if d>1 else ((c+1,),)]
    if len(p)==1: p,q=q,p
    a,b=p
    if len(q)==1:
        c=q[0]
        if c<a: return [((a,),(c,b)), ((b-1,),(a,c+1)) if b>1 else ((a,c+1),)]
        return [((a,a),(b,)),((a+1,),(a-1,b))]
    if not p[0]>q[0]>=p[1]>q[1]: p,q=q,p
    (a,b),(d,e)=p,q
    return [((b-1,e),(a,d+1)),((a,e),(d,b))]
def sets(n,least=(0,)):
    if n==0: yield (); return
    for a in range(1,n+1):
        for p in [(a,)]+[(a,b) for b in range(1,a+1) if a+b<=n]:
            if p>=least:
                for r in sets(n-sum(p),p): yield (p,)+r
nested=lambda A:not any(cross(p,q) for p,q in combinations(A,2))
M=9
for a in range(1,M):
    for b in range(1,a+1):
        for q in [(c,) for c in range(1,M)]+[(d,e) for d in range(1,M) for e in range(1,d+1)]:
            if cross((a,b),q):
                x,y=split((a,b),q); assert prod(((a,b),q))==add(prod(x),prod(y)),(a,b,q)
                assert sorted(x)!=sorted(((a,b),q))!=sorted(y)
    for c in range(1,a+1):
        x,y=split((a,),(c,)); assert prod(((a,),(c,)))==add(prod(x),prod(y))
print('splitting identities hold for all interlacing members with parts up to',M-1)
for n in range(1,11):
    S=list(sets(n)); print('degree',n,'products',len(S),'nested',sum(map(nested,S)))
# Growth-rate formula: s_(a,b) = h_a h_b (1 - exp(d(a+1)-d(b))) on h_k = exp(d(1)+...+d(k)), here with powers of 2.
d=[None,3,1,1,1,-2,-3,-5,-6]; h=[Fraction(1)]
for k in range(1,9): h.append(h[-1]*Fraction(2)**d[k])
for a in range(1,8):
    for b in range(1,a+1):
        v=h[a]*h[b]-h[a+1]*h[b-1]; assert v==h[a]*h[b]*(1-Fraction(2)**(d[a+1]-d[b])); assert (v==0)==(2<=b<=a<=3)
print('flat growth on 2,3,4 kills exactly the pairs inside [2,3]')
A=[(5,4),(3,),(2,1)]; B=[(4,4),(4,),(2,1)]
print('example nested',nested(A),nested(B),sorted(sum(A,()),reverse=True),sorted(sum(B,()),reverse=True))
