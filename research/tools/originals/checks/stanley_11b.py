"""Checks for the Stanley-11B explanation: the sum-of-squares formula against divided differences."""
import itertools, random, sys
from fractions import Fraction as F
from math import prod
from functools import lru_cache
def inv(w): return tuple((i+1,j+1) for i in range(len(w)) for j in range(i+1,len(w)) if w[i]>w[j])
def C(w): return prod(w[i-1]-w[j-1] for i,j in inv(w))
def defect(S,n):
    S=set(S); return sum(({(i,j),(j,k),(i,k)}&S) in ({(i,j),(j,k)},{(i,k)}) for i,j,k in itertools.combinations(range(1,n+1),3))
def norm(L):
    if len(set(L))<len(L): return 0,None
    s=1; L=list(L)
    for i in range(len(L)):
        for j in range(i+1,len(L)):
            if L[i]>L[j]: s=-s
    return s,tuple(sorted(L))
def theta(a,b,z):
    o={}
    for S,c in z.items():
        for k,(p,q) in enumerate(S):
            if b==p: r,e=(a,q),1
            elif a==q: r,e=(p,b),-1
            else: continue
            s,T=norm(S[:k]+(r,)+S[k+1:])
            if s: o[T]=o.get(T,0)+s*e*c
    return {T:c for T,c in o.items() if c}
@lru_cache(None)
def admissible(w):
    n=len(w); out=[]; pairs=list(itertools.combinations(range(1,n+1),2))
    todo=[((),{inv(w):1},F(1))]
    while todo:
        g,z,q=todo.pop(); out.append((g,z,q))
        for ab in pairs:
            y=theta(*ab,z)
            if not y: continue
            t={defect(S,n) for S in y}; assert len(t)==1; t=t.pop()
            assert t>0
            todo.append(((ab,)+g,y,q/t))
    return out
def terms(u,v,w):
    n=len(u); top=n*(n-1)//2; R=[]
    for g1,z1,q1 in admissible(u):
        for g2,z2,q2 in admissible(v):
            zz={}
            for S,a in z1.items():
                for T,b in z2.items():
                    s,U=norm(S+T)
                    if s: zz[U]=zz.get(U,0)+s*a*b
            if not zz: continue
            for g3,z3,q3 in admissible(w):
                d=0
                for S,a in zz.items():
                    for T,b in z3.items():
                        s,U=norm(S+T)
                        if s: d+=s*a*b
                if d: R.append((g1,g2,g3,q1*q2*q3,d))
    return R
def A(u,v,w):
    return F(C(u)*C(v)*C(w),C(tuple(range(len(u),0,-1))))*sum(q*d*d for *_,q,d in terms(u,v,w))
# polynomials
def dd(f,i):
    o={}
    for e,c in f.items():
        a,b=e[i],e[i+1]
        if a==b: continue
        s=1 if a>b else -1; a,b=max(a,b),min(a,b)
        for k in range(a-b):
            g=e[:i]+(a-1-k,b+k)+e[i+2:]; o[g]=o.get(g,0)+s*c
    return {e:c for e,c in o.items() if c}
@lru_cache(None)
def schub(w):
    n=len(w)
    for i in range(n-1):
        if w[i]<w[i+1]:
            y=list(w); y[i],y[i+1]=y[i+1],y[i]; return tuple(dd(dict(schub(tuple(y))),i).items())
    return ((tuple(range(n-1,-1,-1)),1),)
def mul(f,g):
    o={}
    for a,c in f.items():
        for b,d in g.items():
            e=tuple(x+y for x,y in zip(a,b)); o[e]=o.get(e,0)+c*d
    return o
def true(u,v,w):
    f=mul(mul(dict(schub(u)),dict(schub(v))),dict(schub(w))); n=len(u)
    # full symmetrizer: signed count of permuted staircases
    tot=0
    for p in itertools.permutations(range(n)):
        c=f.get(p)
        if c: tot+=c*(-1)**sum(p[i]<p[j] for i in range(n) for j in range(i+1,n))
    return tot
if __name__=='__main__':
    for n in (3,4):
        P=list(itertools.permutations(range(1,n+1))); N=n*(n-1)//2; cnt=nz=0
        for u,v,w in itertools.combinations_with_replacement(P,3):
            if len(inv(u))+len(inv(v))+len(inv(w))==N:
                a,t=A(u,v,w),true(u,v,w); assert a==t,(u,v,w,a,t); cnt+=1; nz+=t>0
        print('n',n,'triples',cnt,'nonzero',nz)
    n=5;P=list(itertools.permutations(range(1,6)));random.seed(5);cnt=nz=0
    P=[p for p in P if len(inv(p))>=2 and len(admissible(p))<60]
    while cnt<120:
        u,v,w=(random.choice(P) for _ in range(3))
        if len(inv(u))+len(inv(v))+len(inv(w))==10:
            a,t=A(u,v,w),true(u,v,w); assert a==t,(u,v,w,a,t); cnt+=1; nz+=t>0
    print('n 5 triples',cnt,'nonzero',nz)
