"""Checks for the OPAC-020B page: hook restriction coefficients and Specht polynomials."""
from itertools import permutations,product
from fractions import Fraction as F
from math import comb,factorial
from collections import Counter,defaultdict
def parts(n,m=None):
    m=m or n
    if n==0: yield ();return
    for a in range(min(n,m),0,-1):
        for r in parts(n-a,a): yield (a,)+r
def z(al):
    c=Counter(al);r=1
    for i,a in c.items(): r*=i**a*factorial(a)
    return r
def poly_mul(p,q):
    r=defaultdict(int)
    for a,x in p.items():
        for b,y in q.items(): r[tuple(i+j for i,j in zip(a,b))]+=x*y
    return r
def sgn(s): return (-1)**sum(s[i]>s[j] for i in range(len(s)) for j in range(i+1,len(s)))
from functools import lru_cache
@lru_cache(None)
def pw(al,d):
    p={(0,)*d:1}
    for i in al: p=poly_mul(p,{tuple(i if j==k else 0 for j in range(d)):1 for k in range(d)})
    return dict(p)
@lru_cache(None)
def chi(mu,al):
    d=len(mu);p=pw(al,d);t=0
    for s in permutations(range(d)):
        e=tuple(mu[s[i]]-s[i]+i for i in range(d))
        t+=sgn(s)*p.get(e,0)
    return t
def H(al,k):
    p=[1]+[0]*k
    for i in al:
        for j in range(i,k+1): p[j]+=p[j-i]
    return p[k]
def E(al,l):
    p=[1]+[0]*l
    for i in al:
        for j in range(l,i-1,-1): p[j]+=(-1)**(i-1)*p[j-i]
    return p[l]
def hook(al,k,l): return sum((-1)**j*H(al,k+1+j)*E(al,l-j) for j in range(l+1))
def r_true(mu,k,l):
    n=sum(mu);return sum(F(chi(mu,al)*hook(al,k,l),z(al)) for al in parts(n))
# letters: blue r = 2r, red r = 2r+1
def tableaux(mu,maxw):
    cells=[(i,j) for i,a in enumerate(mu) for j in range(a)]
    T={}
    def go(c,w):
        if c==len(cells): yield dict(T);return
        i,j=cells[c];lo=0
        if j: v=T[i,j-1];lo=max(lo,v+(v&1))
        if i: v=T[i-1,j];lo=max(lo,v+(not v&1))
        v=lo
        while w+v//2<=maxw:
            T[i,j]=v;yield from go(c+1,w+v//2);v+=1
        T.pop((i,j),None)
    yield from go(0,0)
def last(T,mu): return [T[len(mu)-1,j] for j in range(mu[-1])]
def on(T,mu):
    """the marked cell of the last row is red"""
    R=last(T,mu);m=R[-1]
    if m&1: return True
    f=R.index(m);return f>0 and R[f-1]==m-1
bad=0;ok=0;first=None
for n in range(1,7):
    for mu in parts(n):
        W=4;c=Counter();lit=Counter()
        for T in tableaux(mu,W):
            red=sum(v&1 for v in T.values());w=sum(v//2 for v in T.values())
            if on(T,mu): c[red,w]+=1
            if last(T,mu)[-1]&1: lit[red,w]+=1
        for k in range(0,W+1):
            for l in range(0,4):
                r=r_true(mu,k,l);assert r==c[l+1,k],(mu,k,l,r,c[l+1,k]);ok+=1
                if r!=lit[l+1,k]:
                    bad+=1;first=first or (mu,k,l,int(r),lit[l+1,k])
print('marked-cell rule agrees in',ok,'cases; printed wording (last entry red) differs in',bad,'first',first)
# Specht polynomials: coefficient formula in two or three lower rows
def specht(mu,xs):
    d=len(mu);p={(0,)*d:1};N=sum(mu)+d*d
    for i,x in xs.items():
        for _ in range(x): p=poly_mul(p,{**{(0,)*d:1},**{tuple(i if a==b else 0 for a in range(d)):1 for b in range(d)}})
    t=0
    for s in permutations(range(d+1)):
        e=[mu[i-1]-i+s[i] for i in range(1,d+1)]
        t+=sgn(s)*p.get(tuple(e),0)
    return t
cnt=0
for size in range(1,5):
    for mu in parts(size):
        for n in range(size+mu[0],size+mu[0]+3):
            for al in parts(n):
                assert specht(mu,Counter(al))==chi((n-size,)+mu,al);cnt+=1
print('Specht polynomial formula agrees in',cnt,'cases')
for n in (3,4):
    print(n,{(k,l):[(mu,int(r_true(mu,k,l))) for mu in parts(n)] for k in range(3) for l in range(2)})
