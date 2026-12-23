"""Checks for the Stanley-11B explanation: the forms, their differentials and the divided difference on forms."""
import itertools
from stanley_11b import inv, C, admissible
def add(o,k,c):
    o[k]=o.get(k,0)+c
def clean(o): return {k:c for k,c in o.items() if abs(c)>1e-9}
def lin(*ts):
    o={}
    for c,f in ts:
        for k,x in f.items(): add(o,k,c*x)
    return clean(o)
def norm(L):
    if len(set(L))<len(L): return 0,None
    s=1
    for i in range(len(L)):
        for j in range(i+1,len(L)):
            if L[i]>L[j]: s=-s
    return s,tuple(sorted(L))
def wedge(f,g):
    o={}
    for a,c in f.items():
        for b,e in g.items():
            s,k=norm(a+b)
            if s: add(o,k,s*c*e)
    return clean(o)
def derive(f,img,odd):
    o={}
    for k,c in f.items():
        for p,g in enumerate(k):
            for m,x in img(g):
                s,q=norm(k[:p]+m+k[p+1:])
                if s: add(o,q,s*c*x*((-1)**p if odd else 1))
    return clean(o)
def d(f,n): return derive(f,lambda g:[(((g[0],c),(c,g[1])),1) for c in range(1,n+1) if c not in g],True)
def ad(a,b):
    def img(g):
        r=[]
        if b==g[0] and a!=g[1]: r.append((((a,g[1]),),1))
        if a==g[1] and b!=g[0]: r.append((((g[0],b),),-1))
        return r
    return img
def act(f,a,b): return derive(f,ad(a,b),False)
def kappa(f,g):
    return clean({k[:k.index(g)]+k[k.index(g)+1:]:c*(-1)**k.index(g) for k,c in f.items() if g in k})
def Pi(f,i):
    k=1
    while k<6:
        f=lin((1,f),(-1/(k*(k+1)),act(act(f,i+1,i),i,i+1))); k+=1
    return f
def D(f,i): return Pi({k:c/1j for k,c in kappa(kappa(f,(i+1,i)),(i,i+1)).items()},i)
def sq(z):
    p=len(next(iter(z))); u=1j**(p*p); o={}
    for S,a in z.items():
        for T,b in z.items():
            s,k=norm(tuple((y,x) for x,y in S)+T)
            if s: add(o,k,s*u*a*b)
    return clean(o)
def s(w): return lin(*[(float(q),sq(z)) for _,z,q in admissible(w)])
def omega(j,n):
    o={}
    for a in range(1,n+1):
        if a!=j: o=lin((1,o),((1 if a>j else -1),sq({((min(a,j),max(a,j)),):1})))
    return o
if __name__=='__main__':
    for n in (3,4,5):
        for i in range(1,n):
            Om=lambda a,b:clean({norm(((a,c),(c,b)))[1]:norm(((a,c),(c,b)))[0] for c in range(1,n+1) if c not in (i,i+1)})
            det=lin((1,wedge(Om(i,i),Om(i+1,i+1))),(-1,wedge(Om(i,i+1),Om(i+1,i))))
            chi=wedge({((i,i+1),):1},Om(i+1,i))
            assert not lin((1,wedge(omega(i,n),omega(i+1,n))),(1,det),(1,d(chi,n)))
            assert not d(det,n) and not act(det,i,i+1) and not act(det,i+1,i)
            assert D(omega(i,n),i)=={():1}
    print('identity for neighbouring forms: n = 3, 4, 5')
    c=0
    for n in (3,4):
        for w in itertools.permutations(range(1,n+1)):
            f=s(w) ; assert not d(f,n)
            for i in range(1,n):
                g=D(f,i)
                if w[i-1]<w[i]: assert not g
                else:
                    y=list(w); y[i-1],y[i]=y[i],y[i-1]; y=tuple(y)
                    assert not lin((C(w),g),(-C(y),s(y)))
                c+=1
    print('closed forms and recursion:',c,'cases')
