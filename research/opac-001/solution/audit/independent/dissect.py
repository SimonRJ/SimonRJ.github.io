"""Exact checks in F_l[[q]] (l prime, l=1 mod 35) of Appendices C, D, E."""
import numpy as np
NQ=420
l=next(x for x in range(10**6+1,10**7) if x%35==1 and all(x%d for d in range(2,int(x**.5)+1)))
def root(p):
    for g in range(2,100):
        z=pow(g,(l-1)//p,l)
        if z!=1:return z
def mul(a,b):
    r=np.zeros(NQ,dtype=np.int64)
    for i in np.nonzero(a)[0]:r[i:]=(r[i:]+int(a[i])*b[:NQ-i])%l
    return r
def one():
    r=np.zeros(NQ,dtype=np.int64);r[0]=1;return r
def mono(e,c=1):
    r=np.zeros(NQ,dtype=np.int64)
    if e<NQ:
        assert e>=0;r[e]=c%l
    return r
def divb(a,c,e):# a/(1-c q^e)
    r=a.copy()
    if e==0:return r*pow((1-c)%l,-1,l)%l
    for i in range(e,NQ):r[i]=(r[i]+c*r[i-e])%l
    return r
def inv(a):
    c=pow(int(a[0]),-1,l);r=np.zeros(NQ,dtype=np.int64);r[0]=c
    for i in range(1,NQ):r[i]=(-c*int(np.dot(a[1:i+1]%l,r[i-1::-1][:i]%l)%l))%l
    return r
def Rank(c,e,s):
    """R(c q^e , q^s)"""
    tot=one();cur=one();n=0;ci=pow(c,-1,l)
    while True:
        n+=1
        if s*(2*n-1)>=NQ:break
        cur=divb(divb(cur,c,e+s*n),ci,s*n-e)
        cur=np.concatenate([np.zeros(s*(2*n-1),dtype=np.int64),cur[:NQ-s*(2*n-1)]])
        tot=(tot+cur)%l
    return tot
def proj(a,i,p):
    r=np.zeros(NQ,dtype=np.int64);r[i::p]=a[i::p];return r
def shift(a,k):
    if k>=0:return np.concatenate([np.zeros(k,dtype=np.int64),a[:NQ-k]])
    assert not a[:-k].any();return np.concatenate([a[-k:],np.zeros(-k,dtype=np.int64)])
T=lambda n:n*(n-1)//2
for p in(7,5):
    z=root(p);c=lambda r:(pow(z,r,l)+pow(z,-r,l))%l;d=lambda r:(pow(z,r,l)-pow(z,-r,l))%l
    s=p*p
    E=one()
    for n in range(1,NQ//s+1):E=(E-shift(E,s*n))%l
    def j(r):
        v=np.zeros(NQ,dtype=np.int64)
        for n in range(-60,61):
            e=p*r*n+s*T(n)
            if 0<=e<NQ:v[e]+=(-1)**n
        return v%l
    J={r:j(r) for r in(1,2,3)};E2=mul(E,E)
    f=lambda num,den:mul(num,inv(den))
    def Mk(r):
        v=divb(Rank(1,p*r,s),1,p*r)
        # direct Durfee form
        w=np.zeros(NQ,dtype=np.int64);cur=divb(one(),1,p*r);n=0
        while s*n*n<NQ:
            w=(w+shift(cur,s*n*n))%l;n+=1;cur=divb(divb(cur,1,p*r+s*n),1,s*n-p*r)
        assert (v==w).all()
        if (p==7 and r>1) or p==5:v=(v-one())%l
        return v
    R=Rank(z,0,1);Ri=[proj(R,i,p) for i in range(p)]
    if p==7:
        F=[((c(1)-1)*f(mul(E2,J[3]),mul(J[1],J[2]))+(2-c(1))*Mk(1)),
         shift(f(E2,J[1]),1), c(1)*shift(f(mul(E2,J[2]),mul(J[1],J[3])),2)+(c(1)-c(2))*shift(Mk(3),-5),
         (1+c(2))*shift(f(E2,J[2]),3), -c(2)*shift(f(E2,J[3]),4), 0*E,
         -(1+c(3))*shift(f(mul(E2,J[1]),mul(J[2],J[3])),6)+(c(2)-c(3))*shift(Mk(2),-1)]
    else:
        F=[f(mul(E2,J[2]),mul(J[1],J[1]))+pow(d(2),2,l)*Mk(1),shift(f(E2,J[1]),1),c(1)*shift(f(E2,J[2]),2),
         -c(1)*shift(f(mul(E2,J[1]),mul(J[2],J[2])),3)+d(1)*d(2)%l*shift(Mk(2),-2),0*E]
    lim=NQ-60
    for i in range(p):
        ok=((F[i]-Ri[i])%l)[:lim].any()==False
        print(p,'R_%d'%i,'ok' if ok else 'MISMATCH');assert ok
# mixed-base expansions
z=12345
for k in(1,2):
    dd=3-k;zi=pow(z,-1,l)
    zk=pow(z,k,l);zki=pow(zk,-1,l)
    g=Rank(z,0,dd)*((1-zk)*pow(1-z,-1,l)%l)%l
    for n in range(1,NQ//k+1):
        for cc in(1,zk,zki):g=(g-cc*shift(g,k*n))%l
    h=np.zeros(NQ,dtype=np.int64)
    for b in range(0,40):
        for i in(range(-b,b+1) if k==1 else range(-2*b,2*b+2)):
            e=b*(3*b+1)//2-i*i if k==1 else 3*b*b+2*b-T(i)
            co=(-1)**(i if k==1 else b)*pow(z,i,l);assert e>=0
            if e<NQ:h[e]=(h[e]+co)%l
            if e+2*b+1<NQ:h[e+2*b+1]=(h[e+2*b+1]+(-co if k==1 else co))%l
    assert not ((g-h)%l).any();print('mixed',k,'ok to q^',NQ)
print('prime',l,'order',lim)
