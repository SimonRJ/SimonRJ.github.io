from decimal import Decimal as De,getcontext
getcontext().prec=40
import sys;sys.path.insert(0,'.')
def parts(n,m=None):
    if m is None:m=n
    if n==0:yield ();return
    for a in range(min(n,m),0,-1):
        for r in parts(n-a,a):yield (a,)+r
conj=lambda x:tuple(sum(1 for a in x if a>i) for i in range(x[0])) if x else ()
def dec(x):
    D=sum(1 for i,a in enumerate(x) if a>i);c=conj(x)
    A=x[:D];B=c[:D];g=lambda v,i:(v[i] if i<D else D)
    return D,[g(A,i)-g(A,i+1) for i in range(D)],[g(B,i)-g(B,i+1) for i in range(D)]
def enc(D,a,b):
    top=[D+sum(a[i:]) for i in range(D)];left=[D+sum(b[i:]) for i in range(D)]
    return tuple(top)+tuple(conj(tuple(v for v in (l-D for l in left) if v)))
def blocks(L,p):
    k=L//(2*p);bl=[i*p for i in range(k)]+[L-(i+1)*p for i in range(k)];u=L-2*k*p
    if u%2 and u>=p:bl.append(k*p+(u-p)//2)
    return sorted(bl)
def sel(x,p):
    D,a,b=dec(x)
    for i in range(D):
        for j in blocks(a[i]+b[i]+1,p):
            if j<=a[i]<j+p:return i,j,D,a,b
def S(x,p,s=1):
    h=(p-1)//2;q=sel(x,p)
    if q is None:return None
    i,j,D,a,b=q;n=j+(a[i]-j+s*(h+1))%p;b[i]+=a[i]-n;a[i]=n;return enc(D,a,b),i+1
R=lambda x:x[0]-len(x)
diff=lambda x,y:sum(max(0,a-(y[i] if i<len(y) else 0)) for i,a in enumerate(x))
for p,ns in((5,(4,9,14,19,24)),(7,(5,12,19,26))):
    h=(p-1)//2
    for n in ns:
        u=0
        for x in parts(n):
            assert enc(*dec(x))==x
            s=S(x,p)
            if s is None:assert S(conj(x),p) is None;continue
            u+=1;y,i=s;assert sum(y)==n and (R(y)-R(x)-1)%p==0 and diff(x,y) in(h*i,(h+1)*i)
            assert S(y,p,-1)[0]==x and conj(S(conj(y),p)[0])==x
            z=x
            for _ in range(p):z=S(z,p)[0]
            assert z==x
        print(p,n,'selected',u)
assert S((5,1,1,1,1),5)[0]==(3,)+(1,)*6
def series(p,n):
    tot=[0]*(n+1);cur=[1]+[0]*n;full=[0]*(n+1);cf=[1]+[0]*n;D=0
    def r(L):
        u=L%(2*p);return u-(p if u>=p and u%2 else 0)
    while D*D<=n:
        for k in range(n+1-D*D):tot[k+D*D]+=cur[k];full[k+D*D]+=cf[k]
        D+=1;nx=[0]*(n+1)
        for s in range(n//D+1):
            c=r(s+1)
            if c:
                for k in range(n+1-s*D):nx[k+s*D]+=c*cur[k]
        cur=nx
        for _ in range(2):
            for k in range(D,n+1):cf[k]+=cf[k-D]
    return tot,full
for p,n in((5,54),(5,254),(5,504),(7,75),(7,355),(7,705)):
    t,f=series(p,n);print(p,n,round(100-De(100)*t[n]/f[n],4))
t,f=series(5,24);print('residual at 24',t[24],f[24])
# cost polynomial leading term
from fractions import Fraction
def bound(N):
    m=(N+1)**2;S_=3*(N+1)**4;C=m*(S_+3)+1
    E=1+N*(2*N+2)+9*N+10+2*(2+N*(4*N+6))+2+N*(5*N+8);U=E+4*(N+1)+(N+1)*(C+m+1)+C+1
    Db=(2*N+3)*((6*(2*N+1)+1)*(2*(N+2)+4)+1)
    return N+1+2*(S_+N*S_*C)+(N+2)*C+Db+2*U+4*(2*N+3)+3
print('lead',float(Fraction(bound(10**9),10**99)))
