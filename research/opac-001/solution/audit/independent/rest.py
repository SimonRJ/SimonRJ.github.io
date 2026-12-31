import collections,itertools,math
from functools import lru_cache
from fractions import Fraction as Fr
def parts(n,m=None):
    if m is None:m=n
    if n==0:yield ();return
    for a in range(min(n,m),0,-1):
        for r in parts(n-a,a):yield (a,)+r
conj=lambda x:tuple(sum(1 for a in x if a>i) for i in range(x[0])) if x else ()
R=lambda x:x[0]-len(x) if x else 0
# ---------- Ferrers boundary map from the text
def make(p,n):
    d=2*n+1
    @lru_cache(None)
    def C(a,b,s,e):
        if a==0:return int(s%p==0)
        if b==0:return 0
        return C(a,b-1,s%p,e)+(C(a-b,b,(s+1-e*b)%p,0) if b<=a else 0)
    def step(st,bit):
        if st is None:return None
        a,b,s,e=st
        if a==0:return st if bit==0 else None
        if b==0:return None
        if bit==0:return (a,b-1,s,e)
        return (a-b,b,(s+1-e*b)%p,0) if b<=a else None
    val=lambda st:0 if st is None else C(*st)
    def word(x):
        w=[];b=n
        for r in x:
            w+=[0]*(b-r)+[1];b=r
        return w+[0]*(d-len(w))
    def dec(w):
        b=n;x=[];a=n
        for t in w:
            if a==0:break
            if t:x.append(b);a-=b
            else:b-=1
        return tuple(x)
    stats=[0,0]
    def transfer(r,t,x):
        w=word(x);us=[(n,n,r%p,1)]
        for b in w:us.append(step(us[-1],b))
        assert val(us[-1])==1
        # sibling values for sweeps
        col=[val(u) for u in us];v=(n,n,t%p,1);out=[]
        for _ in range(d):
            for j in(1,0):
                v2=step(v,j);new=[val(v2)]
                for i,b in enumerate(w):
                    m=col[i];X=col[i+1];Y=new[i];stats[0]+=1
                    new.append(0 if m==0 else X*Y//m if b==j else -(-X*Y//m))
                if new[-1]:break
            col=new;v=v2;out.append(j)
        assert col[-1]==1;return dec(out)
    return transfer,C,val,step
for p,ns in((5,(4,9,14,19)),(7,(5,12,19))):
    h=(p-1)//2
    for n in ns:
        tr,C,val,step=make(p,n);A=list(parts(n));B={}
        cl=collections.defaultdict(list)
        for x in A:cl[R(x)%p].append(x)
        for x in cl[0]:
            B[0,x]=x
            for i in range(1,h+1):
                y=tr(0,i,x);assert R(y)%p==i and tr(i,0,y)==x;B[i,x]=y
        for x in cl[0]:
            for i in range(1,h+1):B[-i%p,x]=conj(B[i,conj(x)])
        Bi={(i,y):x for (i,x),y in B.items()};assert len(Bi)==len(A)
        gg={x:B[(R(x)+1)%p,Bi[R(x)%p,x]] for x in A}
        assert sorted(gg.values())==sorted(A)
        for x in A:
            y=x;o=[x]
            for _ in range(p-1):y=gg[y];o.append(y)
            assert gg[y]==x and len({R(z)%p for z in o})==p and conj(gg[conj(gg[x])])==x
        if n==9:assert gg[7,2]==(2,2,2,1,1,1);y=(7,2);q=[]
        if n==9:
            for _ in range(5):q.append(R(y));y=gg[y]
            print('size 9 ranks',q)
        if (p,n)==(7,12):
            y=(4,4,4);q=[]
            for _ in range(7):q.append(R(y));y=gg[y]
            print('size 12 ranks',q)
        if n>=9:
            L=sorted(cl[0]);assert any(gg[L[i]]>gg[L[j]] for i in range(len(L)) for j in range(i+1,len(L)))
        for (P0,trip,x,w1,w2) in((( 5,14),(0,2,4),(7,7),(3,3,3)+(1,)*5,(4,4,3,3)),((7,12),(1,0,5),(4,4,4),(6,3,1,1,1),(5,5,1,1))):
            if (p,n)==P0:
                a,b,c=trip
                def end(a,b,c,x):# T_ab x = T_cb z, w = T_ca z
                    return tr(c,a,tr(b,c,tr(a,b,x)))
                assert end(a,b,c,x)==w1 and end(a,c,b,x)==w2;print('incompatible keys example',P0,'ok')
        if n==9:
            v=(9,9,1,1);z=[val(v)]
            for _ in range(7):v=step(v,0);z.append(val(v))
            assert z==[6,6,5,5,5,4,2,1]
print('Ferrers cycles ok')
# ---------- ten-cores
def is10(x):
    l=len(x);s={x[i]+l-1-i for i in range(l)};return all(b-10 in s for b in s if b>=10)
def kappa(x,n):
    r=[0]*5
    for i,a in enumerate(x):
        for j in range(a):r[(j-i)%5]+=1
    N=[r[i]-r[(i+1)%5] for i in range(5)]
    # solve: n0=a0+a4,n1=-a0+a1+a4,n2=-a1+a2,n3=-a2+a3-a4,n4=-a3-a4, sum=1
    # a0=n0-a4;a1=n1+n0-2a4;a2=n2+a1;a3=-n4-a4 ; sum: 
    c=[N[0],N[1]+N[0],N[2]+N[1]+N[0],-N[4]];k=[-1,-2,-2,-1]
    q=Fr(1-sum(c),1+sum(k));assert q.denominator==1
    a=[c[i]+k[i]*int(q) for i in range(4)]+[int(q)]
    assert N[3]==-a[2]+a[3]-a[4];return sum(i*v for i,v in enumerate(a))
neg=[]
for n in range(4,35,5):
    a=collections.defaultdict(collections.Counter)
    for x in parts(n):
        if is10(x):
            j=sum((1 if (i+k)%2==0 else -1) for i,v in enumerate(x) for k in range(v));a[j][kappa(x,n)]+=1
    for j,c in a.items():
        lo,hi=min(c),max(c);q={}
        for i in range(lo,hi+6):q[i]=q.get(i-5,0)+c[i]-c[i-1]
        assert all(q[i]==0 for i in range(hi-3,hi+6))
        neg+=[(n,j,i,v) for i,v in q.items() if v<0]
        if (n,j)==(34,0):print('row',[q.get(i,0) for i in range(-6,7)],lo,hi)
        if (n,j)==(24,0):print('c0 at 24',q[0])
print('negative coefficients',neg)
