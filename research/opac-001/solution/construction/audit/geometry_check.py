"""Independent hook-coordinate test. Pass Paper A's anc directory as the argument."""
import sys
sys.path.insert(0,sys.argv[1])
from strips import strip
from collections import Counter
def parts(n,m):
    if n==0:yield ();return
    for a in range(min(n,m),0,-1):
        for b in parts(n-a,a): yield (a,)+b
def hooks(x):
    d=[]
    while x:
        y=tuple(i-1 for i in x[1:] if i>1)
        d.append((x[0]-1-(y[0] if y else 0),len(x)-1-len(y)))
        x=y
    return d
def make(d):
    x=()
    for a,b in reversed(d):x=((x[0] if x else 0)+1+a,)+tuple(i+1 for i in x)+(1,)*b
    return x
def apply(d,p):
    for i,(a,b) in enumerate(d):
        l=a+b+1;left=0;right=l;blocks=[]
        while right-left>=2*p:
            blocks.extend([left,right-p]);left+=p;right-=p
        if right-left>=p and (right-left)%2:blocks.append((left+right-p)//2)
        for j in blocks:
            if j<=a<j+p:
                t=next(k-a for k in range(j,j+p) if (2*(k-a)-1)%p==0)
                return make(d[:i]+[(a+t,b-t)]+d[i+1:]),i+1
def run(n,p):
    cnt=Counter();tot=0;used=0;seen=set()
    for x in parts(n,n):
        tot+=1;d=hooks(x);assert x==make(d)
        a=apply(d,p);assert a==strip(x,p)
        if a is None:
            assert all(abs(i-j)<2*p for i,j in d)
            cnt[(x[0]-len(x))%p]+=1;continue
        y,i=a;used+=1
        assert y not in seen and sum(y)==n
        seen.add(y)
        assert (y[0]-len(y)-x[0]+len(x))%p==1
        loss=sum(max(r-s,0) for r,s in zip(x,y+(0,)*len(x)))
        assert loss in (i*(p//2),i*(p//2+1))
        flip=lambda z:make([(b,a) for a,b in hooks(z)])
        assert apply(hooks(flip(y)),p)[0]==flip(x)
    assert len({cnt[i] for i in range(p)})==1
    print(n,p,tot,used,tot-used)
    return tot
print('size modulus total selected residual')
print('total',sum(run(n,p) for p in (5,7) for n in range((p+3)//2,46,p)))
