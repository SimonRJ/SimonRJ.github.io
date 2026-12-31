from optimal import *

def parts(n,b):
    if not n:
        yield ();return
    for i in range(1,min(n,b)+1):
        for t in parts(n-i,i):yield (i,)+t

def test(p,n,kind):
    T=Action(n,p,kind); rank=T.t.rank
    def I(x):return transpose(x) if rank else decode(flip(encode(x,False)),False,n)
    def w(x):
        u=x.count(1)
        r=x[0]-len(x) if rank else (x[0] if not u else sum(i>u for i in x)-u)
        if kind.startswith('modified') and abs(r)==n-int(rank):
            return (1 if r>0 else -1)*(n-(2 if rank else p))
        return r
    X=set(parts(n,n))
    assert Counter(map(w,X))==T.a
    F={x:T.step(x) for x in X}
    assert set(F.values())==X
    for x,y in F.items():
        assert (w(y)-w(x))%p==1 and I(I(x))==x and w(I(x))==-w(x)
        assert F[I(y)]==I(x) and T.step(y,-1)==x
    W=jump=tv=e=0
    while X:
        x=y=next(iter(X)); weights=[]
        for _ in range(p):
            X.remove(y); weights.append(w(y)); y=F[y]
        assert y==x
        width=max(weights)-min(weights);W=max(W,width);e+=width>p-1
        jumps=[abs(v-weights[i-1]) for i,v in enumerate(weights)]
        jump=max(jump,max(jumps));tv+=sum(jumps)
    if kind=='crank' and n<p:
        assert (W,jump,tv)=={5:(8,6,24),7:(10,8,36),11:(12,12,40)}[p]
    else:
        expected=int(kind=='modified-crank' and p<n<2*p) if kind.startswith('modified') else (1 if n<p else
            2+int(n<2*p or (rank and n<3*p)))
        assert e==expected==sum(T.D.values()) and W==jump==(p+1 if e else p-1)
        assert tv==2*(p-1)*(len(F)//p+e)
    print(kind,p,n,len(F),W,jump,tv,e)
    return len(F)
if __name__=='__main__':
    total=0
    print('kind p n inputs spread jump variation exceptions')
    for p,r in [(5,4),(7,5),(11,6)]:
        for k in range(5 if p==5 else 4 if p==7 else 3):
            n=p*k+r
            if p<11:
                for kind in ('rank','modified-rank'):total+=test(p,n,kind)
            total+=test(p,n,'crank')
            total+=test(p,n,'modified-crank')
    print('Total inputs',total)
