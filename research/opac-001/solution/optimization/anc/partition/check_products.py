from collections import Counter
L=70
def sg(i): return -1 if i%2 else 1
def rankSeries():
    C=Counter({(0,0):1})
    tab=Counter({(0,0):1})
    for m in range(1,L+1):
        for e in range(m,L+1):
            for l in range(1,e+1):
                w=tab[e-m,l-1]
                if w:
                    tab[e,l]+=w
                    C[e,m-l]+=w
    return C
Cr=rankSeries()
for k,mix in [(1,False),(2,False),(3,False),(1,True),(2,True)]:
    d=3-k if mix else 1
    scale=k if mix else 1
    copies=2 if k==3 else 1
    lhs=Counter();theta=Counter();rhs=Counter()
    for (e,i),z in Cr.items():
        if d*e>L: continue
        for j in range(k):lhs[d*e,i+j]+=copies*z
        for m in range(-L,L+1):
            n=d*e+scale*m*(m-1)//2
            if n<=L:theta[n,i+k*m]+=copies*sg(m)*z
    for j in range(scale,L+1,scale):
        for power in (0,k,-k):
            for (e,i),z in list(lhs.items()):
                if e+j<=L and z:lhs[e+j,i+power]-=z
    if mix:
        for b in range(L+1):
            for i in range(-k*b,k*b+k):
                m=b*(3*b+1)//2-i*i if k==1 else 3*b*b+2*b-i*(i-1)//2
                for t in range(2):
                    e=m+t*(2*b+1)
                    if e<=L:rhs[e,i]+=sg(i+t if k==1 else b)
    else:
        for a in range(-L-1,L+2):
            for b in range(-L-1,L+2):
                if (a<0)==(b<0):
                    e=(a*a+4*a*b+b*b+a+b)//2
                    if e<=L:
                        powers={1:(a-b,),2:(a+2*b+1,-a-2*b),3:(2+3*(a+b),-3*(a+b))}[k]
                        for i in powers:rhs[e,i]+=sg(a+b+(a<0))
                if k==3:
                    e=(3*a*a+3*b*b+a+b)//2
                    if e<=L:
                        for i in (1+3*(a-b),1+3*(a-b),2+3*(a+b),-3*(a+b)):rhs[e,i]+=sg(a+b)
    assert lhs==rhs
    delta=rhs.copy()
    for (e,i),z in rhs.items():delta[e,i+1]-=z
    assert delta==theta
    print(k,mix,L,'OK',sum(x!=0 for x in lhs.values()))
