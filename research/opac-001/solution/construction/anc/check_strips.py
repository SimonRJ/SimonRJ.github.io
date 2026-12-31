from strips import *
def parts(n,k):
    if not n:yield ();return
    for i in range(1,min(n,k)+1):
        for tail in parts(n-i,i):yield (i,)+tail
def check(n,p,real=False):
    xs=list(parts(n,n))
    R=lambda x:(x[0]-len(x))%p
    fibres=[[] for _ in range(p)]
    for x in xs:fibres[R(x)].append(x)
    indices={x:i for f in fibres for i,x in enumerate(f)}
    def mock(x,p,b):return fibres[(R(x)+(-1 if b else 1))%p][indices[x]]
    update=signed if real else mock
    F={x:hybrid(x,p,wire=update) for x in xs}
    active=0
    for x,y in F.items():
        assert R(y)==(R(x)+1)%p and F[J(y)]==J(x)
        z=x
        for _ in range(p):z=F[z]
        assert z==x
        if strip(x,p):active+=1
    print(p,n,len(xs),active,len(xs)-active,'signed' if real else 'test bijection')
if __name__=='__main__':
    print('p n inputs direct residual fallback')
    for p in (5,7):
        for k in range(5): check(p*k+(p+3)//2,p)
    for p,n in [(5,4),(7,5),(5,9)]:check(n,p,True)
