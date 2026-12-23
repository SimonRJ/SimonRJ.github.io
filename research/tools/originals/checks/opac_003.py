"""Recompute the numbers on the OPAC-003 and OPAC-004 pages (Bringmann, Gomez, Rolen and Tripp)."""
from collections import Counter
def parts(n,m=None):
    if n==0: yield (); return
    for k in range(min(n,m or n),0,-1):
        for r in parts(n-k,k): yield (k,)+r
def crank(l):
    w=l.count(1); return l[0] if not w else sum(x>w for x in l)-w
TOP=130
# M[n][m] from the product of (1-q^k)/((1-zq^k)(1-q^k/z)); lists are centred at TOP.
def table(top):
    M=[Counter() for _ in range(top+1)]; M[0][0]=1
    for k in range(1,top+1):
        for n in range(top,k-1,-1):
            for m,c in list(M[n-k].items()): M[n][m]-=c
        for s in (1,-1):
            for n in range(k,top+1):
                for m,c in list(M[n-k].items()): M[n][m+s]+=c
    return M
def divide(c,step,l):
    """Divide sum c[m] z^m by 1+z^step+...+z^(step(l-1)). Returns the quotient, or None if it does not divide."""
    c=Counter(c); lo=min(m for m in c if c[m]); hi=max(m for m in c if c[m]); q={}
    for m in range(lo,hi-step*(l-1)+1):
        a=c[m]
        if a:
            q[m]=a
            for j in range(l): c[m+step*j]-=a
    return q if not any(c.values()) else None
if __name__=='__main__':
    M=table(TOP)
    for n in range(2,19):
        assert {k:v for k,v in M[n].items() if v}==dict(Counter(map(crank,parts(n)))),n
    print('crank product agrees with the definition for 2..18')
    for n in range(4,TOP+1,5):
        q=divide(M[n],2,5); assert q and min(q.values())>=0,(n,q)
    print('OPAC-003: quotient by Phi5(z^2) is a polynomial with no negative coefficient, sizes 4..%d'%n)
    print('smallest cases',{n:divide(M[n],2,5) for n in (4,9,14)})
    print('crank_9',sorted((m,c) for m,c in M[9].items() if c))
    for l,b in ((5,4),(7,5),(11,6)):
        for N in range(b,TOP+1,l):
            c=Counter(M[N]); c[N-l]+=1;c[N]-=1;c[l-N]+=1;c[-N]-=1
            q=divide(c,1,l); assert q and min(q.values())>=0,(l,N)
            if N<=2*l+b: print('OPAC-004',l,N,{m:v for m,v in sorted(c.items()) if v},'->',q)
    bad={}
    for n in range(2,TOP+1):
        g=[M[n][m] for m in range(n)]
        d=[m for m in range(1,n) if g[m-1]<g[m]]
        if d: bad[n]=d
    print('M(m-1,n)<M(m,n) with 1<=m<=n-1 happens only for n =',{k:v for k,v in bad.items()})
    print('two-step failures',{n:[m for m in range(0,n-1) if M[n][m]<M[n][m+2]] for n in range(2,TOP+1) if any(M[n][m]<M[n][m+2] for m in range(0,n-1))})
    print('without -zeta^N fix: plain crank/Phi_l smallest coefficient',{(l,N):min(divide(M[N],1,l).values()) for l,b in((5,4),(7,5),(11,6)) for N in range(b,60,l)})
    p=[1]+[sum(M[n].values()) for n in range(1,14)]
    print('p',p,'second differences',{l:p[l+1]-2*p[l]+p[l-1] for l in (5,7,11)})
    for l in (5,7,11): assert all(M[N][N-k]==p[k]-p[k-1] for k in (l,l+1) for N in range(2*k,TOP+1))
    print('even/odd crank classes mod 10 for n=9,14:',{n:[sum(c for m,c in M[n].items() if m%10==r) for r in range(10)] for n in (9,14,19)})
