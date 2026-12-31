import mpmath as mp
from flint import fmpz
mp.mp.dps=40
def pvec(N):
    p=[0]*(N+1); p[0]=1
    for k in range(1,N+1):
        s=0; j=1
        while True:
            a=j*(3*j-1)//2
            if a>k: break
            sg = 1 if j%2 else -1
            s += sg*p[k-a]
            b=j*(3*j+1)//2
            if b<=k: s+= sg*p[k-b]
            j+=1
        p[k]=s
    return p
N=20000
p=pvec(N)
def P(n): return p[n] if n>=0 else 0
def D(m,n):
    s=0; r=1
    while True:
        w2 = n - (3*r*r + (2*m+3)*r)//2   # omega_r = n - 3r^2/2 - (m+3/2) r
        if (3*r*r+(2*m+3)*r)%2: raise
        if w2+2*r<0: break
        s+= (1 if r%2 else -1)*(P(w2)-2*P(w2+r)+P(w2+2*r)); r+=1
    return s
def g2(u): return mp.e**u*(mp.e**u-1)/(1+mp.e**u)**3
for n in [2000,20000]:
    T=mp.mpf(n)-mp.mpf(1)/24; b=mp.pi/mp.sqrt(6*T); C=T*b
    for m in [0,1,5,int(1/b),int(2*mp.sqrt(n))]:
        d=D(m,n); W=m+mp.mpf(1)/2; u=W*b
        lead=mp.sqrt(3)/(16*mp.pi**2)*W*b**5*mp.e**(2*C)
        new=g2(u)*b**mp.mpf(3.5)/mp.sqrt(2*mp.pi)*mp.besseli(-3.5,2*C)
        print(n,m, mp.nstr(d/lead,8), mp.nstr(d/new,10))
# modularity check
Z=mp.mpc(0.01,0.007)
q=mp.e**(-Z); lhs=1/mp.qp(q)
rhs=mp.sqrt(Z/(2*mp.pi))*mp.e**(mp.pi**2/(6*Z)-Z/24)/mp.qp(mp.e**(-4*mp.pi**2/Z))
print('mod',lhs/rhs)
