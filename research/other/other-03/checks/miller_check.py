# Miller's statistic Phi = negatives / nonzero entries, for the sign row (1^n) and the near-sign row (2,1^(n-2)).
# chi^(2,1^(n-2))(mu) = eps(mu)*(m1(mu)-1); counts from p(k) and q(k) (self-conjugate = distinct odd parts).
from fractions import Fraction
N=5000
p=[0]*(N+1); p[0]=1
for k in range(1,N+1):
    for s in range(k,N+1): p[s]+=p[s-k]
q=[0]*(N+1); q[0]=1
for k in range(1,N+1,2):
    for s in range(N,k-1,-1): q[s]+=q[s-k]
def nones(k):  # partitions of k with no part 1: (count, signed count)
    if k==0: return 1,1
    if k==1: return 0,0
    return p[k]-p[k-1], q[k]-q[k-1]
fails=[]
for n in range(4,N+1):
    phi_sign=Fraction(p[n]-q[n],2*p[n])
    neg=0; zero=0
    for j in range(0,n+1):          # j fixed points; eps(mu)=eps(nu), nu = no-ones partition of n-j
        c,s=nones(n-j); E=(c+s)//2; O=(c-s)//2
        if j==1: zero+=c
        elif j==0: neg+=E           # eps=+1, m1-1=-1
        else: neg+=O                # eps=-1, m1-1>0
    phi_eta=Fraction(neg,p[n]-zero)
    if not phi_eta>phi_sign: fails.append(n)
print("n in [4,5000] where (2,1^(n-2)) does NOT beat the sign row:", fails[:40], "... count", len(fails), "max", max(fails))
