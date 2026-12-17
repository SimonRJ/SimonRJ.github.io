# Numerical spot-check of the three central error bounds (Core note p.1) on actual core blocks.
import sys, math, numpy as np
sys.path.insert(0,'/home/claude/work')
from model import F
def raw_float(r,s,nmax=40):
    f=[int(x) for x in F(r)]; h=sum(f)
    terms={n:[(j*n,fj*(-1)**(j*(n-1))) for j,fj in enumerate(f) if fj] for n in range(1,nmax+1)}
    e=[np.array([1.0])]
    for k in range(1,s+1):
        acc=np.zeros(r*k+1)
        coef=1.0/h
        for n in range(1,min(k,nmax)+1):
            if n>1: coef=coef*(k-n+1)/h
            ek=e[k-n]; L=len(ek)
            for sh,c in terms[n]:
                acc[sh:sh+L]+=(coef*c)*ek
        e.append(acc)
    return e[s], h
def check(blocks):
    U=np.array([1.0]); tau2=0
    for r,s in blocks:
        E,h=raw_float(r,s); U=np.convolve(U,E)
        A=s*math.sqrt(1+(2*s/h)**2); tau2+=r*A/4
    U=np.clip(U,0,None); U/=U.sum()
    j=np.arange(len(U)); mu=(j*U).sum(); sig=math.sqrt(((j-mu)**2*U).sum()); tau=math.sqrt(tau2)
    Hh=np.zeros(len(U))
    prev=0.0
    for i in range(len(U)):  # U_j=(H_j+H_{j-1})/2 -> H_j = 2U_j - H_{j-1}
        Hh[i]=2*U[i]-prev; prev=Hh[i]
    nu=mu-0.5
    G=lambda x: np.exp(-x*x/2)/math.sqrt(2*math.pi)
    x=(j-mu)/tau; e0=np.max(np.abs(tau*U-G(x)))
    dH=Hh[1:]-Hh[:-1]; jj=j[1:]; v=(jj-0.5-nu)/tau; e1=np.max(np.abs(tau**2*dH-(-v*G(v))))
    d2=Hh[:-2]-2*Hh[1:-1]+Hh[2:]; jj=j[1:-1]; z=(jj-nu)/tau; e2=np.max(np.abs(tau**3*d2-(z*z-1)*G(z)))
    # (C): 2U[floor(mu+2.58s)] <= U[ceil(mu+1.92s)], both orientations
    C1=2*U[math.floor(mu+2.58*sig)]/U[math.ceil(mu+1.92*sig)]
    Ur=U[::-1]; mur=len(U)-1-mu
    C2=2*Ur[math.floor(mur+2.58*sig)]/Ur[math.ceil(mur+1.92*sig)]
    print(f"{blocks}: sigma={sig:.2f} tau={tau:.2f} sig^2/tau^2={sig**2/tau2:.5f} | err0={e0:.5f} (<0.0077) err1={e1:.5f} (<0.018) err2={e2:.5f} (<0.05) | (C) ratios {C1:.3f},{C2:.3f} (<=1)")
for b in eval(sys.argv[1]): check(b)
