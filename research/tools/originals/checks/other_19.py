"""Checks for the Other-19 page: self-avoiding walks, counted directly and by a sweeping line that knows the future."""
import sys
from math import log,sqrt
def direct(N):
    """numbers of walks and sums of squared end distances, by trying everything (first step fixed)"""
    c=[0]*(N+1);R=[0]*(N+1);c[0]=1
    seen={(0,0),(1,0)}
    def go(x,y,n):
        c[n]+=4;R[n]+=4*(x*x+y*y)
        if n==N: return
        for a,b in ((x+1,y),(x-1,y),(x,y+1),(x,y-1)):
            if (a,b) not in seen: seen.add((a,b));go(a,b,n+1);seen.discard((a,b))
    go(1,0,1);return c,R
def access(s,pos):
    """items that a new piece at position pos can reach: arcs (i,j) and free edges f, not hidden by other arcs"""
    n=len(s);arcs=[];st=[];free=[]
    for i,ch in enumerate(s):
        if ch=='1': st.append(i)
        elif ch=='2': arcs.append((st.pop(),i))
        elif ch=='3': free.append(i)
    enc=lambda p:frozenset(a for a in arcs if a[0]<p<a[1])
    here=frozenset(a for a in arcs if a[0]<pos<a[1])
    out=[a for a in arcs if enc(a[0])==here]          # beside us, same surroundings
    if here: out.append(max(here,key=lambda a:a[0]))  # the arc just around us
    return out,[f for f in free if enc(f)==here]
def put(s,ch):
    s=list(s)
    for i,c in ch.items(): s[i]=c
    return ''.join(s)
def need(s):
    """least number of further steps, for a straight cut line"""
    st=[];t=0;deep=0
    for i,ch in enumerate(s):
        if ch=='1': st.append([i,0])
        elif ch=='2':
            a,l=st.pop();t+=i-a+2*l;deep=max(deep,l)
            if st: st[-1][1]=max(st[-1][1],l+1)
    return t,deep
def sweep(W,N,stats=None,prune=True):
    """walks with bounding box W x L for L=0,1,...; cut edges are labelled by what must happen to the right"""
    H=W+1;res={}
    S={('0'*(H+1),0,0):{0:1}};first=True
    for L in range(N-W+1):
        tot={}
        for r in range(H):               # kink: s[r] vertical edge from below, s[r+1] edge from the left; rows below are done
            D={}
            def add(k,b,t,poly,e):
                d=D.setdefault((k,b,t),{})
                for n,v in poly.items():
                    if n+e<=N: d[n+e]=d.get(n+e,0)+v
            for (s,b,t),poly in S.items():
                v,h=s[r],s[r+1];base=put(s,{r:'0',r+1:'0'});B=b or r==0;T=t or r==H-1;up=r<H-1
                def done(poly):
                    if B and T:
                        for n,x in poly.items(): tot[n]=tot.get(n,0)+x
                empty=base.strip('0')==''
                if v!='0' and h!='0':
                    if v=='1' and h=='2': done(poly) if empty else add(base,B,T,poly,0)
                    continue
                if v!='0' or h!='0':
                    x=v if v!='0' else h
                    add(put(base,{r:x}),B,T,poly,1)
                    if up: add(put(base,{r+1:x}),B,T,poly,1)
                    if x=='3': done(poly) if empty else add(base,B,T,poly,0)
                    continue
                add(base,b,t,poly,0)
                if empty:
                    if L==0:
                        add(put(base,{r:'3'}),B,T,poly,1)
                        if up: add(put(base,{r+1:'3'}),B,T,poly,1);add(put(base,{r:'3',r+1:'3'}),B,T,poly,2)
                    continue
                arcs,free=access(base,r+.5)
                for f in free:           # an end of the walk sits here
                    for q in ((r,r+1) if up else (r,)):
                        add(put(base,{q:'1',f:'2'} if q<f else {q:'2',f:'1'}),B,T,poly,1)
                if up:
                    for i,j in arcs:
                        if i<r<j: c={i:'1',r:'2',r+1:'1',j:'2'}
                        elif i>r: c={r:'1',r+1:'1',i:'2',j:'2'}
                        else: c={i:'1',j:'1',r:'2',r+1:'2'}
                        add(put(base,c),B,T,poly,2)
                    for f in free:
                        for p,q in ((r,r+1),(r+1,r)):   # p joins f, q goes on to the end
                            add(put(base,{p:'1',f:'2',q:'3'} if p<f else {p:'2',f:'1',q:'3'}),B,T,poly,2)
            S=D
        # end of a column: the free slot moves back to the bottom
        res[L]=tot;Z={}
        for (s,b,t),poly in S.items():
            assert s[H]=='0';k='0'+s[:H]
            if L==0 and s.strip('0')=='' : continue
            if s.strip('0')=='': continue
            if prune:
                t_,deep=need(s);m=t_+max(0,W-L-1-deep);poly={n:v for n,v in poly.items() if n+m<=N}
                if not poly: continue
            Z[(k,b,t)]=poly
        if stats is not None: stats.append(len(Z))
        S=Z
        if L==0: S[('0'*(H+1),0,0)]={} # nothing starts later
        S={k:p for k,p in S.items() if p}
        if not S: break
    return res
def series(Wm,prune=True,stats=None):
    N=2*Wm+1;c=[0]*(N+1);c[0]=1
    for W in range(Wm+1):
        r=sweep(W,N,stats,prune)
        for L,p in r.items():
            if L<W: continue
            for n,v in p.items():
                if n: c[n]+=2*v*(1 if L==W else 2)
    return c
if __name__=='__main__':
    c,R=direct(12);print('direct:',c);print('mean squared end distance:',[round(R[n]/c[n],4) for n in range(1,13)])
    print('  slope of log distance^2 between 6 and 12:',log((R[12]/c[12])/(R[6]/c[6]))/log(2))
    for Wm in (3,5):
        a=[];b=[];x=series(Wm,True,a);y=series(Wm,False,b);assert x==y;print('sweep up to',2*Wm+1,'steps agrees with direct count:',x[:13]==c[:len(x)],'; states kept with/without pruning',sum(a),sum(b))
    x=series(8);print('sweep up to 17 steps:',x)
    known=[1,4,12,36,100,284,780,2172,5916,16268,44100,120292,324932,881500,2374444,6416596,17245332,46466676,124658732,335116620]
    assert x==known[:18]
    t={72:11107224538074654820152678182884,73:29442884996760677051402398150644,74:78023796077779727644807609460228,75:206797849568186990141402577046860,76:547952781764285893561169365957068,77:1452142167241575828091155500636684,78:3847327231644550282490410907667972,79:10194710293557466193787900071923676}
    print('all table entries divisible by 4:',all(v%4==0 for v in t.values()),'; divisible by 8 after removing straight walks:',all((v-4)%8==0 for v in t.values()))
    print('largest number fits below 2^62(2^62-1):',t[79]<2**62*(2**62-1),'; mod 2^62',t[79]%2**62,' mod 2^62-1',t[79]%(2**62-1))
    m1,m2=2**62,2**62-1;r1,r2=t[79]%m1,t[79]%m2;print('  rebuilt:',(r1+m1*((r2-r1)*pow(m1,-1,m2)%m2))==t[79])
    print('mu <= c_79^(1/79) =',t[79]**(1/79),'; ratios',t[79]/t[78],sqrt(t[79]/t[77]))
    import numpy as np
    mu=1/0.379052277752;ns=sorted(t)
    for ka,kb in ((5,3),(4,4)):
        ea=[0,1,1.5,2,2.5][:ka];M=np.array([[n**-e for e in ea]+[(-1)**n*n**(-1.5-11/32-j) for j in range(kb)] for n in ns],dtype=float)
        rhs=np.array([float(t[n])/mu**n/n**(11/32) for n in ns]);sol=np.linalg.lstsq(M,rhs,rcond=None)[0];print('fit of the leading constant from the 8 printed values',(ka,kb),sol[0])
    A,C,D,E=1.17704242,.771182,.1081975,.339043
    print('mu =',mu,'; mu^79 79^(11/32) A / c_79 =',mu**79*79**(11/32)*A/t[79]);print('F =',246/91*D/C-2*E/C+.5)
    print('table 1, terms per configuration, new method:',[round(a/b,2) for a,b in ((237959,237959),(1514488,417066),(2669337,728771),(4646527,1293429),(8153021,2257207))])
    print('growth of time per two steps, new method N=59 to 61:',(39*3600+58*60+11)/(21*3600+41*60+24),'and share of the old time',(39*3600+58*60+11)/(138*3600+10*60+11))
    print('  configurations grow per step by',(65787437/237959)**(1/20),'time by',((39*3600+58*60+11)/(127))**(1/20))
