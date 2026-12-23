"""Checks for the Other-10 page: foldings of a strip of stamps, meanders, symmetry and growth."""
import itertools as it,sys
from math import factorial,log,comb
# r(n): stamps on top 1, table of the paper
R=[1,1,2,4,10,24,66,174,504,1406,4210,12198,37378,111278,346846,1053874,3328188,10274466,32786630,102511418,329903058,1042277722,3377919260,10765024432,35095839848,112670468128,369192702554,1192724674590,3925446804750,12750985286162,42126805350798,137494070309894,455792943581400,1493892615824866,4967158911871358,16341143303881194,54480174340453578,179830726231355326,600994488311709056,1989761816656666392,6664356253639465480,22124273546267785420,74248957195109578520,247100408917982623532,830776205506531894760]
B=[1,1,2,5,14,38,120,353,1148,3527,11622,36627,121622,389560,1301140,4215748,14146335,46235800,155741571,512559195,1732007938,5732533570,19423092113,64590165281,219349187968,732358098471,2492051377341,8349072895553,28459491475593,95632390173152,326482748703999,1099952564143246,3760291809049416,12698087239648594,43462640562005209,147070289751324061,503941612931723170,1708391899249131306,5859696262000756532,19897618166731615449,68309651603081955628,232304872236332885771,798176289858611935664,2718104498099497818482,9346232311986692725748]
K=[1,1,3,9,28,89,287,935,3072,10157,33767,112736,377836,1270203,4282311,14470629,49005732,166261653,565055147,1923186472,6554868916,22367933148,76417819396,261335128098,894597454360,3064970675173]
M=[1,1,2,3,8,14,42,81,262,538,1828,3926,13820,30694,110954,252939,933458,2172830,8152860,19304190,73424650,176343390,678390116,1649008456,6405031050,15730575554,61606881612,152663683494,602188541928,1503962954930,5969806669034,15012865733351,59923200729046,151622652413194,608188709574124,1547365078534578,6234277838531806,15939972379349178,64477712119584604,165597452660771610,672265814872772972,1733609081727968492,7060941974458061392]
A=[1,1,1,2,3,8,13,42,72,273,475,1970,3506,15368,27888,126510,233809,1086546,2039564,9652364,18360296,88172609,169610371,824506191,1601297937,7865294687,15401847339,76331857094,150547538649,751981532942,1492452957398,7506432993145,14980804327584,75811326673326,152047190790814,773682540353704,1558569503073541,7969986193751019,16119428171413211,82798726340037900,168066454180454102,866804540900696571,1765235495130283117]
KO=[1,1,2,5,13,36,102,299,889,2698,8267,25684,80349,253872,806334,2580279,8290645,26794566,86881179,283034120,924521718,3031535538,9962795554]
def ok(p):
    """p lists labels from top to bottom; arcs 1-2,3-4.. on the right and 2-3,4-5.. on the left must not cross"""
    n=len(p);q={v:i for i,v in enumerate(p)}
    for s in (1,2):
        arcs=[tuple(sorted((q[a],q[a+1]))) for a in range(s,n,2)]
        for (a,b),(c,d) in it.combinations(arcs,2):
            if a<c<b<d or c<a<d<b: return False
    return True
def out(p,v):
    """is the free end of stamp v (1 or n) open to the outside?"""
    n=len(p);q={x:i for i,x in enumerate(p)};s=2 if v==1 else (1 if n%2 else 2)
    return not any(min(q[a],q[a+1])<q[v]<max(q[a],q[a+1]) for a in range(s,n,2) if v not in (a,a+1))
def foldings(n):
    F=[(1,)]
    for m in range(2,n+1): F=[g for f in F for i in range(m) for g in [f[:i]+(m,)+f[i:]] if ok(g)]
    return F
rows=[]
T={}
for n in range(1,10):
    F=foldings(n);T[n]=F;S=set(F);t=len(F);rev=lambda f:f[::-1];com=lambda f:tuple(n+1-x for x in f)
    assert t==n*R[n-1] and all(f[1:]+f[:1] in S for f in F) and all(rev(f) in S and com(f) in S for f in F)
    if n<8: assert sum(ok(p) for p in it.permutations(range(1,n+1)))==t
    z=sum(rev(com(f))==f for f in F);shapes=len({min(f,rev(f),com(f),rev(com(f))) for f in F})
    assert shapes==B[n-1] and (n==1 or shapes==(t+z)//4)
    if n%2==0: assert z==2*R[n//2]
    elif n>1: assert z==2*K[n//2]
    o=[(out(f,1),out(f,n)) for f in F];too=sum(a and b for a,b in o);to=sum(b for a,b in o);tio=sum(b and not a for a,b in o);tii=sum(not a and not b for a,b in o)
    assert to==R[n] and too==(M[n-1] if n%2 else 2*M[n-1]) if n>1 else True
    a=len({min(f,rev(f),com(f),rev(com(f))) for f in F if out(f,1) and out(f,n)});assert a==A[n-1]
    if n%2 and n>1: assert sum(rev(com(f))==f and out(f,1) for f in F)==2*KO[n//2]
    ro=sum(1 for f in F if f[0]==1 and out(f,n));assert n==1 or ro==M[n-2]
    rows.append((n,t,to,too,tio,tii))
print('1. direct listing up to 9 stamps agrees with every formula');print('   n, t, last out, both out, one out, none out',rows)
print('2. tables: b from r and k',all(B[n-1]==(n*R[n-1]+(2*R[n//2] if n%2==0 else 2*K[n//2]))//4 for n in range(2,46)),'; a from m and k^o',all(A[n-1]==((M[n-1]+M[n//2-1])//2 if n%2==0 else (M[n-1]+2*KO[n//2])//4) for n in range(3,44)))
def closed(N):
    """closed meanders with 2,4,..,2N bridges by a sweep; state = brackets above and below the road"""
    S={('',''):1};res=[]
    def add(D,k,v): D[k]=D.get(k,0)+v
    for step in range(1,2*N+1):
        D={};fin=0;left=2*N-step
        for (u,l),v in S.items():      # u read from the road upwards, l from the road downwards; '(' has its partner further down
            if len(u)+len(l)+2<=2*left+2: add(D,('('+u,')'+l),v)
            if u: add(D,(u[1:],u[0]+l),v)
            if l: add(D,(l[0]+u,l[1:]),v)
            if u and l:
                a,b=u[0],l[0];U,L=u[1:],l[1:]
                if a=='(' and b==')':
                    if not U and not L: fin+=v
                    continue
                if a==')' and b=='(': add(D,(U,L),v);continue
                if a=='(':   # both open downwards: partner of b becomes '('
                    d=0
                    for i,c in enumerate(L):
                        d+=1 if c=='(' else -1
                        if d==-1: L=L[:i]+'('+L[i+1:];break
                    add(D,(U,L),v)
                else:        # both close upwards: partner of a becomes ')'
                    d=0
                    for i,c in enumerate(U):
                        d+=1 if c==')' else -1
                        if d==-1: U=U[:i]+')'+U[i+1:];break
                    add(D,(U,L),v)
        if step%2==0: res.append(fin)
        S=D
    return res
# the pruning by the remaining steps is only valid for the last length, so run each length alone
c=[closed(n)[-1] for n in range(1,11)];print('3. closed meanders by sweeping:',c,c==[M[2*i] for i in range(10)])
print('4. growth: r(45)^(1/45) =',round(R[44]**(1/45),4),'; bound 4 from Catalan numbers',all(n*R[n-1]<=n*comb(n,n//2)**2 for n in range(1,46)))
print('   products r(p)r(q)<=r(p+q):',all(R[p-1]*R[q-1]<=R[p+q-1] for p in range(1,45) for q in range(1,46-p)),' smallest n with r(n)^(1/n) above 2.9:',next(n for n in range(1,46) if R[n-1]**(1/n)>2.9))
lam=12.262874**.5;print('   lambda =',lam);
for a in (20,30,43): print('   n =',a,' r(n+1)/r(n) =',round(R[a]/R[a-1],4))
for a,b in ((21,41),(31,43),(20,40),(30,42)): print('   r/m between',a,'and',b,': power',round(log((R[b-1]/M[b-1])/(R[a-1]/M[a-1]))/log(b/a),3))
import math
print('   predicted powers: closed meanders',(29+145**.5)/12,' one end in',1+11**.5/24*(5**.5+29**.5),' difference',(29+145**.5)/12-1-11**.5/24*(5**.5+29**.5))
print('5. share of foldings with last end out:',[round(R[n]/(n*R[n-1]),4) for n in (10,20,30,44)])
print('6. sum of t^i(k)/k!:',sum((k*R[k-1]-R[k])/factorial(k) for k in range(3,45)))
def mazes(n):
    c=0
    for p in it.permutations(range(1,n)):
        q=(0,)+p+(n,)
        if all((q[i]+q[i+1])%2 for i in range(n)) and ok(tuple([x+1 for x in sorted(range(n+1),key=lambda i:q[i])])): c+=1
    return c
print('7. alternating mazes with n levels:',[mazes(n) for n in range(2,9)],' meanders',M[:7],' blank stamps',B[:7])
