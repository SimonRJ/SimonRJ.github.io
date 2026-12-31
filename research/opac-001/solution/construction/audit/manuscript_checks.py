"""Independent arithmetic checks of tables and displays in main.tex. Run: python3 manuscript_checks.py ../anc
Finite checks only. Each line names the TeX label or paragraph it concerns."""
import ast,sys,itertools,math,re
from collections import defaultdict,Counter
from pathlib import Path
if not __debug__:raise RuntimeError('assertions required')
anc=Path(sys.argv[1]);T=lambda m:m*(m-1)//2
Q=lambda a,b:(a*a+4*a*b+b*b+a+b)//2
D=lambda a,b:(3*a*a+3*b*b+a+b)//2
sg=lambda m:-1 if m%2 else 1
def poly(p,terms):
 v=[0]*p
 for c,e in terms:v[e%p]+=c
 return v
def mul(p,x,y):
 v=[0]*p
 for i,a in enumerate(x):
  for j,b in enumerate(y):v[(i+j)%p]+=a*b
 return v
# eq:endcalc and the display after it
for p in (5,7):
 X=lambda k,u:poly(p,[(1,k*u),(-1,k*(1-u))])
 def U(u):
  parts=[([(1,0),(1,1)],1),([(-1,0)],2)] if p==5 else [([(-1,4),(-1,5)],1),([(1,3),(1,4),(1,5)],2),([(1,0)],3)]
  v=[0]*p
  for t,k in parts:v=[a+b for a,b in zip(v,mul(p,poly(p,t),X(k,u)))]
  return v
 h=(p-1)//2;om=poly(p,[(-1,1),(2,2),(-1,3)] if p==5 else [(1,0),(-2,1),(1,2)]);b,d=(1,5) if p==5 else (2,14)
 for u in range(p):
  delta=1 if u==h else -1 if u==(1-h)%p else 0
  assert [b*c for c in mul(p,om,U(u))]==[delta*d*c for c in poly(p,[(1,T(h)-1),(-1,T(h))])]
 assert U(h)==([-1,0,1,2,-2] if p==5 else [-2,-3,3,2,1,0,-1])
 first=mul(p,poly(p,[(1,0),(-1,1)]),U(h))
 assert first==([1,1,1,1,-4] if p==5 else [-1,-1,6,-1,-1,-1,-1])
print('eq:endcalc, U_p(h) table, cyclic differences: ok')
# tab:tags and tab:boundary
pw={'Q':lambda a,b:a-b,'Q1':lambda a,b:a+2*b+1,'Q2':lambda a,b:-a-2*b,'C':lambda a,b:1+3*(a-b),
 'D+':lambda a,b:2+3*(a+b),'Q+':lambda a,b:2+3*(a+b),'D-':lambda a,b:-3*(a+b),'Q-':lambda a,b:-3*(a+b)}
en={t:(D if t[0] in 'CD' else Q) for t in pw};fam={'Q':1,'Q1':2,'Q2':2}
mv={'Q':(-1,1),'Q1':(1,0),'Q2':(-1,0),'C':(1,-1),'D+':(1,1),'Q+':(1,1),'D-':(-1,-1),'Q-':(-1,-1)}
for t in pw:
 k=fam.get(t,3)
 for a in range(-8,9):
  for b in range(-8,9):
   c,e=a+mv[t][0],b+mv[t][1];i=pw[t](a,b)
   assert pw[t](c,e)-i==k*k-3 and en[t](c,e)-en[t](a,b)==i-1+T(k) and (c+e-a-b-1+k)%2==0
def partner(k,v,m):
 if k==1:
  if v=='Z':return (0,'Q',0,-m) if m<=0 else None if m==1 else (1,'Q',-1,1-m)
  return (0,'Q',m+1,-1) if m<=-2 else None if m==-1 else (1,'Q',m,0)
 if k==2:
  if v=='Z':return (0,'Q2',0,-m) if m<=0 else (1,'Q2',-1,-m)
  return (0,'Q1',-1,m+1) if m<-1 else (1,'Q1',0,m+1)
 if v=='Z':return (0,'Q-',0,-m) if m<=0 else (1,'Q-',-1,-m-1)
 return (0,'Q+',-1,m+1) if m<=-2 else (1,'Q+',0,m+2)
for k in (1,2,3):
 for v in 'ZW':
  for m in range(-12,13):
   q=partner(k,v,m)
   if q is None:continue
   j,t,a,b=q;assert (a>=0 and b>=0) or (a<0 and b<0)
   i,N=(k*m,T(m)) if v=='Z' else (k*m+2,T(m)-1)
   assert pw[t](a,b)-j*(k*k-3)==i and en[t](a,b)-j*(i-1+T(k))==N,(k,v,m)
   s=(-1 if a>=0 else 1)*sg(a+b+j*k)
   assert s==(-sg(m) if v=='Z' else sg(m))
print('tab:tags, tab:boundary for |m|<=12: ok')
# tab:res and the residues modulo five
for p in (5,7):
 want={5:{'Q':[(0,0),(0,4),(3,3),(3,4)]},7:{'Q':[(0,1),(0,5),(1,2),(2,4)],'D':[(0,3),(0,6),(2,3),(2,6)]}}[p]
 for G,pairs in want.items():
  f=(lambda a,b:a*a+4*a*b+b*b+a+b) if G=='Q' else (lambda a,b:3*a*a+3*b*b+a+b)
  got=[(a,b) for a in range(p) for b in range(a,p) if (f(a,b)-(0 if p==5 else 2))%p==0];assert got==pairs
  for a,b in pairs:
   def B(a,b):
    if p==5:return poly(p,[(1,a-b),(1,a-b+1),(-1,a+2*b+1),(-1,-a-2*b)])
    if G=='D':return poly(p,[(2,1+3*(a-b)),(1,2+3*(a+b)),(1,-3*(a+b))])
    return poly(p,[(-2,4+a-b),(-2,5+a-b)]+[(2,e+z) for e in (3,4,5) for z in (a+2*b+1,-a-2*b)]+[(1,2+3*(a+b)),(1,-3*(a+b))])
   s=[x+y for x,y in zip(B(a,b),B(b,a))]
   assert s==([0]*5 if p==5 else [4,4,4,2,2,2,2] if G=='Q' else [0,0,0,2,2,2,2])
print('tab:res and the residue pairs modulo five: ok')
# ex:nine, contraction rounds and supports from edges.txt
graphs=defaultdict(dict)
for line in (anc/'edges.txt').read_text().splitlines():
 p,n,r,data=line.split(' ',3);x,ys=ast.literal_eval(data);graphs[int(p),int(n),int(r)][tuple(x)]=[(tuple(y),i) for y,i in ys]
F=graphs[5,9,0];cols=[(8,1),(5,2,1,1),(4,3,2),(4,4,1),(2,2,2,1,1,1),(3,1,1,1,1,1,1)]
rows=[(7,2),(5,1,1,1,1),(4,3,1,1),(4,2,2,1),(3,3,3),(2,2,1,1,1,1,1)]
M=[[sum(y==c for y,_ in F[x]) for c in cols] for x in rows]
assert M==[[2,2,1,0,0,0],[1,2,0,0,1,1],[0,0,2,3,0,0],[0,0,0,0,4,1],[1,1,2,1,0,0],[1,0,0,1,0,3]]
assert sum(all(M[i][q[i]] for i in range(6)) for q in itertools.permutations(range(6)))==16
def rounds(F,d):
 F={(x,i):y for x,row in F.items() for i,y in enumerate(row)};out=[];pairs={}
 while F:
  G={y:x for x,y in F.items()};best={}
  for (x,i),(y,j) in F.items():
   if i==0 and (y not in best or j<best[y][1]):best[y]=(x,j)
  back={y:x for y,(x,_) in best.items()};gone=set(back.values());out.append(len(gone));pairs.update({x:y for y,x in back.items()});H={}
  for (x,i),z in F.items():
   if x in gone:continue
   while z[0] in back:z=F[back[z[0]],z[1]]
   H[x,i]=z
  F=H
 return out,pairs
o,g=rounds(F,5);assert o==[4,2] and [cols.index(g[x]) for x in rows]==[0,4,2,5,3,1]
o,_=rounds(graphs[5,24,0],5);assert o==[231,55,19,7,2,1]
print('ex:nine table, 16 supported bijections, g_0, rounds 231,55,19,7,2,1: ok')
sizes={n:len(graphs[p,n,0]) for p,n,r in graphs};assert sizes=={4:1,5:1,9:6,14:27,19:98,24:315}
# access table
logs=dict(re.findall(r'def log(\d+_\d) : Nat := (0x[0-9a-f]+)',(anc/'AccessData.lean').read_text()))
want={4:('100.00',)*3,9:('33.33','16.67','16.67'),14:('11.11','3.70','7.41'),19:('3.06','1.02','2.04'),24:('0.95','0.32','0.63'),5:('100.00',)*3}
for n,w in want.items():
 for j in range(3):
  k=sizes[n];v=sorted((int(logs[f'{n}_{j}'],16)>>(16*i))%65536 for i in range((7 if n==5 else 5)*k))
  assert f'{100*v[len(v)//2]/k:.2f}'==w[j] and v[-1]==k and (len(v)%2==1 or v[len(v)//2-1]==v[len(v)//2])
print('class sizes and access table: ok')
# cor:moments constants, prop:gridorder shapes, (w!)^h count, boundary word of (7,2)
for p,num in ((5,12),(7,24)):
 h=(p-1)//2;assert h*(h+1)+(h+1)*h==num
for p,s in ((5,4),(7,5)):
 for n in range(9,400):
  if n%p!=s:continue
  a=(n-1)//2;c=n-2*a+2
  for x in ((a,c)+(1,)*(a-2),(a,c-1,2)+(1,)*(a-3)):assert sum(x)==n and len(x)==a and x[0]==a and list(x)==sorted(x,reverse=True)
def cycles(p,w,J0):
 h=(p-1)//2;n=0
 J=lambda z:((-z[0])%p,J0[z[1]] if z[0]==0 else z[1])
 for ch in itertools.product(itertools.permutations(range(w)),repeat=p):
  f=lambda z:((z[0]+1)%p,ch[z[0]][z[1]])
  pts=[(r,i) for r in range(p) for i in range(w)]
  if all(f(J(f(z)))==J(z) for z in pts):
   ok=True
   for z in pts:
    y=z
    for _ in range(p):y=f(y)
    ok&=y==z
   n+=ok
 return n
assert cycles(5,2,[0,1])==cycles(5,2,[1,0])==math.factorial(2)**2
word=[0,0,1]+[0]*5+[1]+[0]*10;b=9;rws=[]
for c in word:
 if c:rws.append(b)
 else:b-=1
assert rws==[7,2] and len(word)==19
print('means 12/5 and 24/7, prop:gridorder shapes, (w!)^h for p=5 w=2, boundary word: ok')
