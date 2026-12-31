import ast,sys
from collections import defaultdict
from pathlib import Path
sys.set_int_max_str_digits(0)
def pack(l):
 assert all(0<=x<65536 for x in l)
 return hex(sum(x<<(16*i) for i,x in enumerate(l)))
graphs=defaultdict(lambda:defaultdict(dict))
for line in Path('edges.txt').read_text().splitlines():
 p,n,r,z=line.split(' ',3)
 x,ys=ast.literal_eval(z)
 graphs[int(n)][int(r)][tuple(x)]=[(tuple(y),i) for y,i in ys]
out=['import Logged','namespace Logged','set_option maxRecDepth 30000','set_option maxHeartbeats 20000000']
for n,G in sorted(graphs.items()):
 p=len(G);k=len(G[0]);d=14 if p==7 else 5
 ix=[{x:j for j,x in enumerate(G[r])} for r in range(p)]
 F=[];B=[];J=[];T=[]
 for r in range(p):
  f=[ix[(r+1)%p][y]*d+j for x in G[r] for y,j in G[r][x]]
  assert sorted(f)==list(range(k*d))
  F+=f;B+=sorted(range(k*d),key=f.__getitem__)
  for x in G[r]:
   assert sum(x)==n and (x[0]-len(x))%p==r
   J.append(ix[-r%p][tuple(sum(t>=i for t in x) for i in range(1,x[0]+1))])
  seen={0}
  while len(seen)<2*k:
   old=len(seen)
   for i,z in enumerate(f):
    a,b=i//d,k+z//d
    if (a in seen)!=(b in seen):T.append(i);seen.update([a,b])
   assert old<len(seen)
 out.append(f'def tab{n} : Table := ⟨{p},{k},{d},'+','.join(map(pack,[F,B,J,T]))+'⟩')
Path('Recorded.lean').write_text('\n'.join(out)+'\nend Logged\n')
G=graphs[24]
A={x:i for i,x in enumerate(G[0])}
B={y:i for i,y in enumerate(G[1])}
F={5*A[x]+j:5*B[y]+s for x in G[0] for j,(y,s) in enumerate(G[0][x])}
def packed(D):return pack([D.get(j,65535) for j in range(1575)])
with open('RoundData.lean','w') as f:
 print('import Recorded\nnamespace Logged',file=f)
 i=0
 while F:
  offers={y//5:(x//5) for x,y in sorted(F.items(),key=lambda z:-z[1]) if x%5==0}
  winners=set(offers.values())
  P={x//5:x//5 in winners for x in F if x%5==0}
  print(f'def win{i} : Nat := {pack([offers.get(j,65535) for j in range(315)])}',file=f)
  H={};mx=0
  for x,y in F.items():
   if x//5 in winners: continue
   steps=0
   while y//5 in offers:
    y=F[offers[y//5]*5+y%5];steps+=1
   mx=max(mx,steps);H[x]=y
  print(i,len(winners),mx)
  i+=1;F=H
  print(f'def net{i} : Nat := {packed(F)}',file=f)
 print('end Logged',file=f)
