"""Compare strips.py with the proved executable of the hybrid step, in both directions, on every partition of n.
usage: python3 hybrid_check.py DUMP...     (DUMP is the output of HybridDump.lean)
Agreement is a test on these inputs. The Lean side is proved by runForward and runBackward in HybridRun.lean."""
import sys
from strips import hybrid,strip
if not __debug__:raise RuntimeError('assertions required')
shape=lambda t:tuple(map(int,t.split()))
for name in sys.argv[1:]:
 rows=[[shape(c) for c in l.rstrip('\n').split(';')] for l in open(name)]
 n=sum(rows[0][0]);p=7 if n==5 else 5
 ahead={r[0]:r[1] for r in rows};behind={r[0]:r[2] for r in rows}
 wire=lambda x,p,back:(behind if back else ahead)[x]
 bad=0;used=0
 for x,_,_,u,v in rows:
  a,b=hybrid(x,p,1,wire),hybrid(x,p,-1,wire)
  used+=strip(x,p) is not None
  if (a,b)!=(u,v):
   bad+=1
   if bad<4:print('DISAGREE',x,'python',a,b,'lean',u,v)
 print(f'p={p} n={n} inputs={len(rows)} strip={used} residual={len(rows)-used} disagreements={bad}')
