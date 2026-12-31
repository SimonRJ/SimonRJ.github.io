"""Compare optimal.py with rounded=False against the lines printed by OrderedDriver.lean,
as supplied and again with the slot blocks of each key listed by centre (the Lean order)
in place of all interval blocks first (the Python order).
Usage: python3 ordered_compare.py DIR_OF_optimal.py < driver.out"""
import sys; sys.path.insert(0, sys.argv[1])
from collections import Counter
from optimal import Action, encode, flip
def sh(s):
    s=s.strip()
    return None if s=='none' else tuple(int(a) for a in s.strip('[]').split(','))
lines=[l.rstrip('\n').split('|') for l in sys.stdin]
for name in ('supplied','centre order'):
    A={}; tot=Counter(); bad=Counter(); none=Counter(); worst=None
    for kind,p,n,x,f,b in lines:
        k=(kind,int(p),int(n)); x=sh(x)
        if k not in A:
            A[k]=Action(k[2],k[1],kind,rounded=False)
            if name!='supplied':
                for v in A[k].blocks.values(): v.sort(key=lambda t:t[0])
        for d,lean in ((1,sh(f)),(-1,sh(b))):
            y=A[k].step(x,d); tot[k]+=1; none[k]+=lean is None
            if y!=lean:
                bad[k]+=1; c=(k[2],len(x),x,-d,kind,k[1],y,lean)
                if worst is None or c[:4]<worst[:4]: worst=c
    print('== python blocks:',name)
    print('kind p n directional_outputs disagreements lean_returns_none')
    for k in sorted(tot): print(*k,tot[k],bad[k],none[k])
    print('total',sum(tot.values()),'disagreements',sum(bad.values()))
    if worst: print('smallest: n=%d input=%s direction=%+d kind=%s p=%d python=%s lean=%s'%(worst[0],worst[2],-worst[3],*worst[4:]))
