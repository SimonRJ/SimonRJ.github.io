"""Compare optimal.py with the lines printed by VariantDriver.lean, for both numberings and
both block orders. Usage: python3 variant_compare.py DIR_OF_optimal.py < driver.out"""
import sys; sys.path.insert(0, sys.argv[1])
from collections import Counter
from optimal import Action
def sh(s):
    return None if s=='none' else tuple(int(a) for a in s.strip('[]').split(','))
A={}; tot=Counter(); bad=Counter(); none=Counter(); size=Counter()
for line in sys.stdin:
    kind,p,n,r,k,x,f,b=line.rstrip('\n').split('|')
    key=(kind,int(p),int(n)); v=(r=='true',k=='true')
    if (key,v) not in A:A[key,v]=Action(key[2],key[1],kind,rounded=v[0],centre_order=not v[1])
    for d,y in ((1,sh(f)),(-1,sh(b))):
        tot[v]+=1; none[v]+=y is None; size[key]+=1
        if A[key,v].step(sh(x),d)!=y:bad[v]+=1
print('kind p n directional_outputs_over_the_four_variants')
for k in sorted(size):print(*k,size[k])
print('rounded all_unbent_first directional_outputs disagreements lean_returns_none')
for v in sorted(tot):print(*v,tot[v],bad[v],none[v])
