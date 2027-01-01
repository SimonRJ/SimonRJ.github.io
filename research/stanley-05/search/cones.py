"""Cones over the two small complexes: k-fold acyclic, and no partition with closed lower ends (k = 2, 3, 4 also by a SAT solver)."""
import higher_k as H, itertools
SM='0123 0126 0137 0167 0236 0256 0347 0567 1237 1246 1357 1567 2346 2347'.split()
BA='0157 0358 0478 0578 1268 1278 1568 1578 2347 2356 2367 2678 3456 3458 3467 4568 4678'.split()
def lemma(S,k):
    V=set().union(*S)
    return all(any((frozenset({x})|{u for u in G if frozenset({x,u}) in S}) not in S for x in V-G) for G in S if len(G)==k)
for n,fs in (('small',SM),('ball',BA)):
    for j,a in enumerate(('','A','AB','ABC')):
        S=H.faces([tuple(f+a) for f in fs]); k=2+j
        print(n,'k',k,'faces',len(S),'k-fold',H.kfold(S,k),'lemma',lemma(S,k),'closed split',H.split(S,k) if k<5 else '-',flush=True)
