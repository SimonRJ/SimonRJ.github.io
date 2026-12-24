"""Small exact counterexamples to stronger variants for three candidates."""
from collections import Counter
from itertools import combinations, permutations

def tree(left,right):
    edges=[(0,1)]
    v=2
    for i,pair in enumerate((left,right)):
        for length in pair:
            start=i
            for _ in range(length):
                edges.append((start,v))
                start=v
                v+=1
    return edges

def deck(edges,k):
    counts=Counter()
    for retained in combinations(edges,len(edges)-k):
        labels=list(range(len(edges)+1))
        for a,b in retained:
            x,y=labels[a],labels[b]
            labels=[x if z==y else z for z in labels]
        counts[tuple(sorted(Counter(labels).values()))]+=1
    return counts

A=tree((4,2),(1,1))
B=tree((3,1),(3,1))
assert deck(A,4)==deck(B,4)
assert deck(A,3)!=deck(B,3)
print('Four-edge cuts agree for two different 10-vertex trees.')
print('Three-edge multiplicities for (1,1,2,6)',*[deck(t,3)[1,1,2,6] for t in [A,B]])

covers=[(1,4),(1,5),(1,6),(2,6),(2,7),(4,7),(5,7)]
orders=[p for p in permutations(range(1,8)) if all(p.index(i)<p.index(j) for i,j in covers)]
pairs=[]
for a,b in combinations(range(1,8),2):
    num=sum(p.index(a)<p.index(b) for p in orders)
    if len(orders)<=3*num<=2*len(orders):pairs.append((a,b))
print('Poset with a four-element antichain',len(orders),'orders, balanced pairs',pairs)
assert pairs==[(3,4),(3,5),(4,5)]

# K6,6 cannot allocate three indivisible classes of size 4 between its two sides.
edges=[(a,b) for a,b in combinations(range(12),2) if a//4!=b//4 and a%4!=b%4]
assert all(sum(i in edge for edge in edges)==6 for i in range(12))
print('A 6-regular graph with a proper colouring of class sizes 4,4,4', edges)
