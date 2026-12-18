# Independent check: coefficient of s_(3,3,3,3) in X_G (line graph), 4 variables.
# c_lambda = [x^(lambda+delta)] (a_delta * X_G), delta=(3,2,1,0).
from itertools import permutations
from collections import Counter
def coeff(edges):
    n=len(edges); adj=[[i!=j and bool(set(edges[i])&set(edges[j])) for j in range(n)] for i in range(n)]
    # claw-free check
    for x in range(n):
        nb=[a for a in range(n) if adj[x][a]]
        for i in range(len(nb)):
            for j in range(i+1,len(nb)):
                for k in range(j+1,len(nb)):
                    a,b,c=nb[i],nb[j],nb[k]
                    assert adj[a][b] or adj[a][c] or adj[b][c]
    X=Counter(); col=[0]*n
    def bt(v):
        if v==n:
            m=[0]*4
            for c in col: m[c]+=1
            X[tuple(m)]+=1; return
        for c in range(4):
            if all(not(adj[v][u] and col[u]==c) for u in range(v)):
                col[v]=c; bt(v+1)
    bt(0)
    target=(6,5,4,3); tot=0
    for p in permutations(range(4)):
        sgn=(-1)**sum(1 for i in range(4) for j in range(i+1,4) if p[i]>p[j])
        d=[3-p[i] for i in range(4)]  # a_delta monomial x_i^(3-p(i))
        m=tuple(target[i]-d[i] for i in range(4))
        tot+=sgn*X.get(m,0)
    return sum(X.values()), tot
G1=[(1,8),(3,9),(6,7),(4,5),(2,7),(2,6),(2,3),(1,2),(0,5),(0,4),(0,3),(0,1)]
G2=[(2,7),(3,6),(4,5),(6,10),(3,10),(8,10),(1,8),(7,10),(5,9),(4,9),(7,9),(1,9)]
for G in (G1,G2): print(coeff(G))
