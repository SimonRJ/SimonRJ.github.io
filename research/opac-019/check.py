"""Exact check of the formulas in paper.tex. Run: python3 check.py   (under a minute, no packages needed)

1. kappa(Phi, U_s) for every node s against the published lists of Hopkins and Postnikov
   (Algebr. Comb. 2 (2019), appendix).
2. kappa(Phi) from the index of connection against the closed forms in the paper's table.
3. For small root systems: the projection of every long root is tested directly. Its gauge in the
   root polytope of the slice is bounded from below by the linear form of the proof and from above
   by an explicit combination of roots of the slice, which is found by a search.
"""
from fractions import Fraction as F
from itertools import combinations


def gram(t, n):
    L = [F(2)]*n; E = [(i, i+1) for i in range(n-1)]
    if t == 'B': L[-1] = F(1)
    if t == 'C': L = [F(1)]*(n-1)+[F(2)]
    if t == 'D': E = [(i, i+1) for i in range(n-2)]+[(n-3, n-1)]
    if t == 'E': E = [(0, 2), (1, 3)]+[(i, i+1) for i in range(2, n-1)]     # Bourbaki's numbers minus 1
    if t == 'F': L = [F(2), F(2), F(1), F(1)]
    if t == 'G': L = [F(2, 3), F(2)]
    G = [[F(0)]*n for _ in range(n)]
    for i in range(n): G[i][i] = L[i]
    for i, j in E: G[i][j] = G[j][i] = -max(L[i], L[j])/2
    return G


def det(M):
    M = [r[:] for r in M]; d = F(1); n = len(M)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c]), None)
        if p is None: return F(0)
        if p != c: M[c], M[p] = M[p], M[c]; d = -d
        d *= M[c][c]
        for r in range(c+1, n):
            q = M[r][c]/M[c][c]
            M[r] = [x-q*y for x, y in zip(M[r], M[c])]
    return d


def solve(A, y):
    """The solution of A x = y, or None when A is singular."""
    n = len(A); M = [r[:]+[v] for r, v in zip(A, y)]
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c]), None)
        if p is None: return None
        M[c], M[p] = M[p], M[c]; M[c] = [x/M[c][c] for x in M[c]]
        for r in range(n):
            if r != c and M[r][c]: M[r] = [x-M[r][c]*z for x, z in zip(M[r], M[c])]
    return [r[n] for r in M]


def node_values(t, n):
    """2 - (|a|^2/|a_s|^2) f(Phi)/f(Phi_s) for every node s."""
    G = gram(t, n); C = [[2*G[i][j]/G[j][j] for j in range(n)] for i in range(n)]; f = det(C); long = max(G[i][i] for i in range(n))
    return [2-long/G[s][s]*f/(det([[C[a][b] for b in range(n) if b != s] for a in range(n) if a != s]) if n > 1 else 1) for s in range(n)]


def roots(G):
    n = len(G); todo = [tuple(int(i == j) for j in range(n)) for i in range(n)]; S = set(todo)
    while todo:
        r = todo.pop()
        for i in range(n):
            q = list(r); q[i] -= int(2*sum(r[j]*G[j][i] for j in range(n))/G[i][i]); q = tuple(q)
            if q not in S: S.add(q); todo.append(q)
    return sorted(S)


def direct(t, n):
    """Every slice U_J spanned by simple roots, every long root outside: gauge of the projection."""
    G = gram(t, n); R = roots(G); ip = lambda x, y: sum(x[i]*G[i][j]*y[j] for i in range(n) for j in range(n) if x[i] and y[j])
    long = max(ip(r, r) for r in R); best = F(1); tested = 0
    for k in range(1, n):
        for J in combinations(range(n), k):
            H = [[G[a][b] for b in J] for a in J]; inside = [r for r in R if all(r[i] == 0 for i in range(n) if i not in J)]; seen = {}
            for a in R:
                if ip(a, a) != long or all(a[i] == 0 for i in range(n) if i not in J): continue
                p = tuple(solve(H, [sum(a[i]*G[i][j] for i in range(n)) for j in J]))
                if p in seen: continue
                full = [F(0)]*n
                for j, v in zip(J, p): full[j] = v
                value = 2*ip(full, full)/long
                assert all(2*ip(full, b)/long <= 1 for b in inside), 'the linear form exceeds 1'
                seen[p] = value
                if value:      # p = sum of x_b b with x_b >= 0, only roots b where the linear form is 1, and sum x_b = value
                    top = {b for b in inside if 2*ip(full, b)/long == 1}; order = sorted(inside, key=lambda b: b not in top)
                    for B in combinations(order, k):
                        x = solve([[F(b[j]) for b in B] for j in J], list(p))
                        if x and all(v == 0 or (v > 0 and b in top) for v, b in zip(x, B)) and sum(x) == value: break
                    else: raise AssertionError(('no combination found', t, n, J, p))
                tested += 1; best = max(best, value)
    return best, tested


# The published lists are for the coroots, so B and C change places and F4 and G2 are reversed.
HP = {('G', 2): '1/2 3/2', ('F', 4): '3/2 11/6 5/3 1', ('E', 6): '5/4 3/2 17/10 11/6 17/10 5/4', ('E', 7): '3/2 12/7 11/6 23/12 28/15 7/4 4/3', ('E', 8): '7/4 15/8 27/14 59/30 39/20 23/12 11/6 3/2'}
CLOSED = {'A': lambda n: 2-F(1, (n+1)//2)-F(1, (n+2)//2), 'B': lambda n: 2-F(1, n-1), 'C': lambda n: 2-F(2, n), 'D': lambda n: 2-F(1, n-2)}
EXC = {('E', 6): F(11, 6), ('E', 7): F(23, 12), ('E', 8): F(59, 30), ('F', 4): F(11, 6), ('G', 2): F(3, 2)}

if __name__ == '__main__':
    for (t, n), s in HP.items():
        assert node_values(t, n) == [F(x) for x in s.split()], (t, n)
        print(f'{t}{n}: all {n} nodes agree with the published list')
    for n in range(4, 26):
        assert node_values('A', n) == [F(i-1, i)+F(n-i, n-i+1) for i in range(1, n+1)], n
        assert node_values('B', n) == [F(2*i-1, i) for i in range(1, n)]+[F(2*n-4, n)], n
        assert node_values('C', n)[1:] == [F(2*i-2, i) for i in range(2, n+1)], n
        assert node_values('D', n) == [F(2*i-1, i) for i in range(1, n-1)]+[F(2*n-4, n)]*2, n
    print('A_n, B_n, C_n, D_n: all nodes agree with the published list for n = 4 to 25')
    for t, f in CLOSED.items():
        for n in range({'A': 2, 'B': 2, 'C': 3, 'D': 4}[t], 26): assert max([F(1)]+node_values(t, n)) == max(F(1), f(n)), (t, n)
        print(f'{t}_n: closed form right up to n = 25')
    for (t, n), v in EXC.items(): assert max(node_values(t, n)) == v, (t, n)
    print('exceptional types: maxima right')
    for t, n in [('A', 2), ('A', 3), ('A', 4), ('B', 2), ('B', 3), ('C', 3), ('D', 4), ('G', 2), ('B', 4), ('C', 4), ('F', 4)]:
        v, k = direct(t, n)
        assert v == max([F(1)]+node_values(t, n)), (t, n, v)
        print(f'{t}{n}: kappa = {v}, found directly from {k} projections')
