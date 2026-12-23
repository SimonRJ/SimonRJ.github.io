"""Enumerate the hat of Smith, Myers, Kaplan & Goodman-Strauss on a torus.
Each kite (i,j,k) is incident to the kth vertex of a regular hexagon.
Centre C(i,j)=(3i, sqrt(3)*(i+2j)), radius 2, kth vertex at angle k*pi/3.
The other three kite vertices are C and the two adjoining edge midpoints.
Kite coordinates derived from the polygon in Craig Kaplan's hatviz
https://github.com/isohedral/hatviz/blob/main/geometry.js
"""
from collections import Counter
HAT = ((0,0,0),(0,0,1),(0,0,4),(0,0,5),(1,-1,1),(1,-1,2),(1,0,3),(1,0,4))
def placements(n):
    """Yield (mirror, sixth_turns, i, j, eight sorted kite indices)."""
    assert n >= 2
    for mirror in [False,True]:
        shape = [(i,-i-j,-k%6) for i,j,k in HAT] if mirror else HAT
        for r in range(6):
            for i in range(n):
                for j in range(n):
                    ids = tuple(sorted(6*((i+x)%n*n+(j+y)%n)+k for x,y,k in shape))
                    yield mirror,r,i,j,ids
            shape = [(-y,x+y,(k+1)%6) for x,y,k in shape]

def validate():
    # Integer units (x, y/sqrt(3)) and doubled x if needed. Work in
    # the two triangular basis vectors (1,0) and (1/2,sqrt(3)/2).
    v = [(2,0),(0,2),(-2,2),(-2,0),(0,-2),(2,-2)]
    edges=Counter()
    for i,j,k in HAT:
        c=(2*i-2*j,2*i+4*j)
        def corner(d):return tuple(x+y for x,y in zip(c,v[d%6]))
        def midpoint(d):return tuple((x+y)//2 for x,y in zip(corner(k),corner(k+d)))
        kite=[c,midpoint(-1),corner(k),midpoint(1)]
        edges.update(zip(kite,kite[1:]+kite[:1]))
    boundary=edges-Counter({(b,a):n for (a,b),n in edges.items()})
    # Same as hatviz, splitting the unique doubled short edge in two
    outline=[(0,0),(-1,-1),(0,-2),(1,-2),(2,-2),(2,-1),(4,-2),(5,-1),
             (4,0),(3,0),(2,2),(0,3),(0,2),(-1,2)]
    assert boundary==Counter(zip(outline,outline[1:]+outline[:1])),boundary


if __name__ == '__main__':
    import json
    from pathlib import Path
    validate()
    print('Boundary agrees with the 13-vertex hat.')
    for size, ids in json.loads(Path(__file__).with_name('hats.json').read_text()).items():
        n = int(size)
        grid = list(placements(n))
        assert len({h[-1] for h in grid}) == 12 * n * n
        assert all(0 <= tile < len(grid) for tile in ids)
        used = [cell for tile in ids for cell in grid[tile][-1]]
        assert len(used) == len(set(used)) == 8 * len(ids)
        missing = sorted(set(range(6*n*n))-set(used))
        print(f'n = {n}, {len(ids)} hats, {len(missing)} empty kites')
        print('Empty (i,j,k)', [(q//6//n, q//6 % n, q%6) for q in missing])
