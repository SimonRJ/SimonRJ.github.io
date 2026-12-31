"""Check the two forward matching layers used for the six cycles in Nine.lean."""
from pathlib import Path
from ast import literal_eval
from collections import defaultdict
from itertools import permutations
from sys import argv

if not __debug__:
    raise RuntimeError("Run without -O to keep assertions active.")

def transpose(x):
    return tuple(sum(y >= i for y in x) for i in range(1, x[0]+1))

def swap(x):
    return transpose(x) if x == (9,) or x == (1,)*9 else x

def M(x):
    if x == (9,):
        return 7
    if x == (1,)*9:
        return -7
    return x[0]-len(x)

def read_graph(log):
    rows = [defaultdict(dict) for _ in range(5)]
    for line in Path(log).read_text().splitlines():
        if not line.startswith("obs "):
            continue
        _, r, rest = line.split(" ", 2)
        (x,i),(y,j) = map(literal_eval,rest.split(" -> "))
        x,y,r = swap(tuple(x)),swap(tuple(y)),int(r)
        assert M(x)%5 == r and M(y)%5 == (r+1)%5
        assert i not in rows[r][x]
        rows[r][x][i] = y,j
    for r in range(5):
        assert len(rows[r]) == 6
        assert all(set(d) == set(range(5)) for d in rows[r].values())
        assert {v for d in rows[r].values() for v in d.values()} == {
            (y,j) for y in rows[(r+1)%5] for j in range(5)}
    return rows

graph = read_graph(argv[1])
u = (3,1,1,1,1,1,1)
v = (3,2,1,1,1,1)
assert [M(graph[1][u][i][0]) for i in range(5)] == [2,7,7,2,7]
edges = [{(x,y) for x,d in g.items() for y,j in d.values()} for g in graph]
print("All 150 pairs checked. Modified ranks from", u, "are 2,7,7,2,7.")
for r in range(2):
    supported = 0
    bounded = 0
    for ys in permutations(graph[r+1]):
        pairs = list(zip(graph[r],ys))
        if all(pair in edges[r] for pair in pairs):
            supported += 1
            bounded += all(M(y)-M(x) in (1,-4) for x,y in pairs)
    print("Layer",r,"supported matchings",supported,"of which bounded",bounded)
    assert (supported,bounded) == [(16,2),(18,0)][r]
raw = Path(__file__).with_name("Nine.lean").read_text()
rows = [[tuple(x) for x in row] for row in
        literal_eval(raw.split("def sample : Rows := ",1)[1].split("def reverseRow",1)[0])]
assert len(rows) == 6 and len({x for row in rows for x in row}) == 30
missing = []
for row in rows:
    assert len(row) == 5
    assert [M(x)%5 for x in row] == list(range(5))
    assert max(map(M,row))-min(map(M,row)) == 4
    assert [transpose(row[0])] + [transpose(x) for x in row[:0:-1]] in rows
    for r in (0,1):
        pair = row[r],row[r+1]
        if pair not in edges[r]:
            missing.append(pair)
assert missing == [(u,v)]
print("Exactly one of the twelve forward pairs is new:",missing)
