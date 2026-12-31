"""Direct enumeration of the obstruction with all ten quotient components empty."""
from collections import Counter, defaultdict


def parts(n, cap):
    if not n:
        yield ()
    for a in range(min(n, cap), 0, -1):
        for tail in parts(n-a, a):
            yield (a,) + tail


def all_cores(n):
    counts = defaultdict(Counter)
    for shape in parts(n, n):
        length = len(shape)
        beads = {a+length-i for i, a in enumerate(shape, 1)}
        if any(t >= 10 and t-10 not in beads for t in beads):
            continue
        bg = sum((-1)**i for i, a in enumerate(shape) if a % 2)
        r = Counter((j-i) % 5 for i, a in enumerate(shape) for j in range(a))
        d, e, f, g, h = (r[i]-r[(i+1) % 5] for i in range(5))
        u, rem = divmod(3*d+2*e+f-h-1, 5)
        assert rem == 0
        alpha = d-u, d+e-2*u, d+e+f-2*u, -h-u, u
        assert sum(alpha) == 1
        crank = sum(i*a for i, a in enumerate(alpha))
        counts[bg][crank] += 1
    return counts


def quotient(poly):
    out = Counter()
    for i in range(min(poly), max(poly)+1):
        out[i] = poly[i] - poly[i-1] + out[i-5]
    assert all(out[i] == 0 for i in range(max(poly)-3, max(poly)+1))
    return out


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O.")
    for n in range(4, 35, 5):
        q = {bg: quotient(poly) for bg, poly in all_cores(n).items()}
        negative = {(bg, i): v for bg, c in q.items() for i, v in c.items() if v < 0}
        assert negative == ({(0, 0): -4} if n == 34 else {})
        if n == 24:
            assert q[0][0] == 8
        if n == 34:
            row = [q[0][i] for i in range(-6, 7)]
            assert row == [4,4,1,20,7,18,-4,18,7,20,1,4,4]
            assert all(-6 <= i <= 6 or not v for i, v in q[0].items())
            print("10-core start coefficients at N=34 and BG=0:", row)
        print(n, "central coefficient by BG-rank", sorted((bg, c[0]) for bg, c in q.items()))
