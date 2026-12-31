"""Exact finite checks for the seven-dissection. Run with python3 check_seven.py [N]."""
import sys

N = int(sys.argv[1]) if len(sys.argv) > 1 else 350
L = N + 6  # Phi_3 is shifted down by five.


def unit():
    return [1] + [0] * (L - 1)


def divide(a, h):
    """Divide an integer series by 1-q^h in place."""
    for n in range(h, L):
        a[n] += a[n - h]


def product(*indices):
    """P^2 times j_i for positive i and 1/j_{-i} for negative i."""
    f = unit()
    for i in (0, 0) + indices:
        for residue in ((49,) if not i else (49, 7*abs(i), 49-7*abs(i))):
            for h in range(residue, L, 49):
                if i < 0:
                    divide(f, h)
                else:
                    for n in range(L - 1, h - 1, -1):
                        f[n] -= f[n-h]
    return f


def phi(r):
    f = unit()
    divide(f, 7*r)
    g = f.copy()
    g[0] -= int(r > 1)
    k = 1
    while 49*k*k < L:
        divide(f, 49*k - 7*r)
        divide(f, 49*k + 7*r)
        for n in range(49*k*k, L):
            g[n] += f[n - 49*k*k]
        k += 1
    return g


# Direct counting. After adding parts of size a, f[n][r] counts partitions
# with all parts <= a and length r mod 7. Append the distinguished largest part a.
f = [[0] * 7 for _ in range(N+1)]
counts = [[0] * 7 for _ in range(N+1)]
f[0][0] = counts[0][0] = 1
for a in range(1, N+1):
    for n in range(a, N+1):
        for r in range(7):
            f[n][(r+1) % 7] += f[n-a][r]
            counts[n][(a-1-r) % 7] += f[n-a][r]

# Each tuple is (shift, scalar series, coefficients of 1,c_1,c_2,c_3).
rhs = [
    [(0, product(3,-1,-2), (-1,1,0,0)), (0, phi(1), (2,-1,0,0))],
    [(1, product(-1), (1,0,0,0))],
    [(2, product(2,-1,-3), (0,1,0,0)), (-5, phi(3), (0,1,-1,0))],
    [(3, product(-2), (1,0,1,0))],
    [(4, product(-3), (0,0,-1,0))],
    [],
    [(6, product(1,-2,-3), (-1,0,0,-1)), (-1, phi(2), (0,0,1,-1))],
]
for i, terms in enumerate(rhs):
    for n in range(-5, N+1):
        diff = counts[n].copy() if n >= 0 and n % 7 == i else [0]*7
        for shift, series, weights in terms:
            if n >= shift:
                for r in range(7):
                    diff[r] -= series[n-shift] * weights[min(r,7-r)]
        # Equal entries mean zero at a primitive seventh root.
        if len(set(diff)) != 1:
            raise AssertionError((i, n, diff))
print(f"All seven components agree exactly through q^{N}.")
