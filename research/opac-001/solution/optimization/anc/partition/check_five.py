"""Exact finite checks for the five-dissection. Run with python3 check_five.py [N]."""
import sys

N = int(sys.argv[1]) if len(sys.argv) > 1 else 500
L = N + 3  # Phi_2 is shifted down by two.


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
        for residue in ((25,) if not i else (25, 5*abs(i), 25-5*abs(i))):
            for h in range(residue, L, 25):
                if i < 0:
                    divide(f, h)
                else:
                    for n in range(L - 1, h - 1, -1):
                        f[n] -= f[n-h]
    return f


def phi(r):
    f = unit()
    divide(f, 5*r)
    g = f.copy()
    g[0] -= 1
    k = 1
    while 25*k*k < L:
        divide(f, 25*k - 5*r)
        divide(f, 25*k + 5*r)
        for n in range(25*k*k, L):
            g[n] += f[n - 25*k*k]
        k += 1
    return g


# Direct counting. After adding parts of size a, f[n][r] counts partitions
# with all parts <= a and length r mod 5. Append the distinguished largest part a.
f = [[0] * 5 for _ in range(N+1)]
counts = [[0] * 5 for _ in range(N+1)]
f[0][0] = counts[0][0] = 1
for a in range(1, N+1):
    for n in range(a, N+1):
        for r in range(5):
            f[n][(r+1) % 5] += f[n-a][r]
            counts[n][(a-1-r) % 5] += f[n-a][r]

# Each tuple is (shift, scalar series, coefficients of 1,c_1,c_2).
# d_2^2=c_1-2, d_1 d_2=c_2-c_1.
rhs = [
    [(0, product(2,-1,-1), (1,0,0)), (0, phi(1), (-2,1,0))],
    [(1, product(-1), (1,0,0))],
    [(2, product(-2), (0,1,0))],
    [(3, product(1,-2,-2), (0,-1,0)), (-2, phi(2), (0,-1,1))],
    [],
]
for i, terms in enumerate(rhs):
    for n in range(-5, N+1):
        diff = counts[n].copy() if n >= 0 and n % 5 == i else [0]*5
        for shift, series, weights in terms:
            if n >= shift:
                for r in range(5):
                    diff[r] -= series[n-shift] * weights[min(r,5-r)]
        # Equal entries mean zero at a primitive fifth root.
        if len(set(diff)) != 1:
            raise AssertionError((i, n, diff))
print(f"All five components agree exactly through q^{N}.")
