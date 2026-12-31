"""Verify the central coefficient bounds below 16000 using exact integers."""

from math import isqrt

LIMIT = 16_000  # exclusive


def partitions(limit):
    """Ordinary partition numbers by Euler's pentagonal recurrence."""
    gaps = [(j * (3*j + d) // 2, 1 if j % 2 else -1)
            for j in range(1, isqrt(limit) + 1) for d in (-1, 1)]
    values = [1]
    for n in range(1, limit):
        count = 0
        for offset, sign in gaps:
            if offset > n:
                break
            count += sign * values[n - offset]
        values.append(count)
    return values


def self_conjugate(limit):
    """Distinct odd partitions by multiplication of the finite product."""
    values = [1] + [0] * (limit - 1)
    for odd in range(1, limit, 2):
        for n in range(limit - 1, odd - 1, -1):
            values[n] += values[n - odd]
    return values


def modified(P, n, m):
    """Number of partitions of n > 0 with exact modified rank m >= 0."""
    count = int(m == n - 2) - int(m == n - 1)
    j = 1
    while True:
        w = n - j*m - j*(3*j - 1)//2
        if w < 0:
            return count
        count += (1 if j % 2 else -1) * (P[w] - (P[w-j] if w >= j else 0))
        j += 1


def check():
    P = partitions(LIMIT)
    S = self_conjugate(LIMIT)
    for p in (5, 7):
        h = (p - 1) // 2
        small = []
        middle = tail = 0
        for n in range(h + 2, LIMIT, p):
            if n < 39:
                bound = sum(modified(P, n, m) - modified(P, n, m+1)
                            for m in range(h, n, p))
                small.append((n, S[n], bound))
            else:
                bound = modified(P, n, h) - modified(P, n, h+1)
                middle += 1
            if bound < S[n] + (2 if n >= 39 else 0):
                raise ArithmeticError('central bound', p, n, bound, S[n])

            if n >= 111:
                # Least m >= floor(n/2) congruent to h modulo p.
                m = n//2 + (h - n//2) % p
                t = n - 1 - m
                g = P[t] - 2*P[t-1] + P[t-2]
                if g < S[n] or g != modified(P, n, m) - modified(P, n, m+1):
                    raise ArithmeticError('tail bound', p, n, t, g, S[n])
                tail += 1
        print(f'p={p}, small (n, sc(n), central coefficient) {small}')
        print(f'p={p}, passed {len(small)} small, {middle} middle, {tail} tail checks')


if __name__ == '__main__':
    check()
