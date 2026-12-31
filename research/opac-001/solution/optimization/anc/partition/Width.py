"""Direct enumeration checks for the spread theorem at sizes below 39."""
from collections import Counter


def partitions(n, cap):
    if n == 0:
        yield ()
    for first in range(1, min(n, cap) + 1):
        for tail in partitions(n - first, first):
            yield (first,) + tail


def check(n, p, k):
    h = p // 2
    a = Counter()
    s = 0
    for x in partitions(n, n):
        r = x[0] - len(x)
        a[max(2 - n, min(n - 2, r))] += 1
        if x[0] == len(x) and all(x[i] == sum(t > i for t in x)
                                   for i in range(len(x))):
            s += 1
    c = Counter()
    for j in range(2 - n, n):
        c[j] = c[j-p] + a[j] - a[j-1]
    interior = [c[2 - n + p*t] for t in range(1, 2*k)]
    if min(interior) < 2 or c[-h] < s or (c[-h] - s) % 2:
        raise ArithmeticError(p, n, interior, s)
    return n, min(interior), c[-h] - s


if __name__ == '__main__':
    print('p, (N, minimum interior coefficient, central surplus)')
    for p in (5, 7):
        h = p // 2
        print(p, [check(n, p, k)
                  for k, n in enumerate(range(p + h + 2, 39, p), 1)])
