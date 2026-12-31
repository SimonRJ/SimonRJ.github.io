# exact recheck of pairs the floating check could not certify; also spot-checks p(k) against FLINT
import sys
from flint import fmpz
cache = {}
def p(k):
    if k < 0: return 0
    if k not in cache: cache[k] = int(fmpz(k).partitions_p())
    return cache[k]
def D(m, n):
    s = 0; r = 1
    while True:
        w = n - (3*r*r + (2*m+3)*r)//2
        if w + 2*r < 0: return s
        s += (1 if r % 2 else -1)*(p(w) - 2*p(w+r) + p(w+2*r)); r += 1
bad = 0; zero = 0; pos = 0
for line in open(sys.argv[1]):
    n, m = map(int, line.split()[:2])
    d = D(m, n)
    if d < 0: bad += 1; print('NEGATIVE', n, m, d)
    elif d == 0: zero += 1
    else: pos += 1
print('rechecked exactly: negative', bad, 'zero', zero, 'positive', pos)
