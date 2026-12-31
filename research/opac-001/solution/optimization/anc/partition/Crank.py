"""Integer checks for the four crank progressions. Python 3, standard library."""
from math import isqrt

STOP = 16000
DIRECT = 130
ROWS = (
    # modulus, residue, step, equality cases
    (5, 4, 1, [4, 14, 19]),
    (7, 5, 1, [5, 19]),
    (11, 6, 1, [6]),
    (5, 4, 2, [4, 14]),
)


def partitions(n):
    """Count ordinary partitions at all sizes up to n."""
    p = [1] + [0] * n
    for i in range(1, n+1):
        for j in range(i, n+1):
            p[j] += p[j-i]
    return p


def fixed(n):
    """Use the fixed-point rectangles of Berkovich and Garvan, for N >= 2."""
    s = [0] * (n+1)
    s[0] = s[1] = 1
    d = [1] * (n+1)  # 1/(1-q)
    for a in range(1, isqrt(n+1)):
        if a > 1:
            for i in range(2*a, n+1):
                d[i] += d[i-2*a]
        w = a*(a+2)
        for i in range(w, n+1):
            s[i] += d[i-w]
    return s


def crank(n, m, P):
    """M(m,n) for n>=2 and m>=0 by Berkovich and Garvan, Eq. (3.1)."""
    k = 1
    val = 0
    while True:
        j = n - k*(k-1)//2 - m*k
        if j < 0:
            return val
        diff = P[j] - (P[j-k] if j >= k else 0)
        val += diff if k % 2 else -diff
        k += 1


def coefficient(n, p, b, P, shift=0):
    """Start index -bh + shift, with h=(p-1)/2."""
    def count(m):
        value = crank(n, m, P)
        if b == 1:  # replace the two extreme cranks by +/-(n-p)
            value += int(m == n-p) + int(m == p-n) - int(m == n)
        return value
    return sum(count(m) - count(m+b)
               for m in range(b*(p-1)//2 + shift, n+1, b*p))


def main():
    P = partitions(max(DIRECT, STOP//2))
    s = fixed(STOP-1)
    for p, r, b, expected in ROWS:
        equal, below, direct, tail = [], [], 0, 0
        for n in range(r, STOP, p):
            if n < DIRECT:
                direct += 1
                c = coefficient(n, p, b, P)
                if c == s[n]:
                    equal.append(n)
                if c < s[n]:
                    below.append((n, c-s[n]))
            else:
                tail += 1
                m = (n+1)//2
                m += (b*((p-1)//2) - m) % (p*b)
                t = n-m
                if P[t] - 2*P[t-1] + P[t-2] <= s[n]:
                    raise ArithmeticError((n, p, b, t))
        if equal != expected or below != [(r+p, -2)]:
            raise ArithmeticError((p, b, equal, below))
        for shift in [-b, b]:
            if coefficient(r+p, p, b, P, shift) != 1:
                raise ArithmeticError(("neighbour", p, b, shift))
        print("p=%d b=%d direct=%d tail=%d equality=%s deficit=%s"
              % (p, b, direct, tail, equal, below))


if __name__ == '__main__':
    main()
