"""Check White's two-row classification for total degrees 1 through 13.

Run with Python 3.10+ and SciPy installed: python research/opac/opac-009/check-opac-009.py
This independent finite calculation accompanies the OPAC-009 page at
https://simonrj.github.io/#opac-009. The general argument
is in https://github.com/pseudoeffective/opac009.

Each partition is (a,b), with b=0 for a singleton. Products are sorted
tuples of partitions. A monomial in h_1,h_2,... is a tuple of indices.
SciPy searches for separating functionals. All certificates are checked
again using only integer arithmetic, including the final inequalities.
"""
from collections import defaultdict

from scipy.optimize import linprog
from scipy.sparse import csr_matrix, diags


def products(n, minimum=(1, 0)):
    """Enumerate multisets of nonempty partitions of length at most two."""
    if n == 0:
        yield ()
        return
    for a in range(minimum[0], n + 1):
        for b in range(min(a, n - a) + 1):
            if (a, b) >= minimum:
                for remaining in products(n - a - b, (a, b)):
                    yield ((a, b),) + remaining


def expand(product):
    """Use Jacobi-Trudi and h_0 = 1 to compute integer coordinates."""
    terms = {(): 1}
    for a, b in product:
        new = defaultdict(int)
        for indices, coeff in terms.items():
            positive = (a, b) if b else (a,)
            new[tuple(sorted(indices + positive))] += coeff
            if b:
                negative = (a + 1, b - 1) if b > 1 else (a + 1,)
                new[tuple(sorted(indices + negative))] -= coeff
        terms = {key: val for key, val in new.items() if val}
    return terms


def split_pair(x, y):
    """White, Theorem 4. Return two summands for any interlaced pair."""
    (a, b), (c, d) = sorted((x, y), reverse=True)
    if b == d == 0:
        return ((a, c),), ((a + 1, 0), (c - 1, 0))
    if d == 0 and a > b and a >= c >= b:
        if a == c:
            return ((a, a), (b, 0)), ((a - 1, b), (a + 1, 0))
        return ((a, 0), (c, b)), ((a, c + 1), (b - 1, 0))
    if a > c >= b > d > 0:
        return ((a, d), (c, b)), ((a, c + 1), (b - 1, d))
    return None


def decomposition(product):
    for i, x in enumerate(product):
        for j in range(i + 1, len(product)):
            pair = split_pair(x, product[j])
            if pair:
                rest = product[:i] + product[i + 1:j] + product[j + 1:]
                return tuple(tuple(sorted(p for p in rest + term if p[0]))
                             for term in pair)
    return None


def check_degree(n):
    vectors = {p: expand(p) for p in products(n)}
    basis = sorted(set().union(*vectors.values()))
    index = {monomial: j for j, monomial in enumerate(basis)}
    rows = [[(index[key], coeff) for key, coeff in row.items()]
            for row in vectors.values()]
    matrix = csr_matrix([[v.get(key, 0) for key in basis]
                         for v in vectors.values()], dtype=float)
    extreme = 0
    for i, (product, vec) in enumerate(vectors.items()):
        parts = decomposition(product)
        if parts:
            left, right = parts
            if len({product, left, right}) != 3 or any(
                    vec.get(key, 0) != vectors[left].get(key, 0) +
                    vectors[right].get(key, 0) for key in basis):
                raise ArithmeticError(f'Invalid decomposition for {product}')
            continue
        # Seek a functional positive on this vector and negative on every
        # other generator. A positive rescaling permits a unit margin.
        signs = [1] * len(vectors)
        signs[i] = -1
        result = linprog([0] * len(basis), A_ub=diags(signs, dtype=float) @ matrix,
                         b_ub=[-1] * len(vectors), bounds=(None, None),
                         method='highs')
        if not result.success:
            raise ArithmeticError(f'No certificate found for {product}')
        witness = [round(float(x) * 10**7) for x in result.x]
        for sign, row in zip(signs, rows):
            if sign * sum(value * witness[k] for k, value in row) >= 0:
                raise ArithmeticError(f'Invalid separator for {product}')
        extreme += 1
    return len(vectors), extreme


if __name__ == '__main__':
    total = nested = 0
    for degree in range(1, 14):
        count, extreme = check_degree(degree)
        print(f'Degree {degree:2d}   {count:4d} products   {extreme:3d} extreme')
        total += count
        nested += extreme
    print(f'{total} products, {nested} separated, {total - nested} decomposed')
    if (total, nested) != (2982, 561):
        raise ArithmeticError('Unexpected enumeration totals')
