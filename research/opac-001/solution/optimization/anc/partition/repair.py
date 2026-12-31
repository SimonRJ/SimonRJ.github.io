"""Regenerate and check the three local matching certificates.

Python 3.10+, standard library only. With no argument, print the Lean
declarations. With a DissectBook.lean path, compare them with that file.
"""
from collections import defaultdict
from itertools import product
from pathlib import Path
import sys


def rank(p, a, z):
    u, b, c, d, v = z
    return -(p + a) // 2 + p * (b + d) + a * (u + v) + c


def energy(z):
    return sum(2 * x * x - x for x in z)


def sources(p):
    groups = defaultdict(list)
    for i, (u, c, v) in enumerate(product(range(-3, 4), repeat=3)):
        j = rank(-p, 1, (u, 0, c, 1, v))
        k = -(j // 5)
        z = (u + k, -p*k, c + k, 1 - p*k, v + k)
        groups[j % 5, energy(z) + 1].append(i)
    return groups


def candidates(p, pair, tag, groups):
    # Each ticket uses one digit for twice its tag plus its shape size.
    # The remaining five digits are the coordinates shifted by four.
    a = 1 if not tag or pair else -1
    correction = 0 if not tag else 6 if pair else -3
    out = defaultdict(list)
    for z in product(range(-4, 6), repeat=5):
        j = rank(p, a, z)
        if not 0 <= j < 5:
            continue
        if not (pair and tag) and z[1] <= z[3]:
            continue
        top = 1 if pair and tag else 2
        for size in range(top):
            key = j, energy(z) + 2*size + correction
            if key in groups:
                code = 2*tag + size
                for x in z:
                    code = 10*code + (x + 4)
                out[key].append(code)
    return out


def pack(words, width):
    return sum(value << (width * i) for i, value in enumerate(words))


def declaration(name, p, pair):
    groups = sources(p)
    blocks = [candidates(p, pair, i, groups) for i in range(2 + pair)]
    choices = {key: sum((block[key] for block in blocks), []) for key in groups}
    # Ordinary sorted pairing within each group already suffices.
    assert all(len(groups[k]) <= len(choices[k]) for k in groups)
    # Distinct residues allow a compact inverse in the Lean certificate.
    occupied = {}

    def assign(i, key, seen):
        for code in choices[key]:
            h = code % 401
            if h in seen:
                continue
            seen.add(h)
            if h not in occupied or assign(*occupied[h][:2], seen):
                occupied[h] = i, key, code
                return True
        return False

    for key in sorted(groups):
        for i in groups[key]:
            if not assign(i, key, set()):
                raise ValueError(f'No assignment for {name} row {i}')
    forward = [0]*343
    inverse = [0]*401
    for h, (i, key, code) in occupied.items():
        forward[i] = code
        inverse[h] = i
    assert all(inverse[code % 401] == i for i, code in enumerate(forward))
    return (f'def book{name} : Book := ⟨401,\n'
            f'  {pack(forward, 20):#x},\n  {pack(inverse, 9):#x}⟩')


if __name__ == '__main__':
    for case in [('BA', 1, False), ('CA', -1, False), ('AE', -1, True)]:
        text = declaration(*case)
        if len(sys.argv) == 1:
            print(text, end='\n\n')
        elif text in Path(sys.argv[1]).read_text(encoding='utf-8'):
            print(case[0], '343 rows reproduced')
        else:
            raise ValueError(f'{case[0]} certificate differs')
