#!/usr/bin/env python3
"""Finite consistency checks for the new passages in manuscript v9.

Run python3 -BS check_revision.py with Python 3.10 or later.
Multiplication of permutations acts on the rightmost argument first.
The procedure uses simple finite models, not external CAS or Lean code.
"""
from itertools import permutations, product
from collections import Counter

if not __debug__:
    raise RuntimeError("Run without -O. The tests use assertions.")


def mul(*args):
    p = args[-1]
    for q in args[-2::-1]:
        p = tuple(q[i] for i in p)
    return p


def inv(p):
    return tuple(p.index(i) for i in range(len(p)))


def conj(p, q):
    return mul(p, q, inv(p))


def even(p):
    return sum(x > y for i, x in enumerate(p) for y in p[i+1:]) % 2 == 0


def test_group(n, alternating=False):
    group = [x for x in permutations(range(n)) if not alternating or even(x)]
    name = ("A" if alternating else "S")+str(n)
    one = tuple(range(n))
    stats = Counter()
    for m, v in product(group, repeat=2):
        if mul(m, v, m) != mul(v, m, v):
            continue
        stats["pairs"] += 1
        c = mul(inv(m), inv(v), m, m)
        assert conj(c, m) == v
        old_solutions, reverse_solutions = [], []
        for x in group:
            stats["cases"] += 1
            w = mul(conj(m, mul(x, inv(m))), v, inv(m))
            assert w == mul(m, x, inv(m), inv(m), v, inv(m))
            # The conjugated variable is Dix's h_2. Recover h_1 uniquely.
            X = conj(c, x)
            assert conj(inv(c), X) == x
            assert mul(c, w) == mul(v, X, inv(m), inv(m))
            h1 = conj(inv(X), v)
            assert conj(X, h1) == v
            orig = x == conj(w, m)
            assert orig == (X == conj(mul(v, X), m))
            assert orig == (m == conj(inv(h1), X))
            # Moving the two meridian endpoints only conjugates the relator.
            R = mul(x, w, inv(m), inv(w))
            assert (R == one) == (inv(R) == one) == orig
            for A, B in ((x, m), (inv(x), m), (x, inv(m))):
                W = mul(A, w, B)
                assert mul(x, W, inv(m), inv(W)) == conj(A, R)
            if orig:
                old_solutions.append(x)
            if x == conj(inv(w), m):
                reverse_solutions.append(x)
        stats["old_fail"] += not old_solutions
        stats["reverse_fail"] += not reverse_solutions
        if n == 3:
            assert bool(old_solutions) == (m == v)
            assert reverse_solutions
    assert (stats["pairs"],stats["cases"]) == {
        "S3":(12,72),"S4":(96,2304),"A5":(360,21600)}[name]
    if name == "S3":
        assert (stats["old_fail"],stats["reverse_fail"]) == (6,0)
        print("S3: blocked by z1*u = 6, by its inverse = 0.")
    print(f'{name}: {stats["pairs"]} trefoil maps, {stats["cases"]} cases. Dix and endpoint identities hold.')
    return stats["cases"]


def seifert_check():
    # Pairs denote Laurent monomials via dictionaries {exponent: coefficient}.
    def times(p, q):
        h = Counter()
        for i, u in p.items():
            for j, v in q.items():
                h[i+j] += u*v
        return {k:v for k,v in h.items() if v}
    def diff(a, b):
        h = Counter(a)
        h.subtract(b)
        return {k:v for k,v in h.items() if v}
    for n in (-2,0):
        V = [[n,2],[1,0]]
        def entry(i,j):
            return {1:V[i][j],0:-V[j][i]}
        det = diff(times(entry(0,0),entry(1,1)),times(entry(0,1),entry(1,0)))
        assert det == {2:-2,1:5,0:-2}
        assert det == times({1:1},times({1:1,0:-2},{-1:1,0:-2}))
    print("Seifert determinants agree for n = -2, 0.")


if __name__ == "__main__":
    seifert_check()
    total = test_group(3) + test_group(4) + test_group(5,True)
    assert total == 23976
    print(f"{total} assignments of the first word. All checks passed.")
