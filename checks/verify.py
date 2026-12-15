#!/usr/bin/env python3
"""Independent finite checks for Distinguishing slice disks with the same boundary kernel.

Run python3 -BS verify.py in this directory. There is no I/O other than the
printed report and reading a5_word.json. Use --emit to print the deterministic
word as JSON. All permutation products act rightmost first.
"""
from itertools import permutations, product
from collections import Counter, deque
from pathlib import Path
import json
import sys

if not __debug__:
    raise RuntimeError("Run without -O. Assertions are the test suite.")


def perm_product(p, q):
    return tuple(p[i] for i in q)


def even(p):
    return sum(x > y for i, x in enumerate(p) for y in p[i+1:]) % 2 == 0


class Table:
    """Index 0 is the identity. Other indices use lexicographic order."""
    def __init__(self, n, alternating=False):
        self.P = [p for p in permutations(range(n)) if not alternating or even(p)]
        ix = {p: i for i, p in enumerate(self.P)}
        self.el = range(len(self.P))
        self.mul = [[ix[perm_product(p, q)] for q in self.P] for p in self.P]
        self.inv = [row.index(0) for row in self.mul]
        self.conj = [[self.mul[self.mul[i][j]][self.inv[i]] for j in self.el] for i in self.el]
        self.comm = [[self.mul[self.conj[i][j]][self.inv[j]] for j in self.el] for i in self.el]
        assert all(self.mul[self.inv[g]][g] == 0 for g in self.el)

    def cyc(self, *cycles):
        p = list(self.P[0])
        for cyc in cycles:
            for i, j in zip(cyc, cyc[1:] + cyc[:1]):
                p[int(i)-1] = int(j)-1
        return self.P.index(tuple(p))

    def trefoil_pairs(self):
        t = self.mul
        for m, n in product(self.el, repeat=2):
            if t[t[m][n]][m] == t[t[n][m]][n]:
                yield m, n

    def subgroup(self, *gens):
        found = {0}
        todo = [0]
        for a in todo:
            for g in gens:
                b = self.mul[a][g]
                if b not in found:
                    todo.append(b)
                    found.add(b)
        return found


def small(n):
    T = Table(n)
    t, iv, act, com = T.mul, T.inv, T.conj, T.comm
    pairs = list(T.trefoil_pairs())
    missing = Counter()
    for m, nu in pairs:
        u = t[nu][iv[m]]
        v = act[m][u]
        values = {}
        for x in T.el:  # Include every possible X, regardless of conjugacy.
            y = act[m][t[x][iv[m]]]
            w_lin = t[y][u]
            w_nonlin = t[com[y][u]][com[u][v]]
            values[x] = (act[w_lin][m], act[w_nonlin][m], act[iv[w_lin]][m])
        for j in range(3):
            possible = [x for x, row in values.items() if row[j] == x]
            missing[j] += int(not possible)
            if j == 1:
                assert (not possible) == (n == 4 and len(T.subgroup(m, nu)) == 24)
        if n == 4 and (m, nu) == (T.cyc("1234"), T.cyc("1243")):
            assert (u, v) == (T.cyc("134"), T.cyc("124"))
            assert com[u][v] == T.cyc("14", "23")
            assert (values[m][1], values[iv[m]][1]) == (iv[m], m)
        if n == 3 and (m, nu) == (T.cyc("12"), T.cyc("23")):
            assert all(x != row[0] for x, row in values.items())
            assert any(x == row[2] for x, row in values.items())
    count = (len(pairs), missing[0], missing[1])
    assert count == {3: (12, 6, 0), 4: (96, 72, 24)}[n]
    print("S%d: %d braid pairs, %d blocked by z1*u, %d by [z1,u][u,v]." %
          (n, *count))
    if n == 3:
        assert missing[2] == 0
        print("Control: inverting z1*u alone removes all six S3 failures.")


def lifts(T, u, v):
    # Positive words in U,V suffice since their images have finite order.
    L, todo = {0: ""}, deque([0])
    while todo:
        a = todo.popleft()
        for gen, tag in [(u, "u"), (v, "v")]:
            b = T.mul[a][gen]
            if b not in L:
                L[b] = L[a] + tag
                todo.append(b)
    assert len(L) == 60
    return [L[j] for j in T.el]


def make_word(T):
    """Construct W as a binary tree. The JSON file stores lifts of constants."""
    t, iv, act, com = T.mul, T.inv, T.conj, T.comm
    a, b = T.cyc("12", "34"), T.cyc("135")
    m, n = t[iv[b]][a], t[iv[a]][t[b][b]]
    assert t[t[m][n]][m] == a and t[m][n] == b
    u = t[n][iv[m]]
    L = lifts(T, u, act[m][u])
    # Values at Y=1 of leaves Y*s^-1 and of five copies of the lift of M.
    layer = [iv[s] for s in range(1, 60)] + [m]*5
    levels = []
    while len(layer) > 1:
        new, controls = [], []
        for A, B in zip(layer[::2], layer[1::2]):
            g = next(g for g in T.el if com[A][act[g][B]] != 0)
            new.append(com[A][act[g][B]])
            controls.append(L[g])
        levels.append(controls)
        layer = new
    h = next(h for h in T.el if act[act[h][layer[0]]][m] != m)
    return {"Y_times_inverse_of": L[1:], "five_extra_copies_of": L[m],
            "right_conjugators": levels, "final_conjugator": L[h]}


def compile_word(T, w, m, n):
    """Re-evaluate the *same old words* at a possibly different braid pair."""
    t, iv, act, com = T.mul, T.inv, T.conj, T.comm
    u = t[n][iv[m]]
    letters = {"u": u, "v": act[m][u]}

    def evaluate(lift):
        h = 0
        for c in lift:
            h = t[h][letters[c]]
        return h

    leaves = [iv[evaluate(word)] for word in w["Y_times_inverse_of"]]
    tail = [evaluate(w["five_extra_copies_of"])] * 5
    levels = [[evaluate(s) for s in row] for row in w["right_conjugators"]]
    h = evaluate(w["final_conjugator"])
    assert len(leaves) == 59 and [len(row) for row in levels] == [32,16,8,4,2,1]

    def func(y):
        vals = [t[y][s] for s in leaves] + tail
        for row in levels:
            vals = [com[vals[2*i]][act[g][vals[2*i+1]]] for i, g in enumerate(row)]
        return act[h][vals[0]]
    return func


def alternating():
    T = Table(5, True)
    word = json.loads(Path(__file__).with_name("a5_word.json").read_text())
    assert word == make_word(T)
    hits = Counter()
    pairs = list(T.trefoil_pairs())
    for m, n in pairs:
        W = compile_word(T, word, m, n)
        size = len(T.subgroup(m, n))
        count = 0
        for x in T.el:
            y = T.conj[m][T.mul[x][T.inv[m]]]
            value = W(y)
            assert (value != 0) == (size == 60 and x == m)
            count += x == T.conj[value][m]
        assert count == (0 if size == 60 else 1)
        hits[(size, count)] += 1
    assert hits == {(1,1):1, (2,1):15, (3,1):20, (5,1):24, (6,1):60,
                    (12,1):120, (60,0):120}
    print("A5: %d braid pairs, %d assignments of X, %d blocked." %
          (len(pairs), len(pairs)*60, hits[(60,0)]))
    print("Counts by (image order, number of solutions):", sorted(hits.items()))


def poly_mul(f, g):
    h = [0]*(len(f)+len(g)-1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            h[i+j] += x*y
    return h


def polynomial_checks():
    # Test Eq. (7) and the module relation using coefficient arrays.
    # Test monic, nonmonic, and negative leading coefficients.
    for p in ([1,-1,1], [-1,2], [2,-1], [-2,3]):
        pk = [1]
        for k in range(1, 13):
            pk = poly_mul(p, pk)
            # g = 1-p^k, f = prefix sums of g without its final zero.
            g = [-a for a in pk]
            g[0] += 1
            f = [sum(g[:j]) for j in range(1, len(g))]
            assert sum(g) == 0 and f[-1] != 0 and poly_mul([1,-1], f) == g
            # z_0 w_1 w_0^-1 with w_i = product(z_{i+j}^f_j) b_i.
            row = [1] + [0]*len(f)
            for j, c in enumerate(f):
                row[j+1] += c
                row[j] -= c
            assert row == pk
            # The trefoil word projects to a reflection condition modulo 3^m.
            if p == [1,-1,1]:
                at_minus = sum(c*(-1)**i for i,c in enumerate(f))
                assert 1-2*at_minus == 3**k
    print("Polynomials: 48 exact checks, including nonmonic factors.")


if __name__ == "__main__":
    if sys.argv[1:] == ["--emit"]:
        print(json.dumps(make_word(Table(5, True)), indent=2))
    elif len(sys.argv) == 1:
        small(3)
        small(4)
        alternating()
        polynomial_checks()
        print("All checks passed.")
    else:
        raise SystemExit("Usage: python3 -BS verify.py [--emit]")
