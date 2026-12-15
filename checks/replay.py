#!/usr/bin/env python3
"""Second finite check. No imports from verify.py and no multiplication tables.

Flatten the complete tree into the letters m,n,x and inverse capitals.
Apply a word directly to each of the five symbols, rightmost first.
This evaluates all 60 possible x for the distinguished A5 quotient.
Also check all cases in S3 and S4 by testing the raw relator.
"""
from itertools import permutations, product
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Run with asserts enabled.")


def inverse(w):
    return w[::-1].swapcase()


def conjugate(f, g):
    return f + g + inverse(f)


def bracket(f, g):
    return conjugate(f, g) + inverse(g)


def relator(w):
    return "x" + w + "M" + inverse(w)


def run(word, **images):
    # Substitutions are strings of one-based images, e.g. 231 for (123).
    identity = ''.join(sorted(images["m"]))
    alpha = {k: dict(zip(identity, v)) for k,v in images.items()}
    alpha.update({k.upper(): dict(zip(v, identity)) for k,v in images.items()})
    ops = [alpha[s] for s in reversed(word)]
    def point(i):
        for op in ops:
            i = op[i]
        return i
    return ''.join(map(point, identity))


def all_perms(n):
    return list(map(''.join, permutations('12345'[:n])))


def is_even(s):
    # Evenness from the number of cycles, independently of inversion counting.
    remaining = set(s)
    k = 0
    while remaining:
        x = next(iter(remaining))
        k += 1
        while x in remaining:
            remaining.remove(x)
            x = s[int(x)-1]
    return (len(s)-k)%2 == 0


u, v, y = "nM", "mnMM", "mxMM"


def small(n):
    perms = all_perms(n)
    words = [y+u, bracket(y,u) + bracket(u,v)]
    counts = [0,0]
    for m,nu in product(perms, repeat=2):
        if run("mnmNMN", m=m,n=nu) != perms[0]:
            continue
        for j, w in enumerate(words):
            solutions = [x for x in perms
                         if run(relator(w), m=m, n=nu, x=x) == perms[0]]
            counts[j] += int(not solutions)
    print("S%d raw relator, blocked counts:" % n, counts)
    assert counts == {3:[6,0],4:[72,24]}[n]


def expand():
    obj = json.loads(Path(__file__).with_name("a5_word.json").read_text())
    def rep(w):
        return ''.join({'u':u,'v':v}[s] for s in w)
    layer = [y+inverse(rep(s)) for s in obj['Y_times_inverse_of']]
    layer += [rep(obj['five_extra_copies_of'])]*5
    for row in obj['right_conjugators']:
        layer = [bracket(layer[2*i],conjugate(rep(g),layer[2*i+1]))
                 for i,g in enumerate(row)]
    return conjugate(rep(obj['final_conjugator']),layer[0])


def a5():
    all5 = all_perms(5)
    even = [s for s in all5 if is_even(s)]
    # Use a = (12)(34), b = (135) and derive m = b^-1 a, n = a^-1 b^2.
    subs = dict(m="21435",n="32541")
    m = run("Nm",**subs)
    nu = run("Mnn",**subs)
    assert run("mnm",m=m,n=nu) == subs['m']
    assert run("mn",m=m,n=nu) == subs['n']
    # All 120 relabelings give distinct old maps.
    orbit = {(run("xmX",m=m,x=h),
              run("xnX",m=m,n=nu,x=h)) for h in all5}
    assert len(orbit) == 120
    word = expand()
    assert not any(run(relator(word),m=m,n=nu,x=x) == "12345" for x in even)
    print("A5 expanded band word length before cancellations:",len(word))
    print("A5 chosen epimorphism, zero solutions among 60. Relabeling orbit:",len(orbit))


if __name__ == '__main__':
    small(3)
    small(4)
    a5()
    print("Raw word checks passed.")
