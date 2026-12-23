"""Verify WI2 and the finite algebra behind WI3–WI7 in both presentations."""
from fractions import Fraction
from math import comb
from functools import lru_cache
from itertools import product


def check(d, D, whole):
    eps = Fraction(1, 5)
    size = (d + 1) * D - 1
    basis = [(i,j) for i in range(D) for j in range(d+1) if i+j]

    @lru_cache(None)
    def normal(i, j):
        if j > d:
            return {}
        if i < D:
            return {(i,j): Fraction(1)}
        out = {a: eps*b for a,b in normal(i-D,j+1).items()}
        if whole:
            for r in range(1, min(d-j,D)+1):
                for a,b in normal(i-r,j+r).items():
                    out[a] = out.get(a,0) - comb(D,r)*b
        return {a:b for a,b in out.items() if b}

    def plus(p):
        return {j:b for (i,j),b in p.items() if not i}

    def minus(p):
        return {i:b for (i,j),b in p.items() if not j and i<=d}

    # Plus is a right module projection on all columns but is not multiplicative.
    assert plus(normal(D,0)) == {1: eps}
    for (i,j),r in product(basis,range(1,d+1)):
        got = plus(normal(i,j+r))
        assert got == ({j+r:1} if i==0 and j+r<=d else {})
    # Minus respects arbitrary product samples, including those beyond the cap.
    for (i,j),(u,v) in product(basis,repeat=2):
        assert minus(normal(i+u,j+v)) == ({i+u:1} if j+v==0 and i+u<=d else {})
    # A coefficient space with one low pivot for each order and mixed higher terms.
    # The tensor columns are indexed by coefficient pivot and old power.
    pivots = set()
    for i,r in product(range(1,d+1),repeat=2):
        col = dict(normal(i,r))
        for a,b in normal(i+1,r+1).items():
            col[a] = col.get(a,0) + 7*b
        pivot = min(h+D*k for (h,k),c in col.items() if c)
        assert pivot == i + D*r and pivot not in pivots and pivot <= size
        pivots.add(pivot)
    return (len(basis)*d, len(basis)**2, len(pivots))


for whole in [False, True]:
    data = [check(d,d+1+extra,whole) for d in range(1,7)
            for extra in ([0,1,4] if whole else [0])]
    print('Z2' if whole else 'CI2', 'module pairs, minus products, independent tensor columns',
          *(sum(xs) for xs in zip(*data)))
print('Finite ring checks only. No limiting estimate or completeness claim is tested.')
