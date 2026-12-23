"""Exact finite checks for (Z2)–(Z5), (F2) and (F12), using two independent coordinates."""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb
from collections import defaultdict


def poly_add(a, b):
    c = dict(a)
    for i, j in b.items():
        c[i] = c.get(i, 0) + j
    return {i: j for i, j in c.items() if j}


def scale(a, c):
    return {i: j*c for i, j in a.items() if j*c}


def multiply(a, b, degree):
    c = defaultdict(int)
    for i, x in a.items():
        for j, y in b.items():
            if i + j <= degree:
                c[i + j] += x*y
    return {i: j for i, j in c.items() if j}


def power(a, n, degree):
    r = {0: 1}
    for _ in range(n):
        r = multiply(a, r, degree)
    return r


def evaluate(coeff, a, degree):
    return sum_polys(scale(power(a, j, degree), c) for j, c in coeff.items())


def sum_polys(items):
    p = {}
    for z in items:
        p = poly_add(p, z)
    return p


def check(d, D):
    size = (d+1)*D-1
    indices = [(i,j) for i in range(D) for j in range(d+1) if i+j]
    eps = Q(1, 2**(8*(D+d)**2))
    lam = Q(1, 16)
    t = {1:Q(1)}
    y = {D:1/eps}
    x = poly_add(t, scale(y, -1))

    @lru_cache(None)
    def reduce_xy(i, j):
        if j > d:
            return {}
        if i < D:
            return {(i,j):Q(1)}
        # x^D = eps y - sum_{b>0} binom(D,b) x^(D-b) y^b
        terms = [scale(reduce_xy(i-D,j+1),eps)]
        for b in range(1, min(D,d-j)+1):
            terms.append(scale(reduce_xy(i-b,j+b),-comb(D,b)))
        return sum_polys(terms)

    @lru_cache(None)
    def raw(i, j):
        return multiply(power(x,i,size),power(y,j,size),size)

    def from_t(c):
        # t^n = (x+y)^n. First remove all full groups of D factors.
        terms = []
        for n, a in c.items():
            j, r = divmod(n, D)
            for k in range(min(r,d-j)+1):
                terms.append({(r-k,k+j):a*eps**j*comb(r,k)})
        return sum_polys(terms)

    def wt(i, j):
        return Q(1) if (j==0 and i<=d) or i==0 else lam**((i+j)**2)

    def table_error():
        sums = defaultdict(int)
        for i,j in indices:
            assert from_t(raw(i,j)) == {(i,j):1}
            for k,l in indices:
                out = reduce_xy(i+k,j+l)
                assert from_t(multiply(raw(i,j),raw(k,l),size)) == out
                if (j+l==0 and i+k<=d) or (i+k==0 and j+l<=d):
                    assert out == {(i+k,j+l):1}
                    continue
                for dest, c in out.items():
                    sums[dest] += abs(c)*wt(*dest)/(wt(i,j)*wt(k,l))
        return max(sums.values())

    def norm(v):
        return max((abs(c)*wt(*index) for index,c in v.items()), default=Q(0))

    err = table_error()
    assert err < Q(1,64)
    ntests = 0
    worst = 0
    for k in range(1, D+1):
        if D%k:
            continue
        n = D//k
        for u in [{0:Q(1)}, {0:Q(-1),1:Q(1,8),2:Q(1,64)},
                  {0:Q(1),1:Q(1,16),3:Q(-1,32),size-k:Q(123)}]:
            h = multiply({k:1},u,size)
            z = scale(power(h,n,size),1/eps)
            assert z == multiply(y,power(u,n,size),size)
            # Invert only on the old plus axis. Apply the resulting polynomial
            # to the independently computed element in the full ring.
            old = multiply(t,power(u,n,d),d)
            for j in range(1,d+1):
                P = {}
                for degree in range(1,d+1):
                    residual = (degree==j)-evaluate(P,old,d).get(degree,0)
                    P[degree] = Q(residual)/old[1]**degree
                assert evaluate(P,old,d) == {j:1}
                image = from_t(evaluate(P,z,size))
                error = norm(poly_add(image,{(0,j):-1}))
                worst = max(worst,error)
                ntests += 1
    assert worst < Q(1,16)
    # If the leading order does not divide D, rounding D/k up can lose y.
    if D>=3:
        k = D-1
        wrong = from_t(scale(power({k:1},2,size),1/eps))
        assert wrong.get((0,1),0)==0
    print(f'd={d} D={D}: {size**2} basis products, {ntests} recoveries, '
          f'row bound {float(err):.4g}, largest recovery error {float(worst):.4g}')

    # (F2) and (F12) at a level with one weaker and one stronger norm.
    # Both old norms are sup norms with weights a_j. The stronger new
    # norm has a weighted l1 tail. Use row or total absolute sums throughout.
    def a(j):
        return Q(1, 2**(2*j*j))

    def strong(j):
        return a(j) if j <= d else Q(1, 2**(4*j*j))

    def weak(i,j):
        if not i:
            return a(j)
        if not j and i <= d:
            return Q(1, 2**(5*i*i))
        return Q(1, 2**(12*(i+j)**2))

    def wn(p):
        return max((abs(c)*weak(*idx) for idx,c in p.items()), default=Q(0))

    # The carry has to be chosen after both sets of weights are known.
    eps = Q(1, 2**(64*size**2))
    y = {D:1/eps}
    x = poly_add(t,scale(y,-1))
    reduce_xy.cache_clear()
    raw.cache_clear()
    for j in range(1,d+1):
        assert wn(from_t({j:1})) == a(j)
    tail = max(wn(from_t({j:1}))/strong(j) for j in range(d+1,size+1))
    # First line of F2. A factor of degree at most d is priced at a(j).
    old_error = sum(max(wn(from_t({i+j:1})),strong(i+j))/(a(i)*a(j))
                    for i in range(1,d+1) for j in range(1,d+1) if i+j>d)
    # F12 with the strong truncation.
    high_error = sum(strong(i+j)/(strong(i)*strong(j))
                     for i in range(1,size) for j in range(1,size+1-i) if i+j>d)
    old_mult = max([sum(a(k)/(a(i)*a(k-i)) for i in range(1,k))
                    for k in range(1,d+1)])
    # F12 with the weak plus projection. Check the minus quotient too.
    error_rows = defaultdict(int)
    for i,j in indices:
        for k,l in indices:
            out = reduce_xy(i+k,j+l)
            low = {b:c for (b,r),c in out.items() if not r and b<=d}
            assert low == ({i+k:1} if j==l==0 and i+k<=d else {})
            if i==k==0 and j+l<=d:
                out = poly_add(out,from_t({j+l:-1}))
            for dest,c in out.items():
                error_rows[dest] += abs(c)*weak(*dest)/(weak(i,j)*weak(k,l))
    plus_error = max(error_rows.values(), default=Q(0))
    assert max(tail,old_error,high_error,plus_error)<Q(1,64)
    assert old_mult+max(high_error,plus_error)<1
    print('  Two norms: F2 tail, F2 product, F12 strong, F12 weak bounds =',
          ' '.join(f'{float(v):.4g}' for v in (tail,old_error,high_error,plus_error)))


if __name__ == '__main__':
    for d, D in [(1,2),(2,4),(3,6),(4,6),(3,12)]:
        check(d,D)

