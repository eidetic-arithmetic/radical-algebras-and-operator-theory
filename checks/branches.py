"""Finite illustrations for E13. The uniform analytic bounds are proved in the text."""
from math import comb, gcd
from fractions import Fraction as Q
from itertools import combinations

# Inverse near zero for w -> w/i + w^2. Degree n reads through x^(2n+1).
for i in range(1, 7):
    for n in range(1, 19):
        a = [Q(0)] * (n+1)
        for k in range(1, n+1):
            c = (-1)**(k-1) * (comb(2*k-2,k-1)//k) * i**(2*k-1)
            for j in range(min(k,n-k)+1):
                a[k+j] += Q(c*comb(k,j),i**(k-j))
        assert a == [0,1]+[0]*(n-1)
print("Changing order 2 to 4, 108 rational inverse jets recover x^2.")

def rank(columns):
    basis = {}
    for col in columns:
        v = dict(col)
        while v:
            k = min(v)
            if k not in basis:
                basis[k] = {i: Q(u,v[k]) for i,u in v.items()}
                break
            a = v[k]
            for i,u in basis[k].items():
                v[i] = v.get(i,0)-a*u
                if not v[i]:
                    del v[i]
    return len(basis)

count = 0
for l in range(2,10):
    for a,b in combinations(range(1,10),2):
        # y^l and H=y^a+y^b. Distinct rotations may agree at degree a.
        r = gcd(l,a,b)
        e = l//r
        k = (a*e*(e-1)+(b-a)*e*(gcd(l,a)//r-1))//2
        N = k + 3*l
        cols = [{i*l+j*a+t*(b-a):comb(j,t) for t in range(j+1)
                 if i*l+j*a+t*(b-a)<N} for i in range(3) for j in range(e)]
        assert rank(cols) == 3*e
        count += 1
print(count,"two-term jet tests attain the asserted independent column count.")
count = 0
for d in range(2,10):
    for L in range(1,d+1):
        for r in range(1,L+1):
            # b(t)=2+t^r. Columns b(x+y)^i y^j at zero coupling.
            cols = []
            for i in range(d//L+1):
                for j in range(1,d+1):
                    cols.append({(u,j+r*k-u):comb(i,k)*2**(i-k)*comb(r*k,u)
                                 for k in range(i+1) for u in range(r*k+1)
                                 if u<=d and j+r*k-u<=d})
            assert rank(cols) == len(cols)
            count += 1
print(count,"zero-coupling matrices have full column rank.")
