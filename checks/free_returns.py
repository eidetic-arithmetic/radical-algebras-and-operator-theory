"""Stress the scale restoration in UC6--UC8 with exact scalar arithmetic."""
from fractions import Fraction as Q
from itertools import product
from math import prod

def multiply(A,B):
    C = {}
    for a,x in A.items():
        for b,y in B.items():
            C[a+b] = C.get(a+b,0)+x*y
    return {d:z for d,z in C.items() if z}

def power_product(factors):
    out = {0:1}
    for P,m in factors:
        for _ in range(m):
            out = multiply(out,P)
    return out

def root_sum(P,delta):
    return sum(abs(x)*delta**d for d,x in P.items())

eps = [Q(1,3),Q(1,13),Q(1,101),Q(1,10007)]
cases = 0
for mults in product((0,1,2),repeat=4):
    if not sum(mults):
        continue
    for sign in (1,-1):
        for u in (1,10**12,10**60):
            Ps = [{1:1,2:sign*u},{1:1,2:-sign*u},{1:1,5:u**3},{1:1,6:-u**10}]
            factors = list(zip(Ps,mults))
            # Measurement after this step sees only later factors.
            for k in range(4):
                delta = Q(1,4*(1+max(abs(z) for P in Ps[:k+1] for z in P.values())))
                assert all(root_sum(P,delta)<=1 for P in Ps[:k+1])
                upper = power_product(factors[k+1:])
                old = power_product(factors[:k+1])
                whole = multiply(upper,old)
                a = Q(1,max(1,max(abs(x)*delta**j for j,x in upper.items())))
                assert max(a*abs(x)*delta**j for j,x in whole.items()) <= 1
                c = a/prod(e**b for e,b in zip(eps,mults))
                arriving = c*prod(e**b for e,b in list(zip(eps,mults))[k+1:])
                restored = arriving*eps[k]**mults[k]
                assert restored == a/prod(e**b for e,b in list(zip(eps,mults))[:k])
                l = 10+k
                E = prod(e**(-l) for e in eps[:k])
                for M in (1,9,24,40):
                    tol = Q(1,2**l)*delta**M/(E*(1+M))
                    assert sum(restored*abs(x)*tol for j,x in upper.items() if j<=M) <= Q(1,2**l)
                    cases += 1
print(cases,"rational comparisons with zero, one and two carries, including cancelling leading corrections.")
print("Restoring the earlier scales never needs the inverse of the current scale.")
print("The comparison estimate is finite. The choice of lengths and the limit require Theorem 22.1.")
