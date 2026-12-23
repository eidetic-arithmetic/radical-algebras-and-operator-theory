"""Independent polynomial and matrix tests for the two Tcaciuc questions."""
from fractions import Fraction as Q
from math import comb, factorial
from pathlib import Path
import random
import sys
import sympy as sy

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.moment_readings import (add, mul, scale, powers, recenter, taylor,
                                    centered_moments, by_factorial, shifted_reading)


def polynomials():
    rng = random.Random(20261213)
    tests = wrong = 0
    for trial in range(12):
        F = {(i,j): Q(rng.randint(-9,9),rng.randint(1,5))
             for i in range(4) for j in range(8)}
        F[0,7] = Q(1)
        h = {2:Q(2),4:Q(-1)}
        N = 10+trial
        H = {N:Q(3),N+1:Q(-2)}
        z = sy.Symbol("z")
        # Independent expansion after substitution in the finite reading.
        def evaluate(p):
            def expr(q):
                return sum(sy.Rational(a)*z**i for i,a in q.items())
            b = expr(p)
            return sy.Poly(sum(sy.Rational(c)*z**i*b**j for (i,j),c in F.items()), z)
        expected = evaluate(add(h,H))-evaluate(h)
        old = taylor(F,h)
        Hp = powers(H,7)
        for l in range(1,8):
            change,low,chosen,tail = recenter(F,h,H,l)
            assert change == add(low,chosen,tail)
            assert expected.as_dict() == {(i,): v for i,v in change.items()}
            stale = add(*(scale(mul(Hp[j],old[j]),(-1)**(j+1))
                          for j in range(1,l)))
            if add(stale,chosen,tail) != change:
                wrong += 1
            tests += 1
    assert wrong == 12*6
    print(f"(M7) {tests} identities before applying a functional")
    print(f"  {wrong} failures when the lower terms use the old point")


def peaks():
    # The sample has exact zeros, a gap pattern and very uneven decay.
    # Include all remainders of n-k modulo l.
    triples = 0
    for l in range(1,7):
        for k in range(4):
            for r in range(l):
                N = 18
                n = l*N+k+r
                def m(i):
                    if i < n or (i-n)%7:
                        return Q(0)
                    return Q((-1)**i,2**(i*i))
                A = 2**12
                p = {N:Q(1),N+1:Q(A)}
                d = shifted_reading(m,p,l,k)
                assert d == comb(l,r)*A**r*m(n)
                # Normalize the chosen term to 1 without extracting a root.
                for i in range(k+1,k+14):
                    assert abs(shifted_reading(m,p,l,i)/d) < Q(1,100)
                for j in range(l+1,l+4):
                    v = abs(shifted_reading(m,p,j,0))
                    # |t|^j v <= 1/100, where t^l=1/d
                    assert (100*v)**l <= abs(d)**j
                triples += 1
    print(f"(M5) {triples} sparse readings, all remainders for powers 1 through 6")


def shifted():
    # Check the full analytic representative in the proof of (M14).
    h = {5:Q(1),6:Q(-5)}
    w = [Q((-2)**i,i+1) for i in range(15)]
    D = len(w)
    F = {(2,0):Q(3),(1,7):Q(1),(0,2):Q(-3)}
    V = taylor(F,h)[0]
    rev = {D-i-1:a for i,a in enumerate(w)}
    full = mul(V,rev)
    projected = mul({i:a for i,a in V.items() if i<D},rev)
    wrong = 0
    # Backward shift on the ambient two-variable polynomial.
    for k in range(45):
        value = sum(b*w[i] for i,b in taylor(F,h)[0].items() if i<D)
        assert full.get(D-1+k,0) == value
        wrong += projected.get(D-1+k,0) != value
        G = {}
        for (i,j),c in F.items():
            if i:
                G = add(G,{(i-1,j):c})
            elif j:
                G = add(G,{(s-1,j-1):a*c for s,a in h.items()})
        F = G
    assert wrong
    print(f"(M14) 45 backward shifts, {wrong} failures after premature truncation")


def resolvent():
    for d in range(2,17):
        T = sy.zeros(d)
        for j in range(d-1):
            T[j+1,j]=1
        e = sy.eye(d)[:,0]
        f = sy.Matrix([[sy.Rational(1,factorial(i+1)) for i in range(d)]])
        for a in (1,-1,sy.Rational(2,3)):
            # Compute via the finite characteristic polynomial at 1/z.
            c = (T-a*e*f).charpoly().all_coeffs()
            assert c[0]==1 and c[1:] == [sy.Rational(a)/factorial(i+1)
                                          for i in range(d)]
    print("(M2) 45 characteristic polynomials for rank-one perturbations")


if __name__ == '__main__':
    polynomials()
    peaks()
    shifted()
    resolvent()
    for M in [1,5,19,128,1000,1000000]:
        assert centered_moments(M,24)==by_factorial(M,24)
    print("Gaussian scaling: 150 rational moments by two formulas")

