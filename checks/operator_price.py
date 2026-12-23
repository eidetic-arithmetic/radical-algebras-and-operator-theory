"""Rational tests for universal quotients and balanced recurrences."""
from pathlib import Path
from itertools import product
import sys
from sympy import Matrix, SparseMatrix, Rational, diag, eye, zeros
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.operator_price import rank_reading, ideal_error, frame_bounds


def trace_price():
    total = 0
    for m, d, s in [(2, 7, 4), (3, 3, 3), (5, 4, 4), (2, 17, 17)]:
        # The two offsets j belong to common underlying positions.
        x = Matrix(d, s, lambda i,j: (i+1) if i == j else 0)
        y = Matrix(d, s, lambda i,j: (i+1) if i == j else 0)
        u, v = rank_reading(x, y, m)
        z = x*y.T
        tr = z.trace()
        assert u.T*u == tr*eye(m)
        assert v.T*v == tr*eye(m)/m**2
        assert u == v*m and z.rank() == s
        # Coordinates interleaving a matrix size with the original space
        # are treated as one d-dimensional quotient.
        reduced = Matrix(d, d, lambda i,j: sum((v[j*s*m+k,:]*u[i*s*m+k,:].T)[0]
                                                for k in range(s*m)))
        assert reduced == z
        # An amplified coefficient with zero scalar observation must be
        # annihilated. Each off-position entry and every diagonal difference
        # is checked on the full copy-by-copy matrix of all sorts of inputs.
        w = SparseMatrix(u)*SparseMatrix(v.T)
        values = w.todok()
        for i,j in product(range(d*s), repeat=2):
            constant = values.get((i*m,j*m), 0)
            for a,b in product(range(m), repeat=2):
                assert values.get((i*m+a,j*m+b),0) == (constant if a == b else 0)
                total += 1
        print("Positive test rank", s, "read by", m, "positions, trace norm", tr)
    print("Matrix entries compared with the scalar-block constraints", total)


def nonpositive():
    # Compare against a separate block trace on nonsymmetric inputs, with
    # a nonzero nilpotent component in the m-position model.
    for d, m in [(4, 2), (3, 4), (2, 5)]:
        k = d+1
        x = Matrix(d, k, lambda i,j: 3*i-j*j+i*j+1)
        y = Matrix(d, k, lambda i,j: i*i+j*j-4*i+j)
        u,v = rank_reading(x, y, m)
        z = x*y.T
        def entry(i, j):
            a, b = i//(m*k), j//(m*k)
            if i%m > j%m:
                return 0
            if i%m < j%m:
                return 3*i+7*j-1
            return 5*a+b*b-2 if i%(m*k) == j%(m*k) else 0
        t = Matrix(m*d*k, m*d*k, entry)
        q = Matrix(d, d, lambda i,j: 5*i+j*j-2)
        assert (v.T*t*u).trace() == (q*z).trace()
        assert (v.T*t**2*u).trace() == (q**2*z).trace()
        assert (v.T*t*u).trace() != (q.T*z).trace()
    print("Nonsymmetric readings and their squares", 3)


def recurrence():
    t = Matrix([[0]])
    for n in range(1, 8):
        a = Rational(n, n+1)
        # The block multiplication is performed on all 2^n coordinates.
        t = diag(t*a, t*a)
        d = t.rows//2
        t[d:, :d] = (1-a*a)*eye(d)
        w = Matrix.ones(t.rows, 1)
        for act in [t, t.T]:
            residual = act*w-w
            assert residual.dot(residual)/t.rows == ideal_error(n)
        if n <= 5:
            assert (eye(t.rows) - t.T*t).is_positive_semidefinite
    print("Balanced identity and adjoint tested on", t.rows, "coordinates")
    for n in [0, 1, 2, 5, 10, 100, 1000, 10000]:
        exact = ideal_error(n)
        lo, hi = frame_bounds(n)
        assert lo <= exact <= hi
        if n > 0:
            assert lo < exact < hi
        if n in [10, 100, 1000, 10000]:
            print("Steps", n, "squared error divided by lower bound",
                  f"{float(exact/lo):.9f}")


if __name__ == "__main__":
    trace_price()
    nonpositive()
    recurrence()

