"""Finite models of the trace reading and contraction costs, over Q."""
from fractions import Fraction
from sympy import Matrix


def rank_reading(factors_left, factors_right, m):
    """Pull back the functional with test Z = X Y^T.

    The row order in the ambient space is (quotient coordinate, copy,
    position). X,Y are matrices with one column per copy. Returns two
    matrices of m columns whose product with a transpose is the trace test.
    The complete m-position averaging is placed on the second side.
    """
    x, y = Matrix(factors_left), Matrix(factors_right)
    if m < 1 or int(m) != m or x.shape != y.shape:
        raise ValueError("positive integral width and equal factor sizes required")
    dr = x.rows*x.cols
    def positions(a):
        return Matrix(dr*m, m, lambda i,j:
                      a[i//(a.cols*m), (i//m)%a.cols] if i%m == j else 0)
    return positions(x), positions(y)/m


def ideal_error(n):
    """Squared error after n balanced steps for the identity, without padding.

    Scalar coefficients refer to an orthogonal family of disagreement
    directions and their common starting vector.
    """
    if not isinstance(n, int) or n < 0:
        raise ValueError("use a nonnegative number of steps")
    c = tuple((1 - Fraction(1, 2*(j+1)))/(n+1) for j in range(1, n+1))
    return (1-sum(c))**2 + sum(w*w for w in c)


def frame_bounds(n):
    """Exact simple lower and upper bounds on the squared error."""
    if not isinstance(n, int) or n < 0:
        raise ValueError("use a nonnegative number of steps")
    h = sum(Fraction(1, j+1) for j in range(1, n+1))
    return Fraction(1,n+1), Fraction(1,n+1)+(h*h+1)/(4*(n+1)**2)

