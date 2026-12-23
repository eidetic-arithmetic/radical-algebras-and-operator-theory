"""Exact finite calculations for the shared-equation and copying arguments.

The centroid routine uses rational one-sort coefficient matrices. The number
of parts is over the complex numbers. Fields of definition can differ.
"""
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from sympy import Matrix, eye, zeros


def reduce_columns(matrices):
    return Matrix.hstack(*(m.reshape(m.rows*m.cols, 1) for m in matrices))


def mat_unit(r, c, i, j):
    out = zeros(r, c)
    out[i, j] = 1
    return out


@dataclass
class Splitting:
    endomorphism_dimension: int
    pairs: tuple
    trace_form: Matrix
    radical: tuple

    @property
    def parts(self):
        """Number of independent summands after extension to C."""
        return len(self.pairs) - len(self.radical)

    def last_product(self):
        """For one part return a common eigenpiece, as in (JO70)."""
        if self.parts != 1:
            raise ValueError("split the specification first")
        p, q = self.pairs[0]
        layer = [(eye(p.rows), eye(q.rows))]
        length = 0
        while True:
            products = [(x*u, y*v) for x, y in layer for u, v in self.radical]
            if not products:
                return (*layer[0], length)
            # Keep actual products as a basis. A greedy choice of a single
            # nonzero product can terminate before the longest product.
            pivots = reduce_columns([x for x, _ in products]).rref()[1]
            if not pivots:
                return (*layer[0], length)
            layer = [products[i] for i in pivots]
            length += 1
            if length >= p.rows:
                raise ArithmeticError("non-nilpotent radical")


def centroid(coefficients):
    """Solve (JO59) and (JO60), then compute the radical by trace."""
    c = tuple(Matrix(m) for m in coefficients)
    if not c:
        raise ValueError("nonempty list required")
    a, b = c[0].shape
    if not a*b or any(m.shape != (a, b) or any(x.is_Rational is not True
                                            for x in m) for m in c):
        raise ValueError("use rational matrices of one positive size")
    z = reduce_columns(c)
    if z.rank() != len(c):
        raise ValueError("a basis is required")
    if Matrix.hstack(*c).rank() != a or Matrix.vstack(*c).rank() != b:
        raise ValueError("restrict to the two supports first")
    left = [(mat_unit(a, a, i, j), zeros(b))
            for i, j in product(range(a), repeat=2)]
    right = [(zeros(a), mat_unit(b, b, i, j))
             for i, j in product(range(b), repeat=2)]
    def defect(p, q):
        return reduce_columns([p*x - x*q for x in c]).reshape(a*b*len(c), 1)
    rel = Matrix.hstack(*(defect(p, q) for p, q in left+right))
    endo = [(v[:a*a, :].reshape(a, a), v[a*a:, :].reshape(b, b))
            for v in rel.nullspace()]

    def combine(basis, v):
        return (sum((t*p for t, (p, _) in zip(v, basis)), zeros(a)),
                sum((t*q for t, (_, q) in zip(v, basis)), zeros(b)))

    functionals = z.T.nullspace()
    if functionals:
        perp = Matrix.hstack(*functionals).T
        def extra(p):
            m = perp * reduce_columns([p*x for x in c])
            return m.reshape(m.rows*m.cols, 1)
        test = Matrix.hstack(*(extra(p) for p, _ in endo))
        pairs = tuple(combine(endo, v) for v in test.nullspace())
    else:
        pairs = tuple(endo)
    form = Matrix([[(p*u).trace() for u, _ in pairs] for p, _ in pairs])
    radical = tuple(combine(pairs, v) for v in form.nullspace())
    return Splitting(len(endo), pairs, form, radical)


def induced_space(ambient, u, v):
    """Basis of C for which u C v^T is in the ambient matrix space."""
    u, v = Matrix(u), Matrix(v)
    if u.rank() != u.cols or v.rank() != v.cols:
        raise ValueError("both coordinate maps must be injective")
    vectors = [x.reshape(u.rows, v.rows)
               for x in reduce_columns(ambient).T.nullspace()]
    rows = [(u.T*m*v).reshape(1, u.cols*v.cols) for m in vectors]
    constraints = Matrix.vstack(*rows) if rows else zeros(0, u.cols*v.cols)
    return tuple(c.reshape(u.cols, v.cols) for c in constraints.nullspace())


def weight(d):
    return Fraction(1, 2**d)


def path_vector(path):
    """The finite word includes the empty string and all its prefixes."""
    x = tuple(path)
    return {x[:d]: weight(d) for d in range(len(x)+1)}


def copy_vector(v):
    """Sparse (JO34) on the word basis."""
    out = {}
    for s, a in v.items():
        out[s, s] = a*weight(len(s))
        for d in range(len(s)):
            out[s, s[:d]] = out[s[:d], s] = a*weight(d)
    return {ij: value for ij, value in out.items() if value}


def multiply_prefix(v, s):
    s = tuple(s)
    return {i: c/weight(len(s)) for (i, j), c in copy_vector(v).items() if j == s}


def tensor(x, y):
    return {(i, j): a*b for i, a in x.items() for j, b in y.items() if a*b}


def mass_test(z, d):
    """On a trace tensor, copy both ends and contract the extra coordinates."""
    out = {}
    for (i, j), value in z.items():
        if min(len(i), len(j)) < d:
            continue
        b = copy_vector({j: 1})
        for (k, r), x in copy_vector({i: 1}).items():
            if len(r) != d:
                continue
            for (l, t), y in b.items():
                if t == r:
                    out[k, l] = out.get((k, l), 0) + value*x*y
    return {ij: value for ij, value in out.items() if value}
