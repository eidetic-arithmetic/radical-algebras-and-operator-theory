"""Independent finite tests of copying, trace contraction and splitting."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product, combinations
import sys
from sympy import Matrix, zeros, eye, diag, kronecker_product
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.operator_choices import (centroid, induced_space, mat_unit, reduce_columns,
                                    weight, path_vector, copy_vector, multiply_prefix,
                                    tensor, mass_test)


def scaled(z, f):
    return {k: f*a for k, a in z.items() if f*a}


def add(x, y):
    keys = x.keys() | y.keys()
    return {k: x.get(k, 0)+y.get(k, 0) for k in keys if x.get(k, 0)+y.get(k, 0)}


def tree_checks():
    words = list(product(range(3), repeat=4))
    nodes = sorted({w[:i] for w in words for i in range(len(w)+1)})
    projections, trace = 0, 0
    for w in words:
        x = path_vector(w)
        z = tensor(x, x)
        assert copy_vector(x) == z
        for s in nodes:
            assert multiply_prefix(x, s) == (x if w[:len(s)] == s else {})
            projections += 1
        for d in range(5):
            assert mass_test(z, d) == scaled(z, weight(d)**2)
            trace += 1
    # A false path can copy itself and fail the next trace test.
    for s in nodes:
        x = path_vector(s)
        z = tensor(x, x)
        assert copy_vector(x) == z
        assert mass_test(z, len(s)+1) == {} and z

    # Off the diagonal the contractible coordinates stop at the first
    # mismatch. This compares with a direct sum over all prefix positions.
    off = 0
    for i in range(0, len(words), 3):
        for j in range(1, len(words), 9):
            x, y = path_vector(words[i]), path_vector(words[j])
            z = tensor(x, y)
            for d in range(5):
                coefficient = sum(a*y.get(s, 0) for s, a in x.items() if len(s) == d)
                assert mass_test(z, d) == scaled(z, coefficient)
                off += 1
    a, b = path_vector(words[-1]), path_vector(words[0])
    for d in range(5):
        z = add(scaled(tensor(a, a), 2), scaled(tensor(b, b), -3))
        assert mass_test(z, d) == scaled(z, weight(d)**2)
    print("Words", len(words), "nodes", len(nodes), "prefix tests", projections)
    print("Matching and nonmatching trace tests", trace, off,
          "false next letters rejected", len(nodes))


def formal_trace():
    # Direct matrix computation using an independent two-ended factorization.
    basis = [(), (1,), (2,), (1, 2), (2, 1)]
    n = len(basis)
    m = Matrix.hstack(*[Matrix([F(1, 2**len(t)) if t == u[:len(t)] else 0
                               for t in basis]) for u in basis])
    z = diag(3, -5)
    a = Matrix([[1, 2], [-1, 1], [3, 0]])
    b = Matrix([[5, 1], [4, -3]])
    c = Matrix([[3, 0], [4, 9]])
    x, y = m[:, 3], m[:, 4]
    # A common test vector in every slot is recovered by a single operator,
    # before summing two distinct labels with nonorthogonal codes.
    h = Matrix([3, -2])
    r = Matrix([1, 0])
    swap = kronecker_product(eye(n), r*h.T, eye(2))
    w = zeros(3, 4*n)
    expected = zeros(3, 4*n)
    for f, s, g in [(x, b[:, 0], z), (y, b[:, 1], c)]:
        w += a*g*kronecker_product(f, s, eye(2)).T
        expected += (h.T*s)[0]*a*g*kronecker_product(f, r, eye(2)).T
    assert w*swap.T == expected
    assert w*swap != expected
    print("Restored the initial test in two slots from", expected.cols, "columns")


def split_checks():
    assert centroid([eye(2)]).endomorphism_dimension == 4
    assert centroid([eye(2)]).parts == 1
    a = diag(1, 1, 0, 0)
    b = eye(4)-a
    assert centroid([a, b]).parts == 2
    c = Matrix([[0, -1], [1, 0]])
    # The two complex factors of Q[i] do not split over Q.
    assert centroid([eye(2), c]).parts == 2
    assert centroid([eye(4), diag(0, 1, 2, 3)]).parts == 1
    # A power-truncated polynomial algebra with each rank doubled.
    counts = []
    for d in range(1, 5):
        j = zeros(d)
        for i in range(d-1):
            j[i, i+1] = 1
        j = kronecker_product(j, eye(2))
        cs = [j**i for i in range(d)]
        info = centroid(cs)
        assert len(info.pairs) == d and info.parts == 1
        p, q, length = info.last_product()
        assert p.rank() == q.rank() == 2 and length == d-1
        assert all((p*c - c*q).is_zero_matrix for c in cs)
        assert all((p*u).is_zero_matrix for u, _ in info.radical)
        counts.append(length)
    print("Lengths of last nonzero products", counts, "all final ranks", 2)

    # Every reduced matrix-unit system of size <= 3 x 3. The blocks are
    # independently computed as components of the bipartite incidence graph.
    totals = [0]*4
    for m, n in product(range(1, 4), repeat=2):
        cells = list(product(range(m), range(n)))
        for length in range(max(m, n), m*n+1):
            for chosen in combinations(cells, length):
                if len({i for i,j in chosen}) < m or len({j for i,j in chosen}) < n:
                    continue
                blocks = [{i} for i in range(m+n)]
                for i,j in chosen:
                    t, u = blocks[i], blocks[m+j]
                    for v in t|u:
                        blocks[v] = t|u
                number = len({tuple(sorted(s)) for s in blocks})
                cs = [mat_unit(m, n, i, j) for i,j in chosen]
                info = centroid(cs)
                assert info.parts == number and not info.radical
                totals[number] += 1
    print("Reduced matrix-unit spaces by number of parts", totals[1:])


def induced():
    # Compare the line through I_4 with its forced extra equations.
    blocks = [kronecker_product(mat_unit(2, 2, i, j), eye(2))
              for i, j in product(range(2), repeat=2)]
    for dim in range(2, 5):
        u = eye(4)[:, :dim]
        got = induced_space(blocks, u, u)
        expected = [x[:dim, :dim] for x in blocks if u*x[:dim, :dim]*u.T == x]
        assert len(got) == len(expected) and reduce_columns(got+tuple(expected)).rank() == len(got)
    compare = induced_space([eye(4)], eye(4), eye(4))
    assert len(compare) == 1 and len(got) == 4
    print("Full equations on the same rank-four support", len(compare), len(got))


if __name__ == "__main__":
    tree_checks()
    formal_trace()
    split_checks()
    induced()

