"""Exact finite interpolation of one dense orbit, over the rationals.

A clock list can be rationally dependent. The low-degree requirement
is tested in the chosen truncation, rather than assumed at all degrees.
"""
from itertools import combinations_with_replacement
from math import factorial
from sympy import Matrix, Rational, zeros, eye, diag


def frequency_column(D, degree, frequency):
    """Nonconstant coefficients of t^degree exp(frequency*t) through t^D."""
    frequency = Rational(frequency)
    return Matrix([0 if j < degree else
                   frequency**(j-degree) / factorial(j-degree)
                   for j in range(1, D+1)])


def filtered_basis(times, q, D):
    """Return basis labels (factor indices), columns and unscaled constants."""
    if not (1 <= q < D):
        raise ValueError('require 1 <= order < dimension')
    rates = (0, *map(Rational, times))
    keys, echelon, columns = [], {}, []
    for degree in range(1, D+1):
        for key in combinations_with_replacement(range(len(rates)), degree):
            w = sum(rates[i] for i in key)
            col = frequency_column(D, degree, w)
            v = list(col)
            for j in sorted(echelon):
                if v[j]:
                    v = [a-v[j]*b for a,b in zip(v, echelon[j])]
            first = next((j for j,c in enumerate(v) if c), None)
            if first is None:
                if degree <= q:
                    raise ValueError('low-degree relation or insufficient truncation')
                continue
            echelon[first] = [a/v[first] for a in v]
            keys.append(key)
            columns.append(col)
            if len(keys) == D and degree > q:
                break
        if len(keys) == D and degree >= q:
            break
    if len(keys) != D:
        raise ArithmeticError("the coordinate monomials must span")
    cols = Matrix.hstack(*columns)
    frequencies = [sum(rates[i] for i in key) for key in keys]
    products = Matrix.hstack(*(
        frequency_column(D, len(x)+len(y), frequencies[i]+frequencies[j])
        for i,x in enumerate(keys) for j,y in enumerate(keys)))
    structure = cols.inv()*products
    for (i,j), value in structure.todok().items():
        if value and len(keys[i]) > len(keys[j//D])+len(keys[j%D]):
            raise ArithmeticError("the filtration is not multiplicative")
    return keys, cols, structure


def power_product(d):
    """Matrix representing the old product on E_d in the power basis."""
    a = zeros(d,d*d)
    for i in range(d):
        for j in range(d-i-1):
            a[i+j+1,i*d+j] = 1
    return a


def multiply(C, x, y):
    """Apply an arbitrary multiplication table, indexed by (left,right)."""
    out = zeros(C.rows,1)
    for i,u in enumerate(x):
        if u:
            out += u*C[:,i*C.rows:(i+1)*C.rows]*y
    return out


def transport(keys, targets, d, eta):
    """Columns are the transported basis vectors, including the projected part.

    The section of the old power algebra is provided by the initial powers
    of the distinguished generator. All other basis vectors are split into
    that section of the image and their difference from it in the kernel.
    """
    eta = Rational(eta)
    if not (0 < eta < 1):
        raise ValueError('kernel scale must lie between zero and one')
    factors = [eye(d)[:,0]]+[Matrix(y) for y in targets]
    C = power_product(d)
    D = len(keys)
    H = zeros(D,D)
    extra = d
    for j,key in enumerate(keys):
        proj = factors[key[0]]
        for i in key[1:]:
            proj = multiply(C,proj,factors[i])
        H[:d,j] = proj
        if key != (0,)*len(key) or len(key)>d:
            H[extra,j] = eta**(len(key)**2)
            extra += 1
    if extra != D:
        raise ValueError("missing powers of the generator")
    return H


def scaled_table(keys, structure, H, n):
    """Apply the time dilation (None gives the graded limit) and the kernel scale."""
    D = len(keys)
    scaled = zeros(D, D**2)
    for (i,ij),value in structure.todok().items():
        i1,i2 = divmod(ij,D)
        loss = len(keys[i1])+len(keys[i2])-len(keys[i])
        if loss == 0:
            scaled[i,ij] = value
        elif n is not None:
            scaled[i,ij] = value/Rational(n)**loss
    # H^{-1} is very sparse. Compute the change of the two inputs separately.
    G = H.inv()
    left = H*scaled
    slices = [left[:,i*D:(i+1)*D]*G for i in range(D)]
    return Matrix.hstack(*(sum((G[i,j]*slices[i] for i in range(D) if G[i,j]),
                               zeros(D,D)) for j in range(D)))


def orbit(C, t, n, rate=1):
    """t exp(n rate t) by explicit iteration of left multiplication."""
    total, term = t.copy(), t.copy()
    for i in range(1,C.rows):
        term = Rational(n*rate,i)*multiply(C,t,term)
        total += term
    return total
