"""Rational finite steps of the closed ideal construction.

P, Q map power coordinates to coordinates in which the respective
norms are sup norms. Tables are matrices with inputs in row-major order.
"""
from itertools import product
from math import comb
from sympy import Matrix, Rational, zeros, eye, diag


def two(k):
    return Rational(2)**k


def sup(op):
    """Induced linear sup bound, also an upper bound for a bilinear table."""
    return max(sum(abs(x) for x in op.row(i)) for i in range(op.rows))


def change(C, H):
    """Transport a product by the invertible output map H."""
    G = H.inv()
    d = G.rows
    L = H*C
    chunks = [L[:,i*d:(i+1)*d]*G for i in range(d)]
    return Matrix.hstack(*(sum((G[i,j]*chunks[i] for i in range(d) if G[i,j]),
                                zeros(d,d)) for j in range(d)))


def ring(d, e):
    """The two axes, then the mixed monomials. Parameter x^(d+1)=e*y."""
    labels = ([(i,0) for i in range(1,d+1)] +
              [(0,j) for j in range(1,d+1)] +
              list(product(range(1,d+1),repeat=2)))
    D = len(labels)
    C, temp = zeros(D,D*D), zeros(D,D*D)
    Cgen = zeros(D,D)
    for row,(i,j) in enumerate(labels):
        for col,(k,l) in enumerate(labels):
            carry, r = divmod(i+k,d+1)
            s = j+l+carry
            if s<=d:
                out = labels.index((r,s))
                C[out,row*D+col] = e**carry
                if not carry and min(r,s)==0:
                    temp[out,row*D+col] = 1
        # y=x^(d+1)/e, so this is the change to the powers of x.
        Cgen[i+(d+1)*j-1,row] = e**(-j)
    return labels,C,temp,Cgen


def diagonal(d):
    return Matrix.vstack(eye(d),eye(d),zeros(d*d,d))


def plus(d):
    return Matrix.vstack(zeros(d,d),eye(d),zeros(d*d,d))


def powers_of_sum(d,e):
    """Columns are (x+y)^k, k=1..D in powers of x."""
    D = (d+1)**2-1
    H = zeros(D,D)
    for k in range(1,D+1):
        for j in range(0,min(k,(D-k)//d)+1):
            H[k+d*j-1,k-1] = comb(k,j)*e**(-j)
    return H


def step(P,Q,h,l,k):
    """h, l and k are positive base-two exponents for eta, lambda, epsilon."""
    d = P.rows
    e = two(-k)
    labels,C,T,G = ring(d,e)
    R = diag(*(two(-h*i*i) for i in range(1,d+1)))
    weights = diag(*(two(-l*(i+j)**2) for i,j in labels if i and j))
    p = diag(Q,P,weights)
    q = diag(R,Q,weights/2)
    generators = G.inv()*powers_of_sum(d,e)
    return dict(d=d,eps=e,R=R,p=p,q=q,C=C,T=T,G=G,
                gen=generators,P=p*generators,Q=q*generators,labels=labels)


def divide_x(z, b):
    """Find h with z*h=b in the truncated positive power ideal, if possible."""
    D = z.rows
    h = zeros(D,1)
    if all(v==0 for v in b):
        return h
    if all(v==0 for v in z):
        raise ValueError("zero multiplier")
    j = next(i for i,v in enumerate(z) if v!=0)
    if any(b[:j+1]):
        raise ValueError("target meets the excluded degrees")
    for k in range(0,D-1-j):
        h[k] = (b[j+k+1]-sum(z[j+k-r]*h[r] for r in range(k)))/z[j]
    return h

