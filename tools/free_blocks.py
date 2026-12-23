"""Finite two-sided word action in the shift coordinates of (F16).

Rows of a test are triples (output label, input label, word).
The pairing is bilinear. Basis words are strings of single characters.
Use integer parameters and keep products within int64 for exact arithmetic.
"""
from itertools import product
import numpy as np
import scipy.sparse as sp


def word_basis(alphabet, m):
    return tuple(''.join(w) for n in range(m+1)
                 for w in product(alphabet, repeat=n))


def entries(n, triples):
    rows, cols, vals = [], [], []
    for r,c,v in triples:
        if v:
            rows.append(r)
            cols.append(c)
            vals.append(v)
    return sp.csr_matrix((np.array(vals,dtype=np.int64),(rows,cols)),shape=(n,n))


def step(length):
    return sp.diags([1],[-1],shape=(length,length),dtype=np.int64,format="csr")


def diagonal(A,B):
    return sp.block_diag((A,B),format="csr")


def repeat(F,n):
    return sp.kron(sp.eye(n,dtype=np.int64),F,format="csr")


def construct(letters, m, labels, D, H, g, tests, reverse=False):
    """Return S, its commuting letters and the position size in (F21)-(F23).

    First index is the position, second the label, third the word.
    reverse=True deliberately takes the wrong order at the crossing.
    """
    assert len(tests)*H < D
    words = word_basis(letters,m)
    rank = {w:i for i,w in enumerate(words)}
    b = labels * len(words)
    I = sp.eye(b,dtype=np.int64)
    shift = sp.kron(step(D),I,format="csr")

    def crossing():
        for j,test in enumerate(tests):
            for h in range(labels):
                for i in range(labels):
                    for w in words:
                        for v in words:
                            if len(w)+len(v) > m:
                                continue
                            word = v+w if reverse else w+v
                            phi = test.get((h,i,word),0)
                            if phi:
                                row = (D-1-j*H)*b+h*len(words)+rank[w]
                                col = (D-1)*b+i*len(words)+rank[v]
                                yield row,col,phi*g**j

    C = entries(D*b,crossing())
    S = sp.bmat([[shift,None],[C,shift.T]],format="csr")
    B = {}
    for a in letters:
        left = entries(len(words),((rank[a+w],rank[w],1)
                                    for w in words if a+w in rank))
        right = entries(len(words),((rank[w+a],rank[w],1)
                                     for w in words if w+a in rank))
        B[a] = diagonal(repeat(left,D*labels),repeat(right.T,D*labels))
    return S,B,b

