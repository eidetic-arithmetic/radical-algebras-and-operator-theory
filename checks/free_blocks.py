"""Compare the powers of (F23) with all word and position splittings.

Two births, one with words through length zero, one through length one.
The initial operator is zero. Tests here are a short list of linear
functionals in the annihilator, not an exhaustion of that annihilator.
"""
from pathlib import Path
from itertools import product
from random import Random
import sys
import numpy as np
import scipy.sparse as sp

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from tools.free_blocks import construct, word_basis

alphabet = 'ab'
words = word_basis(alphabet,2)
count = len(words)
births = [(0,''),(1,''),(1,'a'),(1,'b')]
nb = len(births)
star = 2*nb
labels = star+1+count


def get_tests(seed):
    rng = Random(seed)
    data = [{(star+1+i,star,w):1 for i,w in enumerate(words)}]
    for _ in range(4):
        test = {}
        for i,j in product(range(nb),repeat=2):
            for w in words:
                if rng.randrange(3) == 0:
                    value = rng.choice((-3,-2,1,2))
                    test[i,j,w] = value
                    test[i+nb,j+nb,w] = -value
        for _ in range(14):
            # Only use auxiliary rows in the independent part.
            test[rng.randrange(star,labels),rng.randrange(labels),
                 rng.choice(words)] = rng.choice((-2,-1,1,3))
        data.append(test)
    return data


def expected(s,D,b,H,g,tests):
    # From (F24), splitting each detected word and each detected
    # integer in all ways, without inspecting the crossing matrix.
    rows,cols,vals = [],[],[]
    for j,test in enumerate(tests):
        size = s-j*H
        if size < 0:
            break
        for (r,c,w),value in test.items():
            for cut in range(len(w)+1):
                a = r*count + words.index(w[:cut])
                f = c*count + words.index(w[cut:])
                for u in range(size+1):
                    rows.append((D+u)*b+a)
                    cols.append((size-u)*b+f)
                    vals.append(value*g**j)
    return sp.csr_matrix((vals,(rows,cols)),shape=(2*D*b,2*D*b),dtype=np.int64)


def marks(D,b):
    # In (F26), drop the two factors 1/sqrt(2). Targets then cost 4.
    n = 2*D*b
    result = []
    for a in [0,nb]:
        X = np.zeros((n,nb),dtype=np.int64)
        Y = np.zeros((nb,n),dtype=np.int64)
        for j,(p,v) in enumerate(births):
            X[(j+a)*count,j] = Y[j,D*b+(j+a)*count] = 1
            for i,(s,u) in enumerate(births):
                if p != s:
                    continue
                for k,w in enumerate(words):
                    if w+v == u:
                        X[D*b+(i+a)*count+k,j] = 1
                        Y[i,(j+a)*count+k] = 1
        result.append((X,Y))
    return result


def target(w):
    return np.array([[int(s == p and w+v == u) for p,v in births]
                      for s,u in births],dtype=np.int64)


def run():
    seen = marks_checked = lost = totalwrong = 0
    for D,H,g in [(8,1,2),(27,5,3),(64,11,5)]:
        data = get_tests(D)
        S,B,b = construct(alphabet,2,labels,D,H,g,data)
        wrong,_,_ = construct(alphabet,2,labels,D,H,g,data,reverse=True)
        assert all((S@A-A@S).nnz == 0 for A in B.values())
        failed = [(wrong@A-A@wrong).nnz for A in B.values()]
        assert min(failed) > 0
        totalwrong += sum(failed)
        n = S.shape[0]
        unit = sp.eye(n,dtype=np.int64,format="csr")
        power = unit
        lifted = marks(D,b)
        left = []
        for w in words:
            P = unit
            for i in w:
                P = P @ B[i]
            left.append(P)
        for w in product(alphabet, repeat=3):
            assert (B[w[0]]@B[w[1]]@B[w[2]]).nnz == 0
        for k in range(2*D):
            if k >= D:
                desired = expected(2*D-1-k,D,b,H,g,data)
                assert (power-desired).nnz == 0
                seen += n*n
            for P,w in zip(left,words):
                moments = [Y @ (power @ (P @ X)) for X,Y in lifted]
                sm = moments[0]+moments[1]
                assert np.array_equal(sm,4*int(k == 0)*target(w))
                marks_checked += sm.size
                if k >= D:
                    lost += np.count_nonzero(moments[0])
            if k == 2*D-1:
                # Each word, including the empty one, has its own nonzero
                # test on the last power. Removing the last row loses one.
                vector = unit[:,star*count]
                rows = [D*b+(star+1+i)*count for i in range(count)]
                probe = sp.hstack([power@P@vector for P in left],format="csr")
                assert np.array_equal(probe[rows,:].toarray(),np.eye(count))
                assert probe[rows[:-1],-1].nnz == 0
            power = S@power
        assert power.nnz == 0
        print(f"D={D}, H={H}, g={g}, dimension {n}, last test {count} independent words")
    assert lost > 0
    print(f"(F24) {seen} high-power entries compared by exact sparse multiplication")
    print(f"(F26) {marks_checked} marked word moments including both orders of the two births")
    print(f"  {lost} nonzero high readings when keeping only the first of two copies")
    print(f"  {totalwrong} nonzero commutator entries with order reversed in (F21)")
    # Every product has at most one crossing in any path. All other moves
    # are partial injections. Even the absolute sum of all nonzero crossing
    # entries, multiplied by the largest power and all marks, fits int64.
    assert labels**2 * count**2 * 5 * 3 * 5**4 * 128 * 2 < 2**63


if __name__ == '__main__':
    run()

