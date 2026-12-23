"""Independent rational tests of two full enlargements and both norms."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from sympy import Matrix, zeros, eye, kronecker_product
from tools.chaos import multiply, power_product
from tools.simple import two, sup, change, step, divide_x, diagonal, plus


def bound(value):
    """Least integer m with |value| <= 2^m for nonzero rationals."""
    if value==0:
        return "-infty"
    x = abs(value)
    i = int(x.p).bit_length()-int(x.q).bit_length()
    return i+(x>two(i) and 1 or 0)


def verify(P,Q,n,h,l,k,delta):
    d = P.rows
    s = step(P,Q,h,l,k)
    p,q,C,T,G,R,H = [s[t] for t in ('p','q','C','T','G','R','gen')]
    D = p.rows
    J,U = diagonal(d),plus(d)
    assert D==(d+1)**2-1 and H[:,0]==J[:,0]
    assert sup(Q*P.inv())<=two(-1) and sup(R*Q.inv())<=two(-1)
    assert sup(q*p.inv())<=two(-1)
    for old,new in [(P,p),(Q,q)]:
        M = new*J*old.inv()
        assert M[d:2*d,:]==eye(d) and sup(M)<=1
        assert new*U*old.inv()==U
    # Recompute the whole multiplication independently in one variable.
    given = power_product(D)
    assert G*C == given*kronecker_product(G,G)
    # Check the generator by direct successive multiplications.
    gen = J[:,0]
    for j in range(D):
        assert H[:,j]==gen
        gen=multiply(C,gen,J[:,0])
    assert gen==zeros(D,1) and H.rank()==D
    # In the temporary product both inclusions act exactly as required.
    old = power_product(d)
    assert T*kronecker_product(J,J)==J*old
    assert T*kronecker_product(eye(D),U)==U*old*kronecker_product(U.T,eye(d))
    print(f"Step {d} to {D}, negative exponents for eta, lambda, epsilon: {h}, {l}, {k}")
    values = []
    for N in [p,q]:
        table = change(C-T,N)
        # The row sums apply to all bounded complex inputs, including phases.
        err = sup(table)
        assert err<=two(-delta)
        assert sup(change(C,N))<1
        values.append(bound(err))
    print(f"  Bilinear errors bounded by 2 to {values}, tolerance 2 to {-delta}")
    # The price theorem with b_m=2^(-m^2).
    r = sup(change(old,R))
    for m in range(2,D+1):
        assert r**(m-1)<=two(-m*m-2)
        assert (m-1)*two(-delta)<=two(-n-2-m*m)
    # Probe the worst leading coordinate and several mixtures.
    count = 0
    for i in range(d):
        for z in [eye(D)[:,i],Matrix([0 if j<i else (-1)**j*(j+2) for j in range(D)])]:
            for b in range(d):
                target=U[:,b]
                w=G.inv()*divide_x(G*z,G*target)
                assert multiply(C,z,w)==target
                count+=1
        try:
            divide_x(G*U[:,i],G*U[:,i])
        except ValueError:
            pass
        else:
            raise AssertionError('plus-only vector reached itself')
    print(f"  Verified {D**3} structure entries, {count} exact divisions, {d} failed returns")
    return s


def main():
    s = verify(eye(1),eye(1)/2,1,16,8,72,15)
    # At level two, |a|>=1, |b|<=1. The identity
    # (a*x+b*y+c*x*y)(x-b/a*y)=a*epsilon*y holds for d=1.
    for a,b,c in [(1,-1,3),(-2,1,0),(2,0,2**32)]:
        z=Matrix([a,b,c])
        h=Matrix([a,-b,0])/a
        assert sup(s['p']*z)<=1 and sup(s['p']*h)<=1
        assert multiply(s['C'],z,h)==a*s['eps']*plus(1)
    mu2=s['eps']/2
    L2=max(1,sum(j*sum(abs(t) for t in s['P'].inv().row(j)) for j in range(3)))
    assert two(-500)<=two(-8)*min(mu2,1/L2,s['eps'])
    print("  Protected lower bound mu_2 = 2 to",bound(mu2),"and L_2 <= 2 to",bound(L2))
    verify(s['P'],s['Q'],2,512,1024,65536,500)


if __name__=="__main__":
    main()
