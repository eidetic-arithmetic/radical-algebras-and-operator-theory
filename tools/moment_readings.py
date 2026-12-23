"""Finite arithmetic for the moment and perturbation constructions.

All polynomials are sparse dictionaries of rational coefficients. The
two-degree solver uses an input coefficient c=d. Thus the scale t is one.
For a general nonzero target the single-equation scale has t**l=c/d.
"""
from fractions import Fraction as Q
from math import comb, prod


def add(*terms):
    v = {}
    for p in terms:
        for i, a in p.items():
            v[i] = v.get(i, Q(0))+a
    return {i: a for i,a in v.items() if a}


def mul(p, q):
    v = {}
    for i,a in p.items():
        for j,b in q.items():
            v[i+j] = v.get(i+j,Q(0))+a*b
    return {i: a for i,a in v.items() if a}


def scale(p, a):
    return {i: a*b for i,b in p.items() if a*b}


def powers(p, k):
    out = [{0: Q(1)}]
    for j in range(k):
        out.append(mul(out[-1],p))
    return out


def taylor(F, h):
    """The j-th entry is [w**j] F(z,h(z)+w)."""
    n = max((b for a,b in F),default=0)
    terms = powers(h,n)
    result = [{} for _ in range(n+1)]
    for (a,b),c in F.items():
        for j in range(b+1):
            p = mul({a:c*comb(b,j)},terms[b-j])
            result[j] = add(result[j],p)
    return result


def recenter(F, h, H, l):
    """Return the left side and the three groups on the right of (M7)
    as polynomials, before applying any reading.
    """
    old = taylor(F,h)
    new = taylor(F,add(h,H))
    Hp = powers(H,len(old)-1)
    base = [mul(a,b) for a,b in zip(Hp,old)]
    change = add(new[0],scale(old[0],-1))
    lower = add(*(scale(mul(Hp[j],new[j]),(-1)**(j+1)) for j in range(1,l)))
    chosen = scale(base[l],(-1)**(l+1))
    tails = add(*(scale(base[q],1-sum((-1)**(j+1)*comb(q,j) for j in range(1,l)))
                  for q in range(l+1,len(base))))
    return change,lower,chosen,tails


def shifted_reading(moments, H, l, i):
    return sum((c*moments(i+j) for j,c in powers(H,l)[l].items()), Q(0))


def centered_moments(M, order):
    """Recurrence with t=Mz centered at 1, without the square root."""
    u = [Q(1)]
    for j in range(order):
        v = -(j*u[j-1] if j else Q(0))-(2*j+2)*u[j]
        u.append(v/(M+j+2))
    return u


def by_factorial(M, order):
    a = [Q(M**i,prod(range(M+2,M+i+2))) for i in range(order+1)]
    return [sum((-1)**(j-i)*comb(j,i)*a[i] for i in range(j+1))
            for j in range(order+1)]

