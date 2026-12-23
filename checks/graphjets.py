"""Exact finite checks for GJ4, GJ6 and the scale sampling identity."""
from math import comb
from sympy import symbols, diff, expand, Poly, Rational, I
x,u,z,t = symbols("x u z t")
checks = jets = 0
for n in (2,5,8):
    for g in (x, x*x, x+x**3, 2*x**2-x**3):
        # A representative with an arbitrary graph-kernel perturbation.
        D = 9
        h = z*g+(z*g)**3-(z*g)**5 + (u-(1+x)**n)*(u*z+x**2)+x**D*z**2
        v = (1+x)*(diff(g,x)*z*diff(h,z)-g*diff(h,x))-n*g*u*diff(h,u)
        assert Poly(expand(v.subs(u,(1+x)**n)),x).rem(Poly(x**D,x)).is_zero
        checks += 1
    for d in range(1,6):
        for j in range(d+1):
            # Clock jet after winding, exactly and by the binomial formula.
            assert expand((1+x)**(n*j)).coeff(x,d) == comb(n*j,d)
            jets += 1
print("GJ4 graph differential identities",checks,"and clock jet coefficients",jets)

# Compute the pure y projection in the t model through x=t-y and
# t**D=eps*y. The zero x coordinate of t**(k*D+c) is eps**k*y**(k+c).
def pure(poly,D,d,eps):
    a = Poly(poly,t)
    out = 0
    for (i,),value in a.terms():
        k,c = divmod(i,D)
        if k+c <= d:
            out += value*eps**k*x**(k+c)
    return expand(out)
pairs = 0
for d in range(2,6):
    D = d*d+d+1
    eps = Rational(1,7)
    for b in (1,t,t**d,1+t-t**d):
        for h in (t,t**2,t+t**d):
            for l in range(1,d+2):
                new = (b*h.subs(t,t**D/eps))**l
                old = Poly((b*h)**l,t).rem(Poly(t**(d+1),t)).as_expr()
                assert pure(new,D,d,eps) == old.subs(t,x)
                pairs += 1
assert pure(t**4,4,2,1) == x  # dropping the no-carry bound can change the answer
print("GJ6",pairs,"weighted comparisons and a deliberate carry")

# Fourier extraction over Gaussian rationals for a cubic parameter test.
p = (3+2*I)+(1-I)*z+5*z**2+I*z**3
for radius in (2,11,103):
    for k in range(4):
        a = sum(p.subs(z,radius*w)*w**((4-k)%4) for w in (1,I,-1,-I))/(4*radius**k)
        assert expand(a-p.coeff(z,k)) == 0
print("GJ8 12 exact scale coefficients")
print("No finite test verifies the analytic estimates or the completed algebra.")
