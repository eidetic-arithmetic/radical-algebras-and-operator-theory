"""Inspect all surviving products and independently optimize the carry price."""
from fractions import Fraction


def price(d):
    m = d + 1
    # Powers 1,...,m²-1, indexed by their actual exponent.
    digit = [(q % m, q // m) for q in range(m*m)]
    extra = [i+j-1 if i*j else 0 for i, j in digit]
    # Recover the mixed lower bounds from the directed chain of products
    # by one generator. Do not use the formula on those places.
    floor = [0] * (m*m)
    for k, (i, j) in enumerate(digit):
        if i and j:
            floor[k] = 1 + max(floor[k-1], floor[k-m])
    assert floor == extra
    # The cost is affine in H. Check all triples by actual multiplication
    # in the truncated power basis, including carry to a pure high output.
    opt = Fraction(0)
    count = forced = 0
    worst = None
    for a in range(1, m*m):
        i, j = digit[a]
        for b in range(1, m*m-a):
            u, v = digit[b]
            k, l = digit[a+b]
            slope = l-j-v
            intercept = floor[a+b]-floor[a]-floor[b]
            same = (i == u == 0) or (j == v == 0 and i+u <= d)
            count += 1
            if same:
                assert (slope, intercept) == (0, 0)
            elif slope:
                assert slope == 1
                forced += 1
                value = Fraction(1-intercept, slope)
                if value > opt:
                    opt, worst = value, (a, b)
            else:
                assert intercept >= 1
            assert intercept+(2*d-1)*slope >= int(not same)
    a = 1
    b = d + m * (d-1)
    assert digit[a+b] == (0, d)
    assert floor[a+b]-floor[a]-floor[b] + (2*d-2) == 0
    assert opt == 2*d-1
    print(f"d={d:2d}  products={count:8d}  carries={forced:8d}  H={opt}  first tight pair={worst}")


if __name__ == "__main__":
    for d in [1, 2, 3, 4, 5, 8, 12, 15, 20, 31, 48]:
        price(d)

