"""Check overlap constants by exact odd-dimensional integration and numerics.

The two incomplete integrals and the high-dimensional comparisons below
are tests, not error bounds for quadrature. Requires mpmath 1.4.1.
"""
from math import comb
from fractions import Fraction as F
import mpmath as mp


def power_integral(q, p, a, b):
    return sum((-1)**i * comb(q, i) * (b**r - a**r) / r
               for i in range(q + 1) for r in [p + 2*i + 1])


def exact(q):
    n, h = 2*q + 1, F(1, 2)
    zero, one = F(0), F(1)
    den = power_integral(q, 0, zero, one)
    tail = power_integral(q, 0, h, one)
    near = (2**n) * power_integral(q, n, zero, h)
    if 2*near != tail:
        raise ArithmeticError("split integral")
    u = (near + tail) / den
    # The equivalent fixed-dimension sum in Dall and Christensen (2002).
    ref = F(3, 2) - sum(F(comb(2*i, i), 4**i) * F(3, 4)**(i+1)
                        for i in range(q+1))
    if u != ref or not 0 < u < 1:
        raise ArithmeticError("clustering coefficient")
    return u


def main():
    mp.mp.dps = 90
    a = [exact(q) for q in range(101)]
    if a[:3] != [F(3, 4), F(15, 32), F(159, 512)]:
        raise ArithmeticError("known values")
    print("odd dimensions 1..201, exact split and finite sum: OK")
    print("dimension  u  u/asymptotic  v/u")
    for d in [1, 2, 3, 4, 5, 10, 20, 50, 100, 201, 500, 1000, 10000, 100000]:
        b = mp.mpf(d + 1) / 2
        x = mp.mpf(3) / 4
        u = mp.mpf("1.5") * mp.betainc(b, mp.mpf("0.5"), 0, x, regularized=True)
        if d <= 201 and d % 2:
            f = a[(d - 1)//2]
            if abs(mp.mpf(f.numerator)/f.denominator/u - 1) > mp.mpf("1e-76"):
                raise ArithmeticError("exact vs beta")
        if d <= 100:
            split = mp.quad(lambda t: min(1, (2*t)**d)*(1-t*t)**(b-1),
                            [0, mp.mpf("0.5"), 1])
            norm = mp.beta(b, mp.mpf("0.5"))/2
            if abs(split/norm/u-1) > mp.mpf("1e-60"):
                raise ArithmeticError("numerical integral")
        scale = 3*mp.sqrt(3/(2*mp.pi*d)) * x**(b-mp.mpf("0.5"))
        v = (mp.mpf(16)/27)**(b-mp.mpf("0.5"))
        print(d, *(mp.nstr(t, 18) for t in (u, u/scale, v/u)))
    print("PASS")


if __name__ == "__main__":
    main()
