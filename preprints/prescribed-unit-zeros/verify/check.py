"""Standalone rational checks for the integrated prescription proof. Python 3, no inputs."""
from fractions import Fraction as Q
from math import comb, factorial


def check(name, value, bound, *, strict=False):
    op = '<' if strict else '<='
    assert (value < bound if strict else value <= bound), (name, value, bound)
    print(f'{name}: {value} {op} {bound}')


# Elementary enclosures 2 < e < 3 by comparing the factorial tail to a
# geometric series.  Prove pi < 22/7 via the positive integral on (0,1)
# of x^4(1-x)^4/(1+x^2) by verifying its polynomial quotient and remainder.
pi_upper = Q(22, 7)
poly = [0] * 4 + [1, -4, 6, -4, 1]
quot = [0] * 7
for i in range(6, -1, -1):
    quot[i] = poly[i + 2]
    poly[i + 2] -= quot[i]
    poly[i] -= quot[i]
assert poly == [-4] + [0] * 8
assert sum(Q(c, i + 1) for i, c in enumerate(quot)) == pi_upper

# Phase contraction and its exact moment estimates.
delta = Q(1, 10)
q = delta + 4 * delta
lip = (1 + 2 * delta) / (1 - q)
assert q == Q(1, 2) and lip == Q(12, 5) and lip / delta == 24
assert Q(1, 16) * (1 - q - Q(4, 16)) == Q(1, 64)
mom = {1: 1}
for k in range(2, 6):
    mom[k] = k**2 * mom[k-1] + (0 if k % 2 else mom[k // 2]**2)
assert tuple(mom.values()) == (1, 5, 45, 745, 18625)


def correction(k):
    return Q(4**k, comb(2*k, k)) * mom[k] * (lip / delta)**(2*k)


fourth = 2 / delta**4
assert fourth == 20000
check('cubic failure coefficient', fourth + correction(3), 2**37, strict=True)
assert correction(5) == Q(256, 63) * 18625 * 24**10

# Operator and scalar tail constants. The exponent r^(1-7) is at most
# one for r >= 1. Use e < 3 both for rounding log and for e^(-1) > 1/3.
assert 8 * 3 < 25
check('operator Markov base', 100 * pi_upper / 2**19, Q(1, 3), strict=True)
check('Gaussian mgf coefficient', pi_upper**3 / 4, 8, strict=True)
den = 32 * lip**2 / (delta**2 / 2)
assert den == 36864 and den * 2 == 73728
check('half exponent ratio', 7, 2**19 / (2 * den), strict=True)
check('scalar union bound', 4 * (2 * den) / 25**7, Q(1, 4), strict=True)

# Row constants. Here 7/10 < 1/sqrt(2), sqrt(28) < 53/10 and
# exp(7/5) > 4 via positive Taylor terms, hence 20*log(4) < 28.
assert Q(7, 10)**2 < Q(1, 2) and Q(53, 10)**2 > 28
check('endpoint modulus', Q(1, 2), Q(7, 10) - Q(3, 16), strict=True)
assert Q(1, 16) / (1 + Q(1, 2)**2) == Q(1, 20)
check('exp(7/5) Taylor lower bound', 4,
      sum(Q(7, 5)**d / factorial(d) for d in range(6)), strict=True)
check('D(0) coefficient', 4 + 28 * (4 * pi_upper)**2, 5000, strict=True)
check('D(rho) coefficient', 6 + 8 * pi_upper * Q(53, 10), 140, strict=True)
check('boundary denominator loss', 140 / (1 - Q(1, 4)), 192, strict=True)

# Monotone integration of the two envelopes at the claimed length.
A = Q(10000, 2**30)
B2 = Q(2 * 192**2, 2**30)


def tau(k):
    return 2 * A**(k-2) * B2 * (1 + Q(2, k-2))


print('tau_3 cap:', tau(3))
print('tau_5 cap:', tau(5))
failure = fourth * tau(3) + correction(5) * tau(5)
assert failure == Q(447543437424609375, 504403158265495552)
check('combined failure at 2^30', failure, 1, strict=True)
print('remaining margin:', 1 - failure)
# (4m+3)(m+1) <= 14 m^2: the difference factors as (m-1)(10m+3).
assert (10, 3-10, -3) == (14-4, -(4+3), -3) and 2**30 > 14
print('PASS')
