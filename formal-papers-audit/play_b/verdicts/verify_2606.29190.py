#!/usr/bin/env python3
"""Independent zero-float exact verifier for arXiv:2606.29190 (v3 & v1).

Derived directly from the .tex Spec Sheet (main.tex) using exact int / Fraction /
formal quantum-torus series and algebraic Q(i, sqrt(2)) arithmetic (zero floats).
"""

from fractions import Fraction


def comb(n, k):
    if k < 0 or k > n:
        return 0
    k = min(k, n - k)
    num, den = 1, 1
    for i in range(k):
        num *= n - i
        den *= i + 1
    return num // den


# ---------------------------------------------------------------------------
# 1. Exact Positive-Cone Quantum Torus Algebra & Quantum Dilogarithm
# ---------------------------------------------------------------------------

def qt_mul(a, b, m, q_half, max_deg):
    """Multiply two truncated series in N x N with U_g1 * U_g2 = q_half^<g1,g2> U_{g1+g2}."""
    q = q_half * q_half
    res = {}
    for (x1, y1), c1 in a.items():
        if c1 == 0 or x1 + y1 > max_deg:
            continue
        for (x2, y2), c2 in b.items():
            if c2 == 0 or x1 + x2 + y1 + y2 > max_deg:
                continue
            pairing = m * (x1 * y2 - y1 * x2)
            # q^{pairing / 2} = q_half ^ pairing
            twist = q_half ** pairing if pairing >= 0 else (Fraction(1) / q_half) ** (-pairing)
            key = (x1 + x2, y1 + y2)
            res[key] = res.get(key, Fraction(0)) + c1 * c2 * twist
    return {k: v for k, v in res.items() if v != 0}


def qt_dilog(gamma, sign, m, q_half, max_deg):
    """E(sign * U_gamma) = prod_{n>=0} (1 - q^{n+1/2} * sign * U_gamma)^{-1}
    = sum_{k>=0} (sign^k * q^{k/2} / prod_{j=1}^k (1 - q^j)) * U_{k * gamma},
    since U_gamma * U_gamma = U_{2*gamma} (self-pairing is 0).
    """
    gx, gy = gamma
    assert gx >= 0 and gy >= 0 and (gx > 0 or gy > 0)
    q = q_half * q_half
    res = {(0, 0): Fraction(1)}
    denom = Fraction(1)
    num = Fraction(1)
    k = 1
    while k * (gx + gy) <= max_deg:
        num *= sign * q_half
        denom *= Fraction(1) - q ** k
        res[(k * gx, k * gy)] = num / denom
        k += 1
    return res


def verify_lemma_6_2_and_6_3():
    """Verify refutations of Lemma 6.2 (|m|=1 and m=2>1) and Lemma 6.3 (depth 1)."""
    q_half = Fraction(1, 2)  # q = 1/4

    # --- Part A: |m| = 1 sign-free pentagon fails; quadratic-refinement sign repairs ---
    e1 = (1, 0)
    e2 = (0, 1)
    e12 = (1, 1)
    E1 = qt_dilog(e1, 1, 1, q_half, 6)
    E2 = qt_dilog(e2, 1, 1, q_half, 6)
    E12_pos = qt_dilog(e12, 1, 1, q_half, 6)
    E12_neg = qt_dilog(e12, -1, 1, q_half, 6)

    lhs = qt_mul(E1, E2, 1, q_half, 6)
    rhs_sign_free = qt_mul(qt_mul(E2, E12_pos, 1, q_half, 6), E1, 1, q_half, 6)
    assert lhs[(1, 1)] == Fraction(2, 9)
    assert rhs_sign_free[(1, 1)] == Fraction(14, 9)
    assert lhs[(1, 1)] != rhs_sign_free[(1, 1)]

    # Swapped outer factors also fail at bidegree (2, 1):
    lhs_swap = qt_mul(E2, E1, 1, q_half, 6)
    rhs_swap = qt_mul(qt_mul(E1, E12_pos, 1, q_half, 6), E2, 1, q_half, 6)
    assert lhs_swap[(1, 1)] == rhs_swap[(1, 1)] == Fraction(8, 9)
    assert lhs_swap[(2, 1)] == Fraction(128, 135)
    assert rhs_swap[(2, 1)] == Fraction(38, 135)
    assert lhs_swap[(2, 1)] != rhs_swap[(2, 1)]

    # Repaired all-orders |m|=1 pentagon with quadratic-refinement sign (-U_{12}):
    rhs_repaired = qt_mul(qt_mul(E2, E12_neg, 1, q_half, 6), E1, 1, q_half, 6)
    assert lhs == rhs_repaired

    # --- Part B: m = 2 > 1 finite mutation sequence & 3-factor refutation ---
    E1_m2 = qt_dilog(e1, 1, 2, q_half, 4)
    E2_m2 = qt_dilog(e2, 1, 2, q_half, 4)
    E12_m2 = qt_dilog(e12, 1, 2, q_half, 4)

    lhs_m2 = qt_mul(E1_m2, E2_m2, 2, q_half, 4)
    rhs_m2_no_mid = qt_mul(E2_m2, E1_m2, 2, q_half, 4)
    assert lhs_m2[(1, 1)] == Fraction(1, 9)
    assert rhs_m2_no_mid[(1, 1)] == Fraction(16, 9)

    # Any finite product of E(sigma_i U_{gamma_i})^{e_i} with gamma_i in N^2 \ {(0,0),(1,0),(0,1)}
    # has (0,0) coeff = 1, (1,0) coeff = 0, (0,1) coeff = 0, and (1,1) coeff = K * (2/3) for K in Z.
    # Thus at bidegree (1,1): 1/9 = 16/9 + K*(2/3) => 1 = 16 + 6*K => 6*K = -15, impossible in Z!
    diff_num = (lhs_m2[(1, 1)] - rhs_m2_no_mid[(1, 1)]) * Fraction(9)
    assert diff_num == Fraction(-15)
    assert int(diff_num) % 6 != 0

    # Swapped order at m = 2: 16/9 = 1/9 + K*(2/3) => 16 = 1 + 6*K => 6*K = 15, impossible in Z!
    assert (int((rhs_m2_no_mid[(1, 1)] - lhs_m2[(1, 1)]) * Fraction(9))) % 6 != 0

    # 3-factor E(U_1)*E(U_2) vs E(U_2)*E(U_{12})^2*E(U_1) and swapped order:
    E12_sq = qt_mul(E12_m2, E12_m2, 2, q_half, 4)
    rhs_3f = qt_mul(qt_mul(E2_m2, E12_sq, 2, q_half, 4), E1_m2, 2, q_half, 4)
    assert rhs_3f[(1, 1)] == Fraction(28, 9)
    assert lhs_m2[(1, 1)] != rhs_3f[(1, 1)]

    rhs_3f_swap = qt_mul(qt_mul(E1_m2, E12_sq, 2, q_half, 4), E2_m2, 2, q_half, 4)
    assert rhs_3f_swap[(1, 1)] == Fraction(13, 9)
    assert rhs_m2_no_mid[(1, 1)] != rhs_3f_swap[(1, 1)]


# ---------------------------------------------------------------------------
# 2. Exact Q(i, sqrt(2)) Arithmetic for Theorem 1.2 (Spectral Network)
# ---------------------------------------------------------------------------

class QISqrt2:
    """Exact element a + b*sqrt(2) + (c + d*sqrt(2))*i with a,b,c,d in Fraction."""
    def __init__(self, a=0, b=0, c=0, d=0):
        self.a = Fraction(a)
        self.b = Fraction(b)
        self.c = Fraction(c)
        self.d = Fraction(d)

    def __add__(self, other):
        return QISqrt2(self.a + other.a, self.b + other.b, self.c + other.c, self.d + other.d)

    def __sub__(self, other):
        return QISqrt2(self.a - other.a, self.b - other.b, self.c - other.c, self.d - other.d)

    def __mul__(self, other):
        # (x_r + x_i * i) * (y_r + y_i * i), where each is u + v*sqrt(2)
        def mul_r(u1, v1, u2, v2):
            return u1 * u2 + 2 * v1 * v2, u1 * v2 + u2 * v1

        rr_a, rr_b = mul_r(self.a, self.b, other.a, other.b)
        ii_a, ii_b = mul_r(self.c, self.d, other.c, other.d)
        ri_a, ri_b = mul_r(self.a, self.b, other.c, other.d)
        ir_a, ir_b = mul_r(self.c, self.d, other.a, other.b)
        return QISqrt2(rr_a - ii_a, rr_b - ii_b, ri_a + ir_a, ri_b + ir_b)

    def __eq__(self, other):
        return (self.a, self.b, self.c, self.d) == (other.a, other.b, other.c, other.d)


def verify_theorem_1_2_lift_projection():
    """Verify refutations of Theorem 1.2 (wall avoidance & Airy lift-projection & lift non-uniqueness)."""
    # Part A: Airy branch-anchored S-wall projection vs marginal stability walls
    # Take s = 1 + i*sqrt(2) in Q(i, sqrt(2)).
    # For u0 = 1, z(t) = 1 + s^2 * t^2, y(t) = s * t satisfies y(t)^2 = z(t) - u0, z(0) = u0,
    # and 2 * y(t) * z'(t) = 4 * t^2 * s^3.
    s = QISqrt2(1, 0, 0, 1)
    s2 = s * s
    s3 = s2 * s
    assert s3 == QISqrt2(-5, 0, 0, 1)  # -5 + i*sqrt(2)
    assert s2 != QISqrt2(0, 0, 0, 0)

    # Set ray direction w = -5 + i*sqrt(2) (so e^{i*theta_0} = w / |w|).
    # For ANY charge gamma = (p, q) in Z^2 \ {(0,0)} with Z_gamma(1) = p + q*i (or a(1)=i, aD(1)=1),
    # alignment e^{-i*theta_0} * Z_gamma(1) in R_{>0} requires Im(conj(w) * (p + q*i)) = 0,
    # i.e. (-5)*q - p*sqrt(2) = 0 => 25*q^2 = 2*p^2.
    # For any (p, q) != (0, 0), v_2(25*q^2) is even while v_2(2*p^2) is odd, so 25*q^2 != 2*p^2!
    for p in range(-25, 26):
        for q in range(-25, 26):
            if p != 0 or q != 0:
                assert 25 * q * q != 2 * p * p

    # Part B: Coupled SU(2) Stokes-wall lift non-uniqueness along c(t) = 2 - t on (-1, 1), theta = 0
    # Characteristic HF along Z_{(1,0)}(u) = u at theta = 0: f = Im(u), grad f = i, -J grad f = -1 = c'(t).
    # Two distinct lifts p_m(t) = i * (3 - m*t) for m = 1 and m = 1/2:
    # p_m(t)^2 - c(t) = -(3 - m*t)^2 - (2 - t) = -R_m(t) < 0 on t in (-1, 1).
    # Choosing y_m(t) = i * sqrt(R_m(t)), we have p_m'(t) = -i*m, so
    # 2 * y_m(t) * p_m'(t) = 2 * i * sqrt(R_m(t)) * (-i*m) = 2 * m * sqrt(R_m(t)) > 0 (real positive)!
    for t_num in range(-3, 4):
        t = Fraction(t_num, 4)  # in (-1, 1)
        c_t = Fraction(2) - t
        for m in [Fraction(1), Fraction(1, 2)]:
            alpha = Fraction(3) - m * t
            assert alpha > 0
            p_sq_minus_c = -(alpha * alpha) - c_t
            assert p_sq_minus_c < 0  # R_m(t) = -p_sq_minus_c > 0
            # Check (2*y*p')^2 = 4 * m^2 * R_m(t) > 0:
            stokes_sq = 4 * m * m * (-p_sq_minus_c)
            assert stokes_sq > 0
    # Shared initial point at t = 0, distinct at t = 1/2:
    p1_0 = Fraction(3) - Fraction(1) * Fraction(0)
    p2_0 = Fraction(3) - Fraction(1, 2) * Fraction(0)
    assert p1_0 == p2_0 == Fraction(3)
    p1_half = Fraction(3) - Fraction(1) * Fraction(1, 2)
    p2_half = Fraction(3) - Fraction(1, 2) * Fraction(1, 2)
    assert p1_half == Fraction(5, 2) and p2_half == Fraction(11, 4) and p1_half != p2_half


# ---------------------------------------------------------------------------
# 3. Exact Corollary 8.1 (Tropical Non-Commutativity) & Section 7.6 (Narayana)
# ---------------------------------------------------------------------------

def euler_pairing(a, b):
    return a[0] * b[1] - a[1] * b[0]


def tropical_automorphism(alpha, x):
    """theta_alpha(x1, x2) = (x1 * (1 - x^alpha)^{-<alpha, e1>}, x2 * (1 - x^alpha)^{-<alpha, e2>})."""
    x1, x2 = x
    mon = (x1 ** alpha[0]) * (x2 ** alpha[1])
    one_minus = Fraction(1) - mon
    e1_exp = -euler_pairing(alpha, (1, 0))
    e2_exp = -euler_pairing(alpha, (0, 1))

    def pow_int(val, exp):
        if exp >= 0:
            return val ** exp
        return (Fraction(1) / val) ** (-exp)

    return (x1 * pow_int(one_minus, e1_exp), x2 * pow_int(one_minus, e2_exp))


def verify_corollary_8_1_and_section_7_6():
    # Classical Poisson derivations D_alpha(x^beta) = <alpha, beta> x^{alpha+beta}:
    # D_{(1,0)}(D_{(0,1)}(x^{(1,0)})) vs D_{(0,1)}(D_{(1,0)}(x^{(1,0)}))
    # < (0,1), (1,0) > = -1, < (1,0), (1,1) > = 1 => coeff -1 at (2, 1)
    # < (1,0), (1,0) > = 0 => 0
    lhs_deriv = euler_pairing((0, 1), (1, 0)) * euler_pairing((1, 0), (1, 1))
    rhs_deriv = euler_pairing((1, 0), (1, 0))
    assert lhs_deriv == -1 and rhs_deriv == 0 and lhs_deriv != rhs_deriv

    # Birational cluster automorphisms at (1/3, 1/3):
    pt = (Fraction(1, 3), Fraction(1, 3))
    comp_12 = tropical_automorphism((1, 0), tropical_automorphism((0, 1), pt))
    comp_21 = tropical_automorphism((0, 1), tropical_automorphism((1, 0), pt))
    assert comp_12 == (Fraction(2, 9), Fraction(3, 7))
    assert comp_21 == (Fraction(1, 6), Fraction(1, 2))
    assert comp_12 != comp_21

    # Section 7.6 Narayana formula: Omega(n, m) = C(n+m, n) * C(n+m, n+1) / (n + m)
    def narayana(n, m):
        return Fraction(comb(n + m, n) * comb(n + m, n + 1), n + m)

    assert narayana(0, 1) == Fraction(1)
    assert narayana(1, 1) == Fraction(1)
    assert narayana(1, 0) == Fraction(0) and narayana(1, 0) != Fraction(1)
    assert narayana(2, 1) == Fraction(1) and narayana(2, 1) != Fraction(3)


def main():
    verify_lemma_6_2_and_6_3()
    verify_theorem_1_2_lift_projection()
    verify_corollary_8_1_and_section_7_6()
    print("ALL_CHECKS_PASSED_2606_29190")


if __name__ == "__main__":
    main()
