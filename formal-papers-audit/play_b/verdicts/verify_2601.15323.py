#!/usr/bin/env python3
"""Independent exact verifier for arXiv:2601.15323 directly from Spec Sheet definitions (zero floats)."""

from fractions import Fraction


# ---------------------------------------------------------------------------
# Exact bivariate polynomial arithmetic truncated at total degree <= max_deg
# ---------------------------------------------------------------------------

def poly_add(p, q):
    res = dict(p)
    for k, v in q.items():
        nv = res.get(k, Fraction(0, 1)) + v
        if nv != 0:
            res[k] = nv
        elif k in res:
            del res[k]
    return res


def poly_sub(p, q):
    return poly_add(p, {k: -v for k, v in q.items()})


def poly_mul(p, q, max_deg):
    res = {}
    for (i1, j1), v1 in p.items():
        for (i2, j2), v2 in q.items():
            if i1 + j1 + i2 + j2 <= max_deg:
                key = (i1 + i2, j1 + j2)
                res[key] = res.get(key, Fraction(0, 1)) + v1 * v2
    return {k: v for k, v in res.items() if v != 0}


def mat2_mul(A, B, max_deg):
    return [
        [poly_add(poly_mul(A[0][0], B[0][0], max_deg), poly_mul(A[0][1], B[1][0], max_deg)),
         poly_add(poly_mul(A[0][0], B[0][1], max_deg), poly_mul(A[0][1], B[1][1], max_deg))],
        [poly_add(poly_mul(A[1][0], B[0][0], max_deg), poly_mul(A[1][1], B[1][0], max_deg)),
         poly_add(poly_mul(A[1][0], B[0][1], max_deg), poly_mul(A[1][1], B[1][1], max_deg))],
    ]


def mat2_vec(A, v, max_deg):
    return [
        poly_add(poly_mul(A[0][0], v[0], max_deg), poly_mul(A[0][1], v[1], max_deg)),
        poly_add(poly_mul(A[1][0], v[0], max_deg), poly_mul(A[1][1], v[1], max_deg)),
    ]


def mat2_inv_unit_const(A, max_deg):
    # Invert A = I - M where M has zero constant term, using Neumann series sum_{k=0}^max_deg M^k
    I = [[{(0, 0): Fraction(1, 1)}, {}], [{}, {(0, 0): Fraction(1, 1)}]]
    M = [
        [poly_sub(I[0][0], A[0][0]), poly_sub(I[0][1], A[0][1])],
        [poly_sub(I[1][0], A[1][0]), poly_sub(I[1][1], A[1][1])],
    ]
    assert (0, 0) not in M[0][0] and (0, 0) not in M[0][1]
    assert (0, 0) not in M[1][0] and (0, 0) not in M[1][1]
    inv = [[dict(I[0][0]), dict(I[0][1])], [dict(I[1][0]), dict(I[1][1])]]
    pow_M = [[dict(I[0][0]), dict(I[0][1])], [dict(I[1][0]), dict(I[1][1])]]
    for _ in range(1, max_deg + 1):
        pow_M = mat2_mul(pow_M, M, max_deg)
        for r in range(2):
            for c in range(2):
                inv[r][c] = poly_add(inv[r][c], pow_M[r][c])
    return inv


def verify_2d_symbolic_order_five():
    # F(u, v) = (u + 2*u*v, v + u^2), DF(u, v) = [[1 + 2v, 2u], [2u, 1]]
    max_deg = 6
    u = {(1, 0): Fraction(1, 1)}
    v = {(0, 1): Fraction(1, 1)}
    one = {(0, 0): Fraction(1, 1)}
    two = {(0, 0): Fraction(2, 1)}
    three = {(0, 0): Fraction(3, 1)}

    def eval_F(pt):
        pu, pv = pt
        return [
            poly_add(pu, poly_mul(two, poly_mul(pu, pv, max_deg), max_deg)),
            poly_add(pv, poly_mul(pu, pu, max_deg)),
        ]

    def eval_DF(pt):
        pu, pv = pt
        two_u = poly_mul(two, pu, max_deg)
        two_v = poly_mul(two, pv, max_deg)
        return [
            [poly_add(one, two_v), two_u],
            [two_u, dict(one)],
        ]

    x = [u, v]
    Fx = eval_F(x)
    dF0 = eval_DF(x)
    inv_dF0 = mat2_inv_unit_const(dF0, max_deg)
    step0 = mat2_vec(inv_dF0, Fx, max_deg)
    y = [poly_sub(x[0], step0[0]), poly_sub(x[1], step0[1])]

    dF1 = eval_DF(y)
    sum_dF = [[poly_add(dF0[r][c], dF1[r][c]) for c in range(2)] for r in range(2)]
    # Scale by 1/2 so constant part is I, then invert and divide by 2
    half = {(0, 0): Fraction(1, 2)}
    half_sum_dF = [[poly_mul(half, sum_dF[r][c], max_deg) for c in range(2)] for r in range(2)]
    inv_half_sum = mat2_inv_unit_const(half_sum_dF, max_deg)
    # z = x - 2 * (dF0 + dF1)^{-1} Fx = x - ( (dF0+dF1)/2 )^{-1} Fx
    step1 = mat2_vec(inv_half_sum, Fx, max_deg)
    z = [poly_sub(x[0], step1[0]), poly_sub(x[1], step1[1])]

    Fz = eval_F(z)
    # 3*dF1 - dF0 = 2*I + ... -> divide by 2, invert, multiply by 1/2
    combo = [
        [poly_sub(poly_mul(three, dF1[r][c], max_deg), dF0[r][c]) for c in range(2)]
        for r in range(2)
    ]
    half_combo = [[poly_mul(half, combo[r][c], max_deg) for c in range(2)] for r in range(2)]
    inv_half_combo = mat2_inv_unit_const(half_combo, max_deg)
    # x_next = z - (3*dF1 - dF0)^{-1} (dF0 + dF1) dF0^{-1} Fz
    #        = z - inv_half_combo * half_sum_dF * inv_dF0 * Fz
    rhs = mat2_vec(inv_dF0, Fz, max_deg)
    rhs = mat2_vec(half_sum_dF, rhs, max_deg)
    rhs = mat2_vec(inv_half_combo, rhs, max_deg)
    x_next = [poly_sub(z[0], rhs[0]), poly_sub(z[1], rhs[1])]

    # Verify degrees 0..4 vanish identically in both coordinates!
    for coord in range(2):
        for (i, j) in x_next[coord]:
            assert i + j >= 5, f"Unexpected term of degree {i+j} in coord {coord}"

    # Extract exact degree-5 homogeneous part and verify it matches (-2*u*v^2*(2v^2 - u^2), 2*u^2*v*(2v^2 - u^2))
    deg5_0 = {k: val for k, val in x_next[0].items() if k[0] + k[1] == 5}
    deg5_1 = {k: val for k, val in x_next[1].items() if k[0] + k[1] == 5}
    expected_0 = {(1, 4): Fraction(-4, 1), (3, 2): Fraction(2, 1)}
    expected_1 = {(2, 3): Fraction(4, 1), (4, 1): Fraction(-2, 1)}
    assert deg5_0 == expected_0, f"got {deg5_0}"
    assert deg5_1 == expected_1, f"got {deg5_1}"


# ---------------------------------------------------------------------------
# Exact Fraction point-iteration verification for 2D counterexample
# ---------------------------------------------------------------------------

def mat2_inv_exact(A):
    det = A[0][0] * A[1][1] - A[0][1] * A[1][0]
    assert det != 0
    return [
        [A[1][1] / det, -A[0][1] / det],
        [-A[1][0] / det, A[0][0] / det],
    ]


def mat2_vec_exact(A, v):
    return [A[0][0] * v[0] + A[0][1] * v[1], A[1][0] * v[0] + A[1][1] * v[1]]


def three_point_step_2d_exact(F_fn, dF_fn, x):
    Fx = F_fn(x)
    dF0 = dF_fn(x)
    inv0 = mat2_inv_exact(dF0)
    s0 = mat2_vec_exact(inv0, Fx)
    y = [x[0] - s0[0], x[1] - s0[1]]

    dF1 = dF_fn(y)
    sum_dF = [[dF0[r][c] + dF1[r][c] for c in range(2)] for r in range(2)]
    inv_sum = mat2_inv_exact(sum_dF)
    s1 = mat2_vec_exact(inv_sum, Fx)
    z = [x[0] - 2 * s1[0], x[1] - 2 * s1[1]]

    Fz = F_fn(z)
    combo = [[3 * dF1[r][c] - dF0[r][c] for c in range(2)] for r in range(2)]
    inv_combo = mat2_inv_exact(combo)
    rhs = mat2_vec_exact(inv_combo, mat2_vec_exact(sum_dF, mat2_vec_exact(inv0, Fz)))
    return [z[0] - rhs[0], z[1] - rhs[1]]


def verify_2d_point_iterations():
    def F(pt):
        u, v = pt
        return [u + 2 * u * v, v + u * u]

    def dF(pt):
        u, v = pt
        return [[1 + 2 * v, 2 * u], [2 * u, Fraction(1, 1)]]

    # At x = (d, d), ||x||^2 = 2 d^2, deg5 term is (-2 d^5, 2 d^5) so ||x_next||^2 ~ 8 d^10 = 1/4 ||x||^10
    # Wait: ||x||^10 = (2 d^2)^5 = 32 d^10, so ||x_next||^2 / ||x||^10 -> 8/32 = 1/4!
    # Therefore ||x_next||^2 / ||x||^12 -> (1/4) / (2 d^2) = 1 / (8 d^2) -> +infinity!
    for k in (8, 10, 12):
        d = Fraction(1, 2 ** k)
        x = [d, d]
        x1 = three_point_step_2d_exact(F, dF, x)
        norm2_x = x[0] ** 2 + x[1] ** 2
        norm2_x1 = x1[0] ** 2 + x1[1] ** 2
        ratio5_sq = norm2_x1 / (norm2_x ** 5)
        # Should be very close to 1/4
        assert Fraction(1, 5) < ratio5_sq < Fraction(1, 3)
        # Also verify actual iteration converges rapidly toward 0 while failing order 6
        ratio6_sq = norm2_x1 / (norm2_x ** 6)
        assert ratio6_sq > Fraction(2 ** (2 * k - 4), 1)


# ---------------------------------------------------------------------------
# Scalar 1D verification (univariate polynomial truncation + exact Fraction)
# ---------------------------------------------------------------------------

def paper_stated_coeff6(a2, a3, a4):
    # Exact formula from Theorem 1 (L169):
    # (9*A3*A2 + 4/3*A2^3 - 34/3*A2*A3 - 3/4*A2^3*A3 - 2/3*A4 - 6*A3) * (A3 + 3/4*A2^2*A3)
    left = (
        9 * a3 * a2
        + Fraction(4, 3) * (a2 ** 3)
        - Fraction(34, 3) * a2 * a3
        - Fraction(3, 4) * (a2 ** 3) * a3
        - Fraction(2, 3) * a4
        - 6 * a3
    )
    right = a3 + Fraction(3, 4) * (a2 ** 2) * a3
    return left * right


def scalar_parhi_gupta_step(f_fn, df_fn, x):
    d0 = df_fn(x)
    y = x - f_fn(x) / d0
    d1 = df_fn(y)
    z = x - 2 * f_fn(x) / (d0 + d1)
    return z - (f_fn(z) / d0) * ((d0 + d1) / (3 * d1 - d0))


def verify_1d_counterexamples():
    # 1. f1(x) = x + x^2: a2 = 1, a3 = 0, a4 = 0 -> paper predicts coeff 0 (order >= 7)
    assert paper_stated_coeff6(Fraction(1), Fraction(0), Fraction(0)) == 0
    f1 = lambda x: x + x * x
    df1 = lambda x: 1 + 2 * x

    # Exact closed form: x^6 / ((1 + 2x)(1 + 3x + 3x^2)(1 + x + x^2))
    for num in (1, 2, 3):
        x = Fraction(num, 16)
        step = scalar_parhi_gupta_step(f1, df1, x)
        closed = (x ** 6) / ((1 + 2 * x) * (1 + 3 * x + 3 * x * x) * (1 + x + x * x))
        assert step == closed
        assert step >= (x ** 6) / 4

    # Iterate f1 from x0 = 1/8
    x = Fraction(1, 8)
    for _ in range(2):
        x_next = scalar_parhi_gupta_step(f1, df1, x)
        # x_next / x^6 >= 1/4 on (0, 1/8] and approaches 1 as x -> 0+
        assert Fraction(1, 4) <= x_next / (x ** 6) < Fraction(1, 1)
        x = x_next

    # 2. f2(x) = x + x^3: a2 = 0, a3 = 1, a4 = 0 -> paper predicts coeff -6
    assert paper_stated_coeff6(Fraction(0), Fraction(1), Fraction(0)) == Fraction(-6, 1)
    f2 = lambda x: x + x ** 3
    df2 = lambda x: 1 + 3 * x * x

    # Verify |step(x)| <= 4 |x|^7 on (0, 1/4], contradicting e_{k+1} = -6 e_k^6 + O(e_k^7)
    x = Fraction(1, 8)
    for _ in range(2):
        x_next = scalar_parhi_gupta_step(f2, df2, x)
        assert abs(x_next) <= 4 * (abs(x) ** 7)
        # Gap from -6*x^6 is ~ 6*|x|^6, so |x_next - (-6 x^6)| / |x|^7 > 5 / |x|
        assert abs(x_next - (-6 * (x ** 6))) > 5 * (abs(x) ** 6)
        x = x_next


def main():
    verify_2d_symbolic_order_five()
    verify_2d_point_iterations()
    verify_1d_counterexamples()
    print("ALL_CHECKS_PASSED_2601_15323")


if __name__ == "__main__":
    main()
