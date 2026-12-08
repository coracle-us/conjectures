#!/usr/bin/env python3
"""Independent exact verifier for arXiv:2604.13113 directly from Abdullah.tex (zero floats)."""

from fractions import Fraction


def fuzzy_stats(n, nu, mu):
    """Compute fuzzy degrees, ew, lambda, sigma*(Gamma) directly from Abdullah.tex L154-166."""
    # Check fuzzy graph validity: mu(u,v) = mu(v,u) <= min(nu(u), nu(v))
    for u in range(n):
        assert Fraction(0) <= nu[u] <= Fraction(1)
        assert mu[u][u] == 0
        for v in range(n):
            assert mu[u][v] == mu[v][u]
            assert Fraction(0) <= mu[u][v] <= min(nu[u], nu[v])

    deg = [sum(mu[v][u] for u in range(n) if u != v) for v in range(n)]
    ew = sum(mu[u][v] for u in range(n) for v in range(u + 1, n))
    assert ew == Fraction(1, 2) * sum(deg)
    lam = 2 * ew / n
    sigma_star = sum((d - lam) ** 2 for d in deg) / n
    return deg, ew, lam, sigma_star


def fuzzy_complement(n, nu, mu):
    """Abdullah.tex L492: overline{mu}(u,v) = min(nu(u), nu(v)) - mu(u,v) for u != v."""
    comp_mu = [[Fraction(0)] * n for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if u != v:
                comp_mu[u][v] = min(nu[u], nu[v]) - mu[u][v]
    return comp_mu


def is_connected(n, mu):
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v in range(n):
            if mu[u][v] > 0 and v not in seen:
                seen.add(v)
                stack.append(v)
    return len(seen) == n


def main():
    # 1. Theorem 2.3 (\label{theoremfuzzzy001}, Abdullah.tex L434-439): k5PendantFuzzy
    # K_5 on {0..4} plus pendant 5 attached to 0.
    n = 6
    nu = [Fraction(1)] * n
    mu = [[Fraction(0)] * n for _ in range(n)]
    for u in range(5):
        for v in range(5):
            if u != v:
                mu[u][v] = Fraction(1)
    mu[0][5] = mu[5][0] = Fraction(1)
    assert is_connected(n, mu)
    deg, ew, lam, sigma_star = fuzzy_stats(n, nu, mu)
    assert sorted(deg, reverse=True) == [5, 4, 4, 4, 4, 1]
    assert lam == Fraction(11, 3)
    assert sigma_star == Fraction(14, 9)
    rhs_thm23 = Fraction(n - 1, n) * (max(deg) - lam)
    assert rhs_thm23 == Fraction(10, 9)
    assert sigma_star > rhs_thm23  # REFUTES Theorem 2.3!

    # 2. Eq (eqq2theoremfuzzzy001) in Theorem 2.3 proof (L443): star4Fuzzy
    n2 = 4
    nu2 = [Fraction(1)] * n2
    mu2 = [[Fraction(0)] * n2 for _ in range(n2)]
    weights = [Fraction(0), Fraction(1), Fraction(1, 20), Fraction(1, 20)]
    for v in range(1, 4):
        mu2[0][v] = mu2[v][0] = weights[v]
    assert is_connected(n2, mu2)
    deg2, ew2, lam2, sigma2 = fuzzy_stats(n2, nu2, mu2)
    assert sorted(deg2, reverse=True) == [Fraction(11, 10), Fraction(1), Fraction(1, 20), Fraction(1, 20)]
    assert lam2 == Fraction(11, 20)
    assert sigma2 == Fraction(201, 800)
    rhs_eq2 = (lam2 ** 2) * (1 - Fraction(1, n2))
    assert rhs_eq2 == Fraction(363, 1600)
    assert sigma2 > rhs_eq2  # REFUTES proof step L443!

    # 3. Theorem 2.2 (\label{conjecturefuzzy}, L374, L376-393) equality claim for fuzzy stars:
    for n3 in [3, 4, 5]:
        for alpha in [Fraction(1, 2), Fraction(1)]:
            nu3 = [Fraction(1)] * n3
            mu3 = [[Fraction(0)] * n3 for _ in range(n3)]
            for v in range(1, n3):
                mu3[0][v] = mu3[v][0] = alpha
            _, ew3, _, sigma3 = fuzzy_stats(n3, nu3, mu3)
            rhs_conj = Fraction((n3 - 1) ** 2 * (2 * ew3) ** 2, n3 ** 3)
            assert sigma3 < rhs_conj  # Strict inequality for all n >= 3!

    # 4. Corollary 2.1 (\label{fuzzycorollary01}, L514-520):
    # (a) With nu = 1: fuzzyStar 2 0 (1/2) is self-complementary (Gamma = overline{Gamma} = S_2)
    nu4 = [Fraction(1), Fraction(1)]
    mu4 = [[Fraction(0), Fraction(1, 2)], [Fraction(1, 2), Fraction(0)]]
    comp_mu4 = fuzzy_complement(2, nu4, mu4)
    assert comp_mu4 == mu4
    assert is_connected(2, mu4) and is_connected(2, comp_mu4)
    _, ew4, _, sig4 = fuzzy_stats(2, nu4, mu4)
    _, _, _, comp_sig4 = fuzzy_stats(2, nu4, comp_mu4)
    rhs_cor21 = Fraction(8) * (ew4 ** 2) * (2 - 1) / (2 ** 2)
    assert sig4 + comp_sig4 == 0 != rhs_cor21  # REFUTES iff equality!

    # (b) Without nu = 1: nonUnitFuzzy violates the inequality itself!
    nu5 = [Fraction(1), Fraction(1), Fraction(1, 10)]
    mu5 = [
        [Fraction(0), Fraction(0), Fraction(1, 10)],
        [Fraction(0), Fraction(0), Fraction(1, 10)],
        [Fraction(1, 10), Fraction(1, 10), Fraction(0)],
    ]
    assert is_connected(3, mu5)
    comp_mu5 = fuzzy_complement(3, nu5, mu5)
    _, ew5, _, sig5 = fuzzy_stats(3, nu5, mu5)
    _, _, _, comp_sig5 = fuzzy_stats(3, nu5, comp_mu5)
    rhs_cor21_5 = Fraction(8) * (ew5 ** 2) * (3 - 1) / (3 ** 2)
    assert comp_sig5 == Fraction(2, 9)
    assert sig5 + comp_sig5 > rhs_cor21_5  # 2/9 + 1/450 = 101/450 > 16/225

    # 5. Proposition 2.1 union remark (L219): regular + regular does not imply sigma*(G1 U G2) = 0
    # G1 = K_2(1/2), G2 = K_2(1)
    _, _, lam_a, sig_a = fuzzy_stats(2, [Fraction(1), Fraction(1)], [[Fraction(0), Fraction(1, 2)], [Fraction(1, 2), Fraction(0)]])
    _, _, lam_b, sig_b = fuzzy_stats(2, [Fraction(1), Fraction(1)], [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]])
    assert sig_a == 0 and sig_b == 0
    sig_union = (2 * sig_a + 2 * sig_b) / 4 + Fraction(4, 16) * (lam_a - lam_b) ** 2
    assert sig_union == Fraction(1, 16) > 0

    print("ALL_CHECKS_PASSED_2604_13113")


if __name__ == "__main__":
    main()
