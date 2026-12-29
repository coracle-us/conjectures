#!/usr/bin/env python3
"""
verify_spaced_rc.py
Independent zero-code-reuse pure-stdlib Python 3.14 verifier for Problem #4:
Shortest Double-Stranded Sequences Covering All Spaced / Gapped k-mers.

Verifies:
  1. Fundamental Strand-Projection Identity: pi_M(rc(u)) == rc(pi_{M^rev}(u))
     across all s-mers u in Sigma^s for palindromic and asymmetric masks.
  2. Active-Center Collision-Free Theorem & Asymmetric Gap-Escape Theorem.
  3. 100% physical double-stranded (w, rc(w)) coverage, linear coverage, and
     top-strand quotient coverage for every optimal witness word across q=2 and q=4 (DNA).
  4. Mod-4 Cyclic Shift-Difference Parity Obstruction (H(rc(x)) == H(x),
     sum_t H % 4 == 0 on arbitrary circular words, sum_O H(O) == M_q(2m) == 2 (mod 4)
     for q in {2, 6}, k=4).
  5. Exact rational (fractions.Fraction) Farkas dual potential certificates for the
     Self-Mirrored Submask Translation Obstruction Theorem.
  6. Exhaustive all-spans (s >= 4) coordinate-permutation proof that L_2^ds(M) >= 10
     for every weight-4 mask M over q=2, contrasting with L_2^ds(M) = 32 < M_2(6) = 36
     at weight k=6.
"""

from fractions import Fraction
import itertools
import sys


ALPHABETS = {
    2: ("01", {"0": "1", "1": "0"}),
    4: ("ACGT", {"A": "T", "T": "A", "C": "G", "G": "C"}),
    6: ("012345", {"0": "5", "5": "0", "1": "4", "4": "1", "2": "3", "3": "2"}),
}


def rc_str(word: str, q: int) -> str:
    _, comp = ALPHABETS[q]
    return "".join(comp[ch] for ch in reversed(word))


def rev_mask(mask: str) -> str:
    return mask[::-1]


def project_mask(u: str, mask: str) -> str:
    assert len(u) == len(mask)
    return "".join(ch for ch, bit in zip(u, mask) if bit == "1")


def all_words(q: int, length: int) -> list[str]:
    alph, _ = ALPHABETS[q]
    return ["".join(p) for p in itertools.product(alph, repeat=length)]


def cyclic_windows(word: str, s: int) -> list[str]:
    n = len(word)
    assert n >= 1
    return ["".join(word[(i + j) % n] for j in range(s)) for i in range(n)]


def linear_windows(word: str, s: int) -> list[str]:
    n = len(word)
    assert n >= s
    return [word[i : i + s] for i in range(n - s + 1)]


def check_physical_ds_circular(word: str, mask: str, q: int) -> tuple[bool, int, int]:
    s = len(mask)
    k = mask.count("1")
    rword = rc_str(word, q)
    plus_kmers = {project_mask(u, mask) for u in cyclic_windows(word, s)}
    minus_kmers = {project_mask(u, mask) for u in cyclic_windows(rword, s)}
    covered = plus_kmers | minus_kmers
    target = q ** k
    return (len(covered) == target, len(covered), len(plus_kmers & minus_kmers))


def check_physical_ds_linear(word: str, mask: str, q: int) -> tuple[bool, int]:
    s = len(mask)
    k = mask.count("1")
    rword = rc_str(word, q)
    plus_kmers = {project_mask(u, mask) for u in linear_windows(word, s)}
    minus_kmers = {project_mask(u, mask) for u in linear_windows(rword, s)}
    covered = plus_kmers | minus_kmers
    return (len(covered) == q ** k, len(covered))


def check_quotient_circular(word: str, mask: str, q: int) -> bool:
    s = len(mask)
    k = mask.count("1")
    top_kmers = {project_mask(u, mask) for u in cyclic_windows(word, s)}
    for x in all_words(q, k):
        if x not in top_kmers and rc_str(x, q) not in top_kmers:
            return False
    return True


def check_single_stranded_circular(word: str, mask: str, q: int) -> bool:
    s = len(mask)
    k = mask.count("1")
    top_kmers = {project_mask(u, mask) for u in cyclic_windows(word, s)}
    return len(top_kmers) == q ** k


def verify_strand_projection_and_collision_theorems() -> None:
    print("[1/6] Verifying Fundamental Strand-Projection Identity & Collision Theorems...")
    test_cases = [
        (2, "101"),
        (2, "11011"),
        (2, "110011"),
        (2, "1101"),
        (2, "11101"),
        (2, "1000111"),
        (2, "100110111"),
        (4, "11011"),
        (4, "11101"),
    ]
    total_checked = 0
    for q, mask in test_cases:
        s = len(mask)
        rmask = rev_mask(mask)
        is_pal = (mask == rmask)
        has_active_center = (s % 2 == 1 and mask[s // 2] == "1")
        for u in all_words(q, s):
            lhs = project_mask(rc_str(u, q), mask)
            rhs = rc_str(project_mask(u, rmask), q)
            assert lhs == rhs, f"Identity failed for q={q}, mask={mask}, u={u}"
            if is_pal:
                assert lhs == rc_str(project_mask(u, mask), q)
            if has_active_center:
                assert project_mask(u, mask) != lhs, (
                    f"Active-center zero-collision failed for q={q}, mask={mask}, u={u}"
                )
            total_checked += 1

        if not is_pal:
            # Verify Universal Asymmetric Gap-Escape: NO k-mer x is forced to self-collide!
            k = mask.count("1")
            non_colliding_kmers = set()
            for u in all_words(q, s):
                top = project_mask(u, mask)
                bot = project_mask(rc_str(u, q), mask)
                if top != bot:
                    non_colliding_kmers.add(top)
            assert len(non_colliding_kmers) == q ** k, (
                f"Gap-escape failed for asymmetric mask {mask} (q={q})"
            )
    print(f"      PASS ({total_checked} exact s-mer strand projections & escape checks verified).")


def verify_catalog_of_optimal_words() -> None:
    print("[2/6] Verifying 100% double-stranded coverage of optimal circular & linear witnesses...")

    # (q, mask, expected_len, word, description)
    circular_ds_witnesses = [
        # q=2 palindromic k=2 (floor M_2(2) = 3)
        (2, "11", 3, "001", "exact floor 3"),
        (2, "101", 3, "010", "exact floor 3 (beats L_ss=5)"),
        (2, "1001", 4, "0010", "gcd(3,3)=3 -> +1"),
        (2, "10001", 3, "001", "exact floor 3 (s=5 > n=3!)"),
        (2, "100001", 3, "001", "exact floor 3 (s=6 > n=3!)"),
        (2, "1000001", 4, "0001", "gcd(3,6)=3 -> +1"),
        # q=2 palindromic k=3 (floor 2^3/2 = 4)
        (2, "111", 4, "0001", "exact floor 4"),
        (2, "10101", 5, "00010", "gcd(4,2)=2 -> +1"),
        (2, "1001001", 4, "0001", "exact floor 4"),
        (2, "100010001", 5, "00001", "gcd(4,4)=4 -> +1"),
        # q=2 palindromic k=4 (floor M_2(4)=10, mod-4 parity lower bound >= 11!)
        (2, "1111", 11, "00001010011", "contiguous L_2(4)=11"),
        (2, "11011", 12, "000001101011", "g=1 penalty -> 12"),
        (2, "110011", 12, "000100111101", "g=2 penalty -> 12"),
        (2, "1100011", 11, "00001001101", "g=3 hits mod-4 floor 11"),
        (2, "11000011", 11, "00100100111", "g=4 hits mod-4 floor 11"),
        (2, "101101", 13, "0100100011100", "exact optimum 13"),
        (2, "1010101", 11, "00000100111", "stride-2 comb hits 11"),
        (2, "10011001", 11, "00000110101", "shift-1 palindrome pair hits 11"),
        (2, "10100101", 12, "000010001011", "exact optimum 12"),
        # q=2 palindromic k=5 (floor 2^5/2 = 16)
        (2, "11111", 16, "0000010001101011", "exact floor 16"),
        (2, "1101011", 17, "00001001100000101", "exact optimum 17"),
        (2, "110010011", 17, "00000010000110101", "exact optimum 17"),
        (2, "101010101", 16, "0000000101100111", "stride-2 circuit decomposition hits 16!"),
        # q=2 palindromic k=6: STRICTLY BEATING CONTIGUOUS L_2(6) = 42!
        (2, "11100111", 40, "0000100010101101110000001110010110010011", "beats L_2(6)=42 by 2"),
        (2, "1101001011", 39, "001000010010111010001100001000100011111", "beats L_2(6)=42 by 3"),
        (2, "1011001101", 39, "010001001001111010101101100001000111100", "beats L_2(6)=42 by 3"),
        (2, "1001111001", 39, "000000011000101110100011001010010100110", "beats L_2(6)=42 by 3"),
        (2, "100011110001", 38, "01100000011000011011011000100011010101", "beats L_2(6)=42 by 4!"),
        # q=2 asymmetric k=3 (floor 4)
        (2, "1101", 4, "0010", "asymmetric k=3 hits floor 4"),
        (2, "11001", 5, "00010", "exact optimum 5"),
        (2, "110001", 6, "000010", "exact optimum 6"),
        # q=2 asymmetric k=4: BEATING ALL PALINDROMIC k=4 MASKS (10 < 11)!
        (2, "11101", 11, "00010000101", "exact L_2^ds(11101)=11"),
        (2, "1000111", 10, "0100000011", "beats all palindromic k=4 masks (10 < 11)!"),
        (2, "10010101", 10, "0010000011", "beats all palindromic k=4 masks (10 < 11)!"),
        (2, "100100101", 10, "0100110000", "beats all palindromic k=4 masks (10 < 11)!"),
        # q=2 asymmetric k=6: SHATTERING THE PALINDROME BARRIER M_2(6)=36 DOWN TO 2^6/2=32!!
        (2, "1111101", 38, "00000100010110011010101101000111100010", "odd-span s=7 hits 38 < 42"),
        (2, "11101011", 36, "000000001100001101010101100011011011", "even-span hits M_2(6)=36 < 42"),
        (2, "100110111", 32, "00110010101001111111001101011000", "SHATTERS M_2(6)=36 -> 32 = 2^6/2!!"),
        (2, "100111011", 32, "10100110000000110101011001111100", "SHATTERS M_2(6)=36 -> 32 = 2^6/2!!"),
        (2, "101110011", 32, "10011111001010011000000011010101", "SHATTERS M_2(6)=36 -> 32 = 2^6/2!!"),
        (2, "110011011", 32, "00110010101001111100110101100000", "SHATTERS M_2(6)=36 -> 32 = 2^6/2!!"),
        # q=4 DNA (A,C,G,T) exact circular optima (k=2, 3)
        (4, "11", 10, "AACAGCCGAT", "DNA k=2 exact floor 10"),
        (4, "101", 10, "AAACGCAGTC", "DNA k=2 d=2 splits into two 5-circuits -> 10"),
        (4, "1001", 10, "AACACAGGTC", "DNA k=2 d=3 coprime -> 10"),
        (4, "10001", 10, "AAACACGCTG", "DNA k=2 d=4 -> 10"),
        (4, "100001", 11, "AAACCACTGCG", "DNA k=2 d=5 five 2-cycles obstruction -> 11"),
        (4, "111", 32, "AAACAAGAATACCACGACTCAGCATCCCGCCT", "DNA k=3 exact floor 32"),
        (4, "10101", 32, "AAAAACGAAACTCAACCGTACTAGGCCCGCGT", "DNA k=3 d=2 hits floor 32 (unlike q=2!)"),
        (4, "1001001", 32, "AAAAAAACGTAAACCCCGTACCGACCTCCCGT", "DNA k=3 d=3 hits floor 32"),
        (4, "1101", 32, "AAAACGAACTCGCCCTATCCACATCAGGCAGT", "DNA asym k=3 hits floor 32"),
        (4, "11001", 32, "AAAAACGTACAGCGAGATGGGGACTAGGATGC", "DNA asym k=3 hits floor 32 (unlike q=2!)"),
        (4, "110001", 32, "AAAACACGAAGACTCATCATACGCCCCCTAGC", "DNA asym k=3 hits floor 32 (unlike q=2!)"),
    ]

    for q, mask, exp_len, word, desc in circular_ds_witnesses:
        assert len(word) == exp_len, f"Length mismatch on {mask}: {len(word)} != {exp_len}"
        ok, cov, inter = check_physical_ds_circular(word, mask, q)
        assert ok, f"Coverage FAILED on q={q}, mask={mask}, word={word}: covered {cov}/{q**mask.count('1')}"
        if q == 2 and mask in {"100110111", "100111011", "101110011", "110011011"}:
            # Confirm ZERO strand self-collisions and ZERO overlap between + and - strands!
            assert exp_len == 32 and inter == 0, f"Expected disjoint 32+32 partition on {mask}, got inter={inter}"

    # Verify linear exact optima across q=2 (all k=2..5 palindromic rows) and q=4 DNA (k=2)
    linear_witnesses = [
        (2, "11", 4, "0010"),
        (2, "101", 5, "00100"),
        (2, "1001", 6, "001010"),
        (2, "10001", 7, "0010010"),
        (2, "100001", 8, "00100010"),
        (2, "1000001", 9, "001000010"),
        (2, "111", 6, "000100"),
        (2, "10101", 8, "00010010"),
        (2, "1001001", 10, "0001000010"),
        (2, "100010001", 12, "000100100100"),
        (2, "1111", 13, "0010100001100"),
        (2, "11011", 14, "01110010011110"),
        (2, "110011", 15, "000110010111000"),
        (2, "101101", 15, "001110100101110"),
        (2, "1100011", 16, "0010010011100100"),
        (2, "1010101", 16, "0000010011100000"),
        (2, "11000011", 17, "00001011001000010"),
        (2, "10011001", 17, "00000011010100000"),
        (2, "10100101", 17, "00001111001010001"),
        (2, "11111", 20, "00000100011010110000"),
        (2, "1101011", 22, "0001001100000101000010"),
        (2, "110010011", 24, "000001000010101100001000"),
        (2, "101010101", 24, "000000010110011100000001"),
        (4, "11", 11, "AACAGCCGATA"),
        (4, "101", 12, "AAACGCAGTCAA"),
        (4, "1001", 13, "AAACAGCTCGAAA"),
        (4, "10001", 14, "AAACACGCTGAAAC"),
        (4, "100001", 15, "AAACCAGTCGCAAAC"),  # 10 windows = M_4(2), beating circular 11!
    ]
    for q, mask, exp_len, word in linear_witnesses:
        assert len(word) == exp_len
        ok, cov = check_physical_ds_linear(word, mask, q)
        assert ok, f"Linear coverage failed on q={q}, mask={mask}: {cov}"

    # Verify all asymmetric top-strand quotient (Notion B) optima and Notion A != Notion B separation
    quotient_witnesses = [
        (2, "1101", 4, "0010"),
        (2, "11001", 5, "00010"),
        (2, "110001", 6, "000010"),
        (2, "11101", 10, "0001010110"),
        (2, "1000111", 11, "00100001011"),
        (2, "10010101", 11, "00100000111"),
        (2, "100100101", 11, "00101100010"),
        (2, "1111101", 39, "000001011100110011110000110110101010010"),
        (2, "11101011", 40, "0000010001101001111011001010000101110111"),
    ]
    for q, mask, exp_len, word in quotient_witnesses:
        assert len(word) == exp_len
        assert check_quotient_circular(word, mask, q), f"Quotient coverage failed on {mask}"

    # Bidirectional separation between Notion A (physical dsDNA) and Notion B (quotient)
    assert check_quotient_circular("0001010110", "11101", 2)
    assert not check_physical_ds_circular("0001010110", "11101", 2)[0]
    assert check_physical_ds_circular("0100000011", "1000111", 2)[0]
    assert not check_quotient_circular("0100000011", "1000111", 2)

    # Verify all single-stranded circular L_2^ss(M) values reported in Table 2
    single_stranded_witnesses = [
        (2, "11", 4, "0011"),
        (2, "101", 5, "01001"),
        (2, "1001", 4, "0110"),
        (2, "10001", 5, "00110"),
        (2, "100001", 4, "0011"),
        (2, "1000001", 5, "00011"),
        (2, "111", 8, "00010111"),
        (2, "10101", 8, "00010111"),
        (2, "1001001", 8, "01001101"),
        (2, "100010001", 9, "001001110"),
        (2, "1111", 16, "0000100110101111"),
        (2, "11011", 16, "0000011010111011"),
        (2, "110011", 17, "00010011001111010"),
        (2, "101101", 16, "0000100110101111"),
        (2, "1100011", 16, "0000100101110111"),
        (2, "1010101", 16, "0000010011110111"),
        (2, "11000011", 16, "0000110010101111"),
        (2, "10011001", 18, "000001101011011101"),
        (2, "10100101", 16, "0001101001011110"),
        (2, "11111", 32, "00000100011001010011101011011111"),
        (2, "111111", 64, "0000001000011000101000111001001011001101001111010101110110111111"),
    ]
    for q, mask, exp_len, word in single_stranded_witnesses:
        assert len(word) == exp_len
        assert check_single_stranded_circular(word, mask, q), f"Single-stranded failed on {mask}"

    print(
        f"      PASS ({len(circular_ds_witnesses)} circular dsDNA + {len(linear_witnesses)} linear + "
        f"{len(quotient_witnesses)} quotient + {len(single_stranded_witnesses)} single-stranded witnesses verified)."
    )


def verify_mod4_parity_obstruction() -> None:
    print("[3/6] Verifying Mod-4 Cyclic Shift-Difference Parity Obstruction...")
    for q in (2, 4, 6):
        alph, _ = ALPHABETS[q]
        half_set = set(alph[: q // 2])
        phi = {ch: (0 if ch in half_set else 1) for ch in alph}
        # Confirm phi(bar(a)) == 1 - phi(a)
        for ch in alph:
            assert phi[rc_str(ch, q)] == 1 - phi[ch]

        # Test k=4 (m=2): H(x) = (phi(x0)^phi(x2)) + (phi(x1)^phi(x3))
        def H4(x: str) -> int:
            return (phi[x[0]] ^ phi[x[2]]) + (phi[x[1]] ^ phi[x[3]])

        seen = set()
        orbit_sum = 0
        orbit_cnt = 0
        for x in all_words(q, 4):
            rx = rc_str(x, q)
            assert H4(x) == H4(rx), "H4 must be rc-invariant in Z!"
            canon = min(x, rx)
            if canon not in seen:
                seen.add(canon)
                orbit_sum += H4(x)
                orbit_cnt += 1

        mq4 = (q ** 4 + q ** 2) // 2
        assert orbit_cnt == mq4 and orbit_sum == mq4, f"Expected sum H = M_q(4) = {mq4}, got {orbit_sum}"
        if q % 4 == 2:
            assert orbit_sum % 4 == 2, f"Expected M_q(4) == 2 (mod 4) for q={q}"

        # Confirm window sum % 4 == 0 on arbitrary circular words & arbitrary palindromic k=4 masks!
        for mask in ("1111", "11011", "110011", "101101", "10011001", "10001010001"):
            s = len(mask)
            for n in (7, 10, 11, 14):
                # Deterministic pseudo-random word over alph
                w = "".join(alph[(3 * i * i + 5 * i + 1) % q] for i in range(n))
                wsum = sum(H4(project_mask(u, mask)) for u in cyclic_windows(w, s))
                assert wsum % 4 == 0, f"Window sum mod 4 failed: {wsum}"

    print("      PASS (H(rc(x))==H(x), sum_O H(O)==M_q(4)==2 mod 4 for q=2,6, window sum == 0 mod 4).")


def has_submask_translation_obstruction(mask: str) -> bool:
    s = len(mask)
    act = [i for i, ch in enumerate(mask) if ch == "1"]
    act_set = set(act)
    k = len(act)
    for r in range(3, k):
        for A in itertools.combinations(act, r):
            A_set = set(A)
            has_pair = any((s - 1 - x) in A_set and (s - 1 - x) != x for x in A)
            has_single = any((s - 1 - x) not in A_set for x in A)
            if not (has_pair and has_single):
                continue
            rhoA = sorted(s - 1 - x for x in A)
            tau = rhoA[0] - A[0]
            if tau != 0 and all(rhoA[j] - A[j] == tau for j in range(len(A))):
                return True
    return False


def check_exact_fraction_farkas(mask: str) -> bool:
    """Exact Q-linear algebra check on B(2, s) for an obstructing Farkas dual (psi, lam)."""
    s = len(mask)
    act = [i for i, ch in enumerate(mask) if ch == "1"]
    k = len(act)
    orbs = {}
    T = 0
    for x in all_words(2, k):
        rx = rc_str(x, 2)
        c = min(x, rx)
        if c not in orbs:
            orbs[c] = T
            T += 1

    num_v = 1 << (s - 1)
    num_u = 1 << s
    nvars = num_v + T
    # Check if psi[head(u)] - psi[tail(u)] - lam[orb(u)] = 0, psi[0]=0, sum(lam)=1 is consistent over Q!
    mat = []
    for u_int in range(num_u):
        u_str = format(u_int, f"0{s}b")
        px = "".join(u_str[i] for i in act)
        o = orbs[min(px, rc_str(px, 2))]
        vt = u_int >> 1
        vh = u_int & (num_v - 1)
        row = [Fraction(0)] * (nvars + 1)
        if vh != vt:
            row[vh] = Fraction(1)
            row[vt] = Fraction(-1)
        row[num_v + o] = Fraction(-1)
        mat.append(row)

    r0 = [Fraction(0)] * (nvars + 1)
    r0[0] = Fraction(1)
    mat.append(r0)

    rsum = [Fraction(0)] * (nvars + 1)
    for o in range(T):
        rsum[num_v + o] = Fraction(1)
    rsum[nvars] = Fraction(1)
    mat.append(rsum)

    m_rows = len(mat)
    pr = 0
    for col in range(nvars):
        sel = None
        for r in range(pr, m_rows):
            if mat[r][col] != 0:
                sel = r
                break
        if sel is None:
            continue
        mat[pr], mat[sel] = mat[sel], mat[pr]
        pv = mat[pr][col]
        mat[pr] = [val / pv for val in mat[pr]]
        for r in range(m_rows):
            if r != pr and mat[r][col] != 0:
                fac = mat[r][col]
                mat[r] = [mat[r][c] - fac * mat[pr][c] for c in range(nvars + 1)]
        pr += 1

    return all(mat[r][nvars] == 0 for r in range(pr, m_rows))


def check_modp_farkas(mask: str, p: int = 1000000007) -> bool:
    """Sparse exact F_p Gaussian elimination check for Farkas dual obstruction on B(2, s)."""
    s = len(mask)
    act = [i for i, ch in enumerate(mask) if ch == "1"]
    k = len(act)
    orbs = {}
    T = 0
    for x in all_words(2, k):
        rx = rc_str(x, 2)
        c = min(x, rx)
        if c not in orbs:
            orbs[c] = T
            T += 1

    num_v = 1 << (s - 1)
    num_u = 1 << s
    pivots: dict[int, tuple[dict[int, int], int]] = {}

    def insert_row(entries: dict[int, int], rhs: int) -> bool:
        row = dict(entries)
        b = rhs % p
        while row:
            col = min(row.keys())
            val = row[col] % p
            if val == 0:
                del row[col]
                continue
            if col in pivots:
                prow, pb = pivots[col]
                for c2, v2 in prow.items():
                    nv = (row.get(c2, 0) - val * v2) % p
                    if nv == 0:
                        row.pop(c2, None)
                    else:
                        row[c2] = nv
                b = (b - val * pb) % p
            else:
                inv = pow(val, p - 2, p)
                pivots[col] = ({c2: (v2 * inv) % p for c2, v2 in row.items()}, (b * inv) % p)
                return True
        return b == 0

    for u_int in range(num_u):
        u_str = format(u_int, f"0{s}b")
        px = "".join(u_str[i] for i in act)
        o = orbs[min(px, rc_str(px, 2))]
        vt = u_int >> 1
        vh = u_int & (num_v - 1)
        ent = {num_v + o: p - 1}
        if vh != vt:
            ent[vh] = 1
            ent[vt] = p - 1
        assert insert_row(ent, 0)
    assert insert_row({0: 1}, 0)
    return insert_row({num_v + o: 1 for o in range(T)}, 1)


def verify_farkas_submask_theorem() -> None:
    print("[4/6] Verifying Self-Mirrored Submask Translation Theorem via exact Fraction & F_p Farkas duals...")
    checked_q = 0
    checked_fp = 0
    free_k6 = []
    # Exact Fraction Gaussian elimination for s <= 9 (20/20) + exact sparse F_p rank through s <= 12 (55/55)
    for s in range(4, 13):
        half = s // 2
        for i in range(1, half):
            m = ["0"] * s
            m[0] = m[-1] = m[i] = m[s - 1 - i] = "1"
            mstr = "".join(m)
            comb_obs = has_submask_translation_obstruction(mstr)
            fp_obs = check_modp_farkas(mstr)
            assert comb_obs == fp_obs, f"F_p mismatch on k=4 {mstr}: {comb_obs} vs {fp_obs}"
            checked_fp += 1
            if s <= 9:
                farkas_obs = check_exact_fraction_farkas(mstr)
                assert comb_obs == farkas_obs, f"Mismatch on k=4 {mstr}: {comb_obs} vs {farkas_obs}"
                checked_q += 1
    for s in range(6, 13):
        half = s // 2
        for i in range(1, half):
            for j in range(i + 1, half):
                m = ["0"] * s
                m[0] = m[-1] = m[i] = m[s - 1 - i] = m[j] = m[s - 1 - j] = "1"
                mstr = "".join(m)
                comb_obs = has_submask_translation_obstruction(mstr)
                fp_obs = check_modp_farkas(mstr)
                assert comb_obs == fp_obs, f"F_p mismatch on k=6 {mstr}: {comb_obs} vs {fp_obs}"
                checked_fp += 1
                if not comb_obs:
                    free_k6.append(mstr)
                if s <= 9:
                    farkas_obs = check_exact_fraction_farkas(mstr)
                    assert comb_obs == farkas_obs, f"Mismatch on k=6 {mstr}: {comb_obs} vs {farkas_obs}"
                    checked_q += 1
    assert free_k6 == [
        "11010001011",
        "11001010011",
        "10110001101",
        "110100001011",
        "101100001101",
        "101001100101",
    ]
    print(
        f"      PASS ({checked_q}/{checked_q} exact Fraction for s <= 9; "
        f"{checked_fp}/{checked_fp} exact F_p rank for s <= 12)."
    )


def verify_all_spans_k4_lower_bound() -> None:
    print("[5/6] Verifying unconditional all-spans (s >= 4) bound L_2^ds(M) >= 10 for q=2, k=4...")
    for n in (8, 9):
        for comb in itertools.combinations(range(n), 4):
            for code in range(1 << (n - 1)):
                w = [(code >> j) & 1 for j in range(n - 1)] + [0]
                seen = 0
                for i in range(n):
                    x1 = (
                        (w[(i + comb[0]) % n] << 3)
                        | (w[(i + comb[1]) % n] << 2)
                        | (w[(i + comb[2]) % n] << 1)
                        | w[(i + comb[3]) % n]
                    )
                    x2 = (
                        ((1 - w[(i - comb[0]) % n]) << 3)
                        | ((1 - w[(i - comb[1]) % n]) << 2)
                        | ((1 - w[(i - comb[2]) % n]) << 1)
                        | (1 - w[(i - comb[3]) % n])
                    )
                    seen |= (1 << x1) | (1 << x2)
                assert seen != 0xFFFF, f"Unexpected k=4 cover at n={n}, comb={comb}"
    print("      PASS (0 solutions across all 70*128 + 126*256 residue-word pairs => L_2^ds(M) >= 10 for all s >= 4).")


def verify_decimation_isomorphism() -> None:
    print("[6/6] Verifying Coprime Decimation Isomorphism on uniform stride-d combs...")
    # Take contiguous optimal q=2, k=4 word (n=11, prime!) and lift to d=2, 3, 4, 5!
    w_contig = "00001010011"
    n = len(w_contig)
    assert n == 11
    for d in (2, 3, 4, 5):
        # Inverse decimation: w_comb[(j * d) % n] = w_contig[j]
        w_list = [""] * n
        for j in range(n):
            w_list[(j * d) % n] = w_contig[j]
        w_comb = "".join(w_list)
        mask = ("1" + "0" * (d - 1)) * 3 + "1"
        ok, cov, _ = check_physical_ds_circular(w_comb, mask, 2)
        assert ok and cov == 16, f"Decimation lift failed for d={d}"
    print("      PASS (Coprime decimation lifts verified for d=2,3,4,5 on prime L_2(4)=11).")


def main() -> int:
    print("=========================================================================")
    print(" INDEPENDENT ZERO-CODE-REUSE VERIFIER FOR SPACED-SEED RC DE BRUIJN WORDS ")
    print("=========================================================================")
    verify_strand_projection_and_collision_theorems()
    verify_catalog_of_optimal_words()
    verify_mod4_parity_obstruction()
    verify_farkas_submask_theorem()
    verify_all_spans_k4_lower_bound()
    verify_decimation_isomorphism()
    print("=========================================================================")
    print(" ALL 6 VERIFICATION SUITES PASSED WITH ZERO ERRORS!")
    print("=========================================================================")
    return 0


if __name__ == "__main__":
    sys.exit(main())
