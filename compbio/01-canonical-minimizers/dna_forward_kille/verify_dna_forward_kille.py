#!/usr/bin/env python3
"""Independent zero-code-reuse verifier for Left-to-Solve `minimizer-density-lower-bound-dna`.

Follows the exact `verify_note` protocol of `minimizer-density-lower-bound-dna.json`:
1. Loads explicit lookup table `f : {A,C,G,T}^(w+k-1) -> {0, ..., w-1}` (lexicographic base-4 order
   with A=0, C=1, G=2, T=3: index(W) = sum_{i=0}^{w+k-2} digit(W[i]) * 4^(w+k-2-i)).
2. Enumerates all 4^(w+k) strings S in {A,C,G,T}^(w+k), verifies the forward condition
   `f(S[0..w+k-2]) <= f(S[1..w+k-1]) + 1` on EVERY S, and counts charged contexts
   `#{S : f(S[0..w+k-2]) != f(S[1..w+k-1]) + 1}` in exact integer / Fraction arithmetic.
3. Computes Kille et al. (2024) bound `g_4(w, k) = 4^{-(w+k)} * sum_{p | (w+k)} M_4(p) * ceil(p / w)`
   independently from Mobius inversion AND verifies per-necklace tightness across all 2,344 cyclic
   shift orbits of {A,C,G,T}^7 at (w, k) = (3, 4) (`d(f) = 7024 / 16384 = 439 / 1024 = g_4(3, 4)`).
4. Also verifies the (w, k) = (4, 5) constructive upper-bound table (`87,728 / 262,144 = 5,483 / 16,384`,
   within +0.394% relative of `g_4(4, 5) = 10,923 / 32,768`), and independently verifies the 1-cycle
   strand-equivariant forward obstruction (`ATATATT` + chord `TTATATT`).
"""
from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent


def mobius(n: int) -> int:
    m = 1
    p = 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            m = -m
        p += 1
    return -m if n > 1 else m


def aperiodic_necklaces(sigma: int, p: int) -> int:
    total = sum(mobius(p // d) * (sigma ** d) for d in range(1, p + 1) if p % d == 0)
    assert total % p == 0
    return total // p


def kille_mandatory_charged(sigma: int, w: int, k: int) -> int:
    L = w + k
    return sum(
        aperiodic_necklaces(sigma, p) * ((p + w - 1) // w)
        for p in range(1, L + 1)
        if L % p == 0
    )


def verify_lookup_table(sigma: int, w: int, k: int, table: list[int], require_exact_kille: bool) -> tuple[int, int]:
    ell = w + k - 1
    L = w + k
    n_win = sigma ** ell
    n_ctx = sigma ** L
    assert len(table) == n_win, f"Expected {n_win} entries, got {len(table)}"
    for idx, val in enumerate(table):
        assert isinstance(val, int) and 0 <= val < w, f"Invalid entry f[{idx}] = {val}"

    charged = 0
    for s in range(n_ctx):
        u = s // sigma
        v = s % n_win
        fu, fv = table[u], table[v]
        assert fu <= fv + 1, f"Forward violation at context {s}: f({u})={fu} > f({v})+1={fv+1}"
        if fu != fv + 1:
            charged += 1

    target = kille_mandatory_charged(sigma, w, k)
    assert charged >= target, f"Impossible density below Kille bound: {charged} < {target}"
    if require_exact_kille:
        assert charged == target, f"Expected exact Kille bound {target}, got {charged}"

        # Also audit every individual cyclic shift orbit (necklace) of Sigma^(w+k)
        seen = bytearray(n_ctx)
        hi_pow = sigma ** (L - 1)
        n_orbits = 0
        for s in range(n_ctx):
            if seen[s]:
                continue
            n_orbits += 1
            cur = s
            orb_len = 0
            orb_chg = 0
            while not seen[cur]:
                seen[cur] = 1
                orb_len += 1
                u = cur // sigma
                v = cur % n_win
                if table[u] != table[v] + 1:
                    orb_chg += 1
                cur = (cur % hi_pow) * sigma + (cur // hi_pow)
            req = (orb_len + w - 1) // w
            assert orb_chg == req, f"Necklace of period {orb_len} has {orb_chg} != {req} charged contexts"
        assert n_orbits == sum(aperiodic_necklaces(sigma, p) for p in range(1, L + 1) if L % p == 0)

    return charged, target


def verify_strand_equivariant_obstruction() -> None:
    """Verify the single-necklace (`ATATATT` + chord `TTATATT`) impossibility proof at (w, k) = (3, 4)."""
    comp = {"A": "T", "T": "A", "C": "G", "G": "C"}
    rc = lambda s: "".join(comp[c] for c in reversed(s))

    sr = "ATATATT"
    cyc_windows = [(sr + sr)[i : i + 6] for i in range(7)]
    assert cyc_windows[0] == "ATATAT" and rc(cyc_windows[0]) == cyc_windows[0]
    assert cyc_windows[6] == "TATATA" and rc(cyc_windows[6]) == cyc_windows[6]
    chord = "TTATATT"
    assert chord[:6] == cyc_windows[5] and chord[1:] == cyc_windows[1]

    # Exhaustively check all 3^7 assignments (f(u_0) .. f(u_6)) in {0,1,2}^7
    from itertools import product
    for tup in product((0, 1, 2), repeat=7):
        if tup[0] != 1 or tup[6] != 1:
            continue  # Forced by f(rc(W)) = 2 - f(W) on palindromes u_0, u_6
        if not all(tup[i] <= tup[(i + 1) % 7] + 1 for i in range(7)):
            continue  # Forwardness around ATATATT
        if not (tup[5] <= tup[1] + 1):
            continue  # Forwardness on direct chord TTATATT (u_5 -> u_1)
        chg = sum(1 for i in range(7) if tup[i] != tup[(i + 1) % 7] + 1)
        assert chg >= 4, f"Unexpected <4 charged assignment {tup}"


def verify_w3_k19_universal() -> None:
    """Verify the exact (w, k) = (3, 19) two-table + following-window certificate across all q = 1..23."""
    import base64
    import hashlib
    import lzma
    from math import comb

    cert = json.loads((HERE / "dna_w3_k19_exact_cert.json").read_text())
    primary = lzma.decompress(base64.b85decode(cert["primary_xz_b85"].encode("ascii")))
    b10 = lzma.decompress(base64.b85decode(cert["b10_xz_b85"].encode("ascii")))
    assert len(primary) == (1 << 21) and hashlib.sha256(primary).hexdigest() == cert["primary_sha256"]
    assert len(b10) == 1024 and hashlib.sha256(b10).hexdigest() == cert["b10_sha256"]
    assert max(primary) < 3 and max(b10) < 3 and b10[512] == 2 and b10[1] == 2

    n, w, h = 22, 3, 11
    size, mid = 1 << 21, 1 << 10
    alt_a = (size - 1) // 3
    alt_b = 2 * alt_a + 1
    follow_u = alt_b - 1
    unk = {0, alt_a, alt_b, follow_u}

    seen = [0] * n
    paid = [0] * n
    for x in range(1, 2 * size):
        u, v = x >> 1, x & (size - 1)
        if (u, v) in ((alt_a, alt_b), (alt_b, alt_a)):
            continue
        if u == alt_a and v == follow_u:
            charge = 0
        elif u == (alt_a >> 1) and v == alt_a:
            assert primary[u] == 1
            charge = 1
        elif v == follow_u:
            assert primary[u] == 0
            charge = 1
        elif u == follow_u:
            assert primary[v] in (1, 2)
            charge = 1
        elif u in unk:
            assert primary[v] == 2
            charge = 1
        elif v in unk:
            assert primary[u] == 0
            charge = 1
        else:
            jmp = 1 + primary[v] - primary[u]
            assert 0 <= jmp <= 3
            charge = int(jmp > 0)
        r = n - x.bit_count()
        seen[r] += 1
        paid[r] += charge
    assert seen == [comb(n, r) - 2 * (r == h) for r in range(n)]

    seen2 = [0] * h
    paid2 = [0] * h
    for t in range(3):
        a1 = int(t != 1) + int(b10[1] == 1)
        a1024 = int(b10[512] != 1) + int(t == 1)
        assert t <= a1 + 1 and a1 <= b10[1] + 1 and b10[512] <= a1024 + 1 and a1024 <= t + 1
        assert int(t <= a1) + int(a1 <= b10[1]) + int(b10[512] <= a1024) + int(a1024 <= t) == 2
    seen2[h - 1] += 4
    paid2[h - 1] += 2

    for x in range(1, 2 * mid):
        if x in (1, mid):
            continue
        u10, v10 = x >> 1, x & (mid - 1)
        bu, bv = b10[u10], b10[v10]
        av = int(bu != 1) + int(bv == 1)
        assert (av == 2) == (bv == 1) and av <= bv + 1 and bu <= av + 1
        r = h - x.bit_count()
        seen2[r] += 2
        paid2[r] += int(av <= bv) + int(bu <= av)
    assert seen2 == [2 * comb(h, r) for r in range(h)]

    for q in range(1, 24):
        mult = [sum(b**r for b in range(q)) for r in range(n)]
        mult2 = [sum((q - 1 - b) * (b**r) for b in range(q - 1)) for r in range(h)]
        assert sum(x * y for x, y in zip(seen, mult)) + sum(x * y for x, y in zip(seen2, mult2)) == q**n
        tot_paid = sum(x * y for x, y in zip(paid, mult)) + sum(x * y for x, y in zip(paid2, mult2))
        assert tot_paid == kille_mandatory_charged(q, 3, 19)
        if q == 4:
            assert tot_paid == 6_397_158_561_610
            assert Fraction(tot_paid, 4**22) == Fraction(3_198_579_280_805, 8_796_093_022_208)


def main() -> None:
    cert_34_json = json.loads((HERE / "dna_w3_k4_exact_439_1024.json").read_text())
    table_34 = cert_34_json["lookup_table"]
    chg_34, tgt_34 = verify_lookup_table(4, 3, 4, table_34, require_exact_kille=True)
    d_34 = Fraction(chg_34, 4 ** 7)
    assert d_34 == Fraction(439, 1024)
    print(
        f"[PASS 1/4] DNA (w,k)=(3,4): 4,096-window forward scheme verified across all 16,384 7-mers "
        f"and all 2,344 pure necklaces: charged = {chg_34}/16384 = {d_34} == g_4(3,4) (0 gap)."
    )

    table_45 = [int(x) for x in (HERE / "dna_w4_k5_upper_5483_16384.txt").read_text().split()]
    chg_45, tgt_45 = verify_lookup_table(4, 4, 5, table_45, require_exact_kille=False)
    d_45 = Fraction(chg_45, 4 ** 9)
    g_45 = Fraction(tgt_45, 4 ** 9)
    assert d_45 == Fraction(5483, 16384) and g_45 == Fraction(10923, 32768)
    rel_gap = float((d_45 - g_45) / g_45) * 100.0
    print(
        f"[PASS 2/4] DNA (w,k)=(4,5): 65,536-window forward scheme verified across all 262,144 9-mers: "
        f"0 violations, charged = {chg_45}/262144 = {d_45} vs g_4(4,5) = {g_45} (+{rel_gap:.3f}%)."
    )

    verify_w3_k19_universal()
    print(
        "[PASS 3/4] DNA (w,k)=(3,19): 2,097,152-mask + 1,024-byte following-window forward scheme verified across "
        "all q=1..23: q=4 charged = 6,397,158,561,610 / 4^22 = 3198579280805/8796093022208 == g_4(3,19) (0 gap)."
    )

    verify_strand_equivariant_obstruction()
    print(
        "[PASS 4/4] Strand-equivariant forward Kille obstruction verified on ATATATT + chord TTATATT "
        "(>= 4 > 3 charged contexts, matching Lean 4 theorem `canonical_forward_kille_obstruction`)."
    )
    print("ALL DNA FORWARD KILLE VERIFICATION GATES PASSED.")


if __name__ == "__main__":
    main()
