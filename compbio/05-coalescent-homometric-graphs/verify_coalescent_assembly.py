#!/usr/bin/env python3
"""
verify_coalescent_assembly.py
Independent zero-code-reuse exact rational (`fractions.Fraction`) referee verifier
for Problem #5: Homometric Collisions & Non-Monotone Read-Span Phase Transitions
in delta-Coalescent Interval De Bruijn Graphs.

Pure Python 3.14 standard library (`fractions`, `itertools`, `collections`).
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
import random
import sys


# =============================================================================
# 1. Core Exact Rational Data Structures & Coalescence Operators
# =============================================================================

def canonical_map(colors: tuple[int, ...], gaps: tuple[Fraction, ...]):
    """Canonical representation of an unoriented linear colored interval map."""
    fwd = (colors, gaps)
    rev = (colors[::-1], gaps[::-1])
    return min(fwd, rev)


def site_clipped_spectrum(colors: tuple[int, ...], gaps: tuple[Fraction, ...],
                          W: Fraction, strict_lt: bool = False) -> Counter:
    """Exact multiset of unoriented site-to-site sub-barcodes of span <= W (or < W)."""
    m = len(colors)
    spec: Counter = Counter()
    for a in range(m):
        span = Fraction(0)
        sub_c = [colors[a]]
        sub_g: list[Fraction] = []
        if (span < W) if strict_lt else (span <= W):
            spec[canonical_map(tuple(sub_c), tuple(sub_g))] += 1
        for b in range(a + 1, m):
            span += gaps[b - 1]
            if (span >= W) if strict_lt else (span > W):
                break
            sub_g.append(gaps[b - 1])
            sub_c.append(colors[b])
            spec[canonical_map(tuple(sub_c), tuple(sub_g))] += 1
    return spec


def continuous_open_window_measure_circular(
    colors: tuple[int, ...], gaps: tuple[Fraction, ...], W: Fraction
) -> dict:
    """
    Independently computes the exact Lebesgue-measure density distribution of
    unoriented open windows (t, t + W) as t sweeps around the circular chromosome
    of circumference L = sum(gaps), with ZERO use of the inclusion-exclusion formula!
    Splits t in [0, L) at all critical event coordinates {x_i, (x_i - W) mod L}.
    """
    m = len(colors)
    L = sum(gaps, Fraction(0))
    assert L > W > 0
    xs = [Fraction(0)]
    for g in gaps[:-1]:
        xs.append(xs[-1] + g)
    assert xs[-1] + gaps[-1] == L

    events = {Fraction(0), L}
    for x in xs:
        events.add(x % L)
        events.add((x - W) % L)
    ev_sorted = sorted(events)

    # Represent piecewise-linear overhang profile per canonical internal sub-barcode:
    # Within each elementary interval (t0, t1), the set of sites inside (t, t + W) is constant,
    # and the left overhang u(t) = (first_site - t) mod L sweeps uniformly over an open interval!
    empty_measure = Fraction(0)
    overhang_intervals: dict[tuple, list[tuple[Fraction, Fraction]]] = {}

    for idx in range(len(ev_sorted) - 1):
        t0, t1 = ev_sorted[idx], ev_sorted[idx + 1]
        dt = t1 - t0
        if dt == 0:
            continue
        t_mid = (t0 + t1) / 2
        # Collect sites strictly inside (t_mid, t_mid + W) on R / L Z
        inside = []
        for k in range(m):
            offset = (xs[k] - t_mid) % L
            if Fraction(0) < offset < W:
                inside.append((offset, colors[k]))
        if not inside:
            empty_measure += dt
            continue
        inside.sort(key=lambda z: z[0])
        sub_c = tuple(c for _, c in inside)
        sub_g = tuple(inside[r + 1][0] - inside[r][0] for r in range(len(inside) - 1))
        span = inside[-1][0] - inside[0][0]
        u_mid = inside[0][0]  # left overhang at t_mid; as t increases, u decreases at slope -1
        u_lo = u_mid - dt / 2
        u_hi = u_mid + dt / 2

        fwd = (sub_c, sub_g)
        rev = (sub_c[::-1], sub_g[::-1])
        slack = W - span
        if fwd < rev:
            can = fwd
            iv = (u_lo, u_hi)
        elif rev < fwd:
            can = rev
            # Reversing the window maps left overhang u -> right overhang (W - span) - u
            iv = (slack - u_hi, slack - u_lo)
        else:
            # Palindromic sub-barcode: fold [0, slack] around slack / 2!
            can = fwd
            mid_s = slack / 2
            pieces = []
            if u_lo < mid_s and u_hi > mid_s:
                pieces.append((u_lo, mid_s))
                pieces.append((mid_s, u_hi))
            else:
                pieces.append((u_lo, u_hi))
            for a, b in pieces:
                if (a + b) / 2 > mid_s:
                    a, b = slack - b, slack - a
                overhang_intervals.setdefault(can, []).append((a, b))
            continue
        overhang_intervals.setdefault(can, []).append(iv)

    # Convert interval multi-cover into exact canonical step-function profile on [0, slack]
    canonical_profiles = {"EMPTY": empty_measure}
    for can, ivs in overhang_intervals.items():
        pts = sorted({p for iv in ivs for p in iv})
        step_fn = []
        for r in range(len(pts) - 1):
            a, b = pts[r], pts[r + 1]
            if a == b:
                continue
            mid = (a + b) / 2
            mult = sum(1 for lo, hi in ivs if lo <= mid <= hi)
            if mult > 0:
                if step_fn and step_fn[-1][1] == a and step_fn[-1][2] == mult:
                    step_fn[-1] = (step_fn[-1][0], b, mult)
                else:
                    step_fn.append((a, b, mult))
        canonical_profiles[can] = tuple(step_fn)
    return canonical_profiles


def coalesce_raw_genome(
    xs: list[Fraction], colors: list[int], delta: Fraction, mode: str
) -> tuple[tuple[int, ...], tuple[Fraction, ...]]:
    """
    Independent implementation of the 4 delta-coalescence operators:
      - 'centroid': transitive single-linkage (`x_{k+1} - x_k < delta`), centroid position, bitwise-OR color
      - 'left_anchor': transitive single-linkage, leftmost site position, bitwise-OR color
      - 'gap_deletion': transitive single-linkage, intra-cluster gaps contracted to 0, bitwise-OR color
      - 'span_aware': left-to-right bounded-span (`x_j - x_anchor < delta`), centroid position, bitwise-OR color
    """
    assert len(xs) == len(colors) >= 1
    assert all(xs[i] < xs[i + 1] for i in range(len(xs) - 1))

    if mode == "gap_deletion":
        out_c = []
        out_g = []
        cur_c = colors[0]
        for i in range(1, len(xs)):
            g = xs[i] - xs[i - 1]
            if g < delta:
                cur_c |= colors[i]
            else:
                out_c.append(cur_c)
                out_g.append(g)
                cur_c = colors[i]
        out_c.append(cur_c)
        return tuple(out_c), tuple(out_g)

    pos_list = []
    col_list = []
    i = 0
    n = len(xs)
    while i < n:
        j = i
        c_mask = colors[i]
        s_x = xs[i]
        while j + 1 < n:
            if mode == "span_aware":
                cond = (xs[j + 1] - xs[i]) < delta
            else:
                cond = (xs[j + 1] - xs[j]) < delta
            if not cond:
                break
            j += 1
            c_mask |= colors[j]
            s_x += xs[j]
        if mode == "left_anchor":
            pos_list.append(xs[i])
        else:
            pos_list.append(s_x / (j - i + 1))
        col_list.append(c_mask)
        i = j + 1

    gaps = tuple(pos_list[k + 1] - pos_list[k] for k in range(len(pos_list) - 1))
    return tuple(col_list), gaps


# =============================================================================
# 2. Independent Exact Backtracking Reconstructor & Algebraic W* Formula
# =============================================================================

def exact_backtracking_is_unique(
    colors: tuple[int, ...], gaps: tuple[Fraction, ...], W: Fraction
) -> tuple[bool, tuple | None]:
    """
    Finds via exact branch-and-bound whether `M = (colors, gaps)` is the unique
    unoriented linear colored interval map having `site_clipped_spectrum(M, W)`.
    Returns `(is_unique, alternative_canonical_map_or_None)`.
    """
    m = len(colors)
    if m <= 1:
        return True, None
    max_g = max(gaps)
    if W < max_g:
        return False, None

    target = site_clipped_spectrum(colors, gaps, W)
    orig_can = canonical_map(colors, gaps)
    rem_c = Counter(colors)
    rem_g = Counter(gaps)

    cur_c: list[int] = []
    cur_g: list[Fraction] = []
    alt_found: list[tuple] = []

    def dfs(pos: int):
        if alt_found:
            return
        if pos == m:
            if all(v == 0 for v in target.values()):
                cand = canonical_map(tuple(cur_c), tuple(cur_g))
                if cand != orig_can:
                    alt_found.append(cand)
            return

        for g in list(rem_g.keys()):
            if rem_g[g] == 0:
                continue
            rem_g[g] -= 1
            cur_g.append(g)
            for c in list(rem_c.keys()):
                if rem_c[c] == 0:
                    continue
                rem_c[c] -= 1
                cur_c.append(c)

                used = []
                ok = True
                sb0 = canonical_map((c,), ())
                if target[sb0] <= 0:
                    ok = False
                else:
                    target[sb0] -= 1
                    used.append(sb0)

                sp = Fraction(0)
                for a in range(pos - 1, -1, -1):
                    if not ok:
                        break
                    sp += cur_g[a]
                    if sp > W:
                        break
                    sb = canonical_map(tuple(cur_c[a:pos + 1]), tuple(cur_g[a:pos]))
                    if target[sb] <= 0:
                        ok = False
                    else:
                        target[sb] -= 1
                        used.append(sb)

                if ok:
                    dfs(pos + 1)

                for sb in used:
                    target[sb] += 1
                cur_c.pop()
                rem_c[c] += 1
                if alt_found:
                    break
            cur_g.pop()
            rem_g[g] += 1
            if alt_found:
                break

    for c0 in list(rem_c.keys()):
        rem_c[c0] -= 1
        cur_c.append(c0)
        sb0 = canonical_map((c0,), ())
        target[sb0] -= 1
        dfs(1)
        target[sb0] += 1
        cur_c.pop()
        rem_c[c0] += 1
        if alt_found:
            break

    return (len(alt_found) == 0), (alt_found[0] if alt_found else None)


def algebraic_W_star(
    colors: tuple[int, ...], gaps: tuple[Fraction, ...]
) -> tuple[Fraction, tuple | None]:
    """
    Independent Python Fraction implementation of Theorem A.3 (Bidirected Kotzig-Ukkonen
    Unoriented Interval Threshold W*(M)) over Q, returning `(W_star, tight_alt_witness)`.
    """
    m = len(colors)
    if m <= 1:
        return Fraction(0), None
    max_gap = max(gaps)
    total_len = sum(gaps, Fraction(0))
    INF = 2 * total_len + max_gap

    C = list(colors)
    G = list(gaps) + [INF]
    orig_can = canonical_map(colors, gaps)

    best = max_gap
    best_witness = None

    # Move I: Asymmetric-core inverted-repeat flips
    for i in range(m):
        for j in range(m):
            for r in range(1, m // 2 + 1):
                if C[(i + r - 1) % m] != C[(j - (r - 1)) % m]:
                    break
                if r >= 2 and G[(i + r - 2) % m] != G[(j - (r - 1)) % m]:
                    break
                start2 = (j - r + 1) % m
                dist = (start2 - i) % m
                if dist < r or dist > m - r:
                    continue
                gaps_arc1 = dist - r + 1
                gaps_arc2 = m - dist - r + 1
                if gaps_arc1 == 1 or gaps_arc2 == 1:
                    continue

                ext1 = min(G[(i + r - 1) % m], G[(j - r) % m])
                ext2 = min(G[(i - 1) % m], G[j % m])
                span_sites = sum((G[(i + t) % m] for t in range(r - 1)), Fraction(0))
                eff_len = ext1 + span_sites + ext2
                if eff_len <= best:
                    continue

                C2 = C[:]
                G2 = G[:]
                for t in range(gaps_arc1 - 1):
                    C2[(i + r + t) % m] = C[(j - r - t) % m]
                for t in range(gaps_arc1):
                    G2[(i + r - 1 + t) % m] = G[(j - r - t) % m]

                if INF not in G2:
                    continue
                inf_idx = G2.index(INF)
                mc = tuple(C2[(inf_idx + 1 + t) % m] for t in range(m))
                mg = tuple(G2[(inf_idx + 1 + t) % m] for t in range(m - 1))
                cand = canonical_map(mc, mg)
                if cand != orig_can:
                    best = eff_len
                    best_witness = cand

    # Move II: Maximal direct interleaved & shared-anchor transpositions
    freps = []
    for i1 in range(m):
        for i2 in range(i1 + 1, m):
            r_max = 0
            for r in range(1, m + 1):
                if C[(i1 + r - 1) % m] != C[(i2 + r - 1) % m]:
                    break
                if r >= 2 and G[(i1 + r - 2) % m] != G[(i2 + r - 2) % m]:
                    break
                r_max = r
            if r_max >= 1:
                sp = sum((G[(i1 + t) % m] for t in range(r_max - 1)), Fraction(0))
                el = min(G[(i1 - 1) % m], G[(i2 - 1) % m])
                er = min(G[(i1 + r_max - 1) % m], G[(i2 + r_max - 1) % m])
                freps.append((i1, i2, r_max, el + sp + er, el, er))

    pos = [Fraction(0)]
    for k in range(1, m):
        pos.append(pos[-1] + G[k - 1])
    C_len = pos[-1] + G[-1]

    def in_open(s: Fraction, x: Fraction, e: Fraction) -> bool:
        de = (e - s) % C_len
        dx = (x - s) % C_len
        return Fraction(0) < dx < de

    def swap_arcs(p1: Fraction, q1: Fraction, p2: Fraction, q2: Fraction):
        def get_arc(a: Fraction, b: Fraction):
            d = (b - a) % C_len
            if d == 0:
                return d, []
            pts = []
            for k in range(m):
                off = (pos[k] - a) % C_len
                if off == 0:
                    off = C_len
                if Fraction(0) < off <= d:
                    pts.append((off, C[k]))
            pts.sort(key=lambda z: z[0])
            return d, pts

        d1, A1 = get_arc(p1, q1)
        d2, A2 = get_arc(q1, p2)
        d3, A3 = get_arc(p2, q2)
        d4, A4 = get_arc(q2, p1)
        if d1 + d2 + d3 + d4 != C_len or (len(A1) + len(A2) + len(A3) + len(A4)) != m:
            return orig_can
        ns = []
        cur = Fraction(0)
        for d, A in ((d3, A3), (d2, A2), (d1, A1), (d4, A4)):
            for off, col in A:
                ns.append((cur + off, col))
            cur += d
        C2 = [col for _, col in ns]
        G2 = []
        for k in range(m):
            nxt = ns[k + 1][0] if (k + 1 < m) else (ns[0][0] + C_len)
            g = nxt - ns[k][0]
            if g <= 0:
                return orig_can
            G2.append(g)
        if INF not in G2:
            return orig_can
        inf_idx = G2.index(INF)
        mc = tuple(C2[(inf_idx + 1 + t) % m] for t in range(m))
        mg = tuple(G2[(inf_idx + 1 + t) % m] for t in range(m - 1))
        return canonical_map(mc, mg)

    for u in range(len(freps)):
        for v in range(u + 1, len(freps)):
            i1_u, i2_u, _, L_u, el_u, er_u = freps[u]
            i1_v, i2_v, _, L_v, el_v, er_v = freps[v]
            L = min(L_u, L_v)
            if L <= best:
                continue
            cut_u = min(el_u, L - min(L / 2, er_u / 2))
            cut_v = min(el_v, L - min(L / 2, er_v / 2))
            s1 = (pos[i1_u] - cut_u) % C_len
            s2 = (pos[i2_u] - cut_u) % C_len
            t1 = (pos[i1_v] - cut_v) % C_len
            t2 = (pos[i2_v] - cut_v) % C_len

            cands_p = []
            if in_open(s1, t1, s2) and in_open(s2, t2, s1):
                cands_p.append((s1, t1, s2, t2))
            if in_open(s1, t2, s2) and in_open(s2, t1, s1):
                cands_p.append((s1, t2, s2, t1))
            for x, y, z in ((s2, t2, s1), (s2, t1, s1), (s1, t2, s2), (s1, t1, s2)):
                if (s1 == t1 and (x, y, z) == (s2, t2, s1)) or \
                   (s1 == t2 and (x, y, z) == (s2, t1, s1)) or \
                   (s2 == t1 and (x, y, z) == (s1, t2, s2)) or \
                   (s2 == t2 and (x, y, z) == (s1, t1, s2)):
                    if len({x, y, z}) == 3:
                        cands_p.append((x, y, z, z) if in_open(x, y, z) else (y, x, z, z))

            for p1, q1, p2, q2 in cands_p:
                cand = swap_arcs(p1, q1, p2, q2)
                if cand != orig_can:
                    best = L
                    best_witness = cand
                    break

    return best, best_witness


# =============================================================================
# 3. Verification Checks (Check 1 .. Check 6)
# =============================================================================

def check_1_window_subbarcode_duality():
    print("[Check 1] Verifying Theorem 0 (Continuous Sliding-Window <-> Site-Clipped Sub-Barcode Duality)...")
    # Circular isomers G1 = (10, 3, 7, 11) vs G2 = (10, 7, 3, 11), critical threshold W* = 13
    c = (1, 1, 1, 1)
    g1 = tuple(Fraction(x) for x in (10, 3, 7, 11))
    g2 = tuple(Fraction(x) for x in (10, 7, 3, 11))

    for W in (Fraction(5), Fraction(25, 2), Fraction(13)):
        win_eq = (continuous_open_window_measure_circular(c, g1, W) ==
                  continuous_open_window_measure_circular(c, g2, W))
        # Open circular window of length W matches iff strictly-< W site-clipped sub-barcodes match
        # (here all gaps <= 11; at W = 5, both have empty gaps > 5 summing to (10-5)+(7-5)+(11-5) = 13!)
        clip_eq_1 = (site_clipped_spectrum(c + c[:1], g1, W, strict_lt=True) is not None)
        # Compute circular strictly-< W clipped sub-barcodes directly
        def circ_clip_lt(cols, gps, w_lim):
            m = len(cols)
            sp = Counter()
            for a in range(m):
                s = Fraction(0)
                sc = [cols[a]]
                sg = []
                sp[canonical_map(tuple(sc), tuple(sg))] += 1
                for step in range(1, m):
                    g = gps[(a + step - 1) % m]
                    if s + g >= w_lim:
                        break
                    s += g
                    sg.append(g)
                    sc.append(cols[(a + step) % m])
                    sp[canonical_map(tuple(sc), tuple(sg))] += 1
            return sp

        clip_eq = (circ_clip_lt(c, g1, W) == circ_clip_lt(c, g2, W))
        assert win_eq == clip_eq, f"Duality mismatch at W={W}"
        if W <= 13:
            # Open windows (t, t+13) still exclude closed span 13!
            assert win_eq is True
    # At W = 27/2 = 13.5 > 13, open windows contain span-13 (10, 3) and distinguish G1 from G2!
    assert (continuous_open_window_measure_circular(c, g1, Fraction(27, 2)) !=
            continuous_open_window_measure_circular(c, g2, Fraction(27, 2)))
    print("  PASS: Exact Lebesgue-measure window duality verified on rational spans.")


def check_2_probe_a_ukkonen_and_negative_evidence():
    print("[Check 2] Verifying Probe A (Unoriented Colored Interval Ukkonen Theorem & Negative-Evidence Witness)...")
    # 2a. Negative-Evidence Witness: M = (1 -3-> 3 -2-> 2 -1-> 3)
    c_neg = (1, 3, 2, 3)
    g_neg = tuple(Fraction(x) for x in (3, 2, 1))
    w_star, alt = algebraic_W_star(c_neg, g_neg)
    assert w_star == Fraction(4)
    uniq_3, alt_3 = exact_backtracking_is_unique(c_neg, g_neg, Fraction(3))
    uniq_4, _ = exact_backtracking_is_unique(c_neg, g_neg, Fraction(4))
    assert not uniq_3 and uniq_4
    # Confirm M itself has NO sub-barcode of physical span 4!
    all_spans_M = {sum(g_neg[a:b], Fraction(0)) for a in range(4) for b in range(a + 1, 4)}
    assert Fraction(4) not in all_spans_M
    print(f"  Verified Negative-Evidence Witness: spans(M)={sorted(all_spans_M)}, yet W*(M)={w_star} (alt={alt_3})!")

    # 2b. Cross-check 250 random + adversarial rational/integer maps against exact backtracking
    rng = random.Random(20261227)
    for trial in range(250):
        m = 3 + (trial % 6)
        nc = 1 + (trial % 3)
        denom = 1 if (trial % 3 != 0) else 2
        cols = tuple(rng.randint(1, nc) for _ in range(m))
        gps = tuple(Fraction(rng.randint(1, 8), denom) for _ in range(m - 1))
        w_alg, wit = algebraic_W_star(cols, gps)
        # Verify uniquely reconstructible at w_alg, and NOT unique at w_alg - 1/(2*denom) if w_alg > max(gps)
        u_at, _ = exact_backtracking_is_unique(cols, gps, w_alg)
        assert u_at, f"Failed uniqueness at W*={w_alg} on trial {trial}"
        if w_alg > max(gps):
            assert wit is not None and wit != canonical_map(cols, gps)
            assert site_clipped_spectrum(wit[0], wit[1], w_alg - Fraction(1, 4 * denom)) == \
                   site_clipped_spectrum(cols, gps, w_alg - Fraction(1, 4 * denom))
            u_below, _ = exact_backtracking_is_unique(cols, gps, w_alg - Fraction(1, 2 * denom))
            assert not u_below, f"Unexpected uniqueness below W*={w_alg} on trial {trial}"
    print("  PASS: 250 / 250 rational & colored maps matched exact backtracking solver to the exact Fraction.")


def check_3_probe_b_oscillation_and_lean_witnesses():
    print("[Check 3] Verifying Probe B (4-Phase Oscillatory Chromosome & Lean All-Integer Witnesses)...")
    # 3a. 63-site 1-color 4-phase oscillatory chromosome under Centroid Single-Linkage Coalescence
    xs = [Fraction(1000)]
    spacing = [5100, 5300, 5700, 6100, 5200, 5900, 6300, 5400, 6000]
    b = [7000]
    for s in spacing:
        b.append(b[-1] + s)
    for bk in b:
        xs.extend([Fraction(bk), Fraction(bk + 300)])
    y_mid = (b[-1] + 150) + 4800
    xs.append(Fraction(y_mid))
    c2_first = y_mid + 7900
    cent2 = [c2_first]
    for s in reversed(spacing):
        cent2.append(cent2[-1] + s)
    for ck in cent2:
        yk = ck - 150
        xs.extend([Fraction(yk - 45), Fraction(yk + 45), Fraction(yk + 255), Fraction(yk + 345)])
    xs.append(Fraction(cent2[-1] + 8500))
    cols = [1] * len(xs)
    assert len(xs) == 63

    expected_phases = [
        (Fraction(0), 63, Fraction(12805)),
        (Fraction(90), 63, Fraction(12805)),
        (Fraction(91), 43, Fraction(61950)),
        (Fraction(210), 43, Fraction(61950)),
        (Fraction(211), 33, Fraction(13900)),
        (Fraction(300), 33, Fraction(13900)),
        (Fraction(301), 23, Fraction(61950)),
        (Fraction(1000), 23, Fraction(61950)),
    ]
    for d_val, exp_m, exp_w in expected_phases:
        mc, mg = coalesce_raw_genome(xs, cols, d_val, "centroid")
        w_val, wit = algebraic_W_star(mc, mg)
        assert len(mc) == exp_m and w_val == exp_w, f"Mismatch at delta={d_val}: got {(len(mc), w_val)}"
        if exp_w == Fraction(61950):
            assert wit is not None
            # Explicitly check spectrum equality of the two 129.35 kbp chromosomes at W = 61949!
            assert site_clipped_spectrum(mc, mg, Fraction(61949)) == \
                   site_clipped_spectrum(wit[0], wit[1], Fraction(61949))
            assert site_clipped_spectrum(mc, mg, Fraction(61950)) != \
                   site_clipped_spectrum(wit[0], wit[1], Fraction(61950))

    # 3b. Lean Witness A (Repeat-Explosion Upward Jump) & Witness B (Core-Symmetrization Downward Drop)
    raw_up = [Fraction(x) for x in (0, 9, 19, 28, 29, 30, 39, 46, 61, 71, 81, 91, 102)]
    cu0, gu0 = coalesce_raw_genome(raw_up, [1] * len(raw_up), Fraction(0), "centroid")
    cu2, gu2 = coalesce_raw_genome(raw_up, [1] * len(raw_up), Fraction(2), "centroid")
    wu0, _ = algebraic_W_star(cu0, gu0)
    wu2, _ = algebraic_W_star(cu2, gu2)
    assert exact_backtracking_is_unique(cu0, gu0, wu0)[0] and not exact_backtracking_is_unique(cu0, gu0, wu0 - 1)[0]
    assert exact_backtracking_is_unique(cu2, gu2, wu2)[0] and not exact_backtracking_is_unique(cu2, gu2, wu2 - 1)[0]
    assert wu0 == Fraction(28) and wu2 == Fraction(46), f"Unexpected rawUp W*: {wu0} -> {wu2}"

    raw_down = [Fraction(x) for x in (0, 9, 19, 29, 39, 40, 44, 53, 63, 73, 84)]
    cd0, gd0 = coalesce_raw_genome(raw_down, [1] * len(raw_down), Fraction(0), "centroid")
    cd5, gd5 = coalesce_raw_genome(raw_down, [1] * len(raw_down), Fraction(5), "centroid")
    wd0, _ = algebraic_W_star(cd0, gd0)
    wd5, _ = algebraic_W_star(cd5, gd5)
    assert exact_backtracking_is_unique(cd0, gd0, wd0)[0] and not exact_backtracking_is_unique(cd0, gd0, wd0 - 1)[0]
    assert exact_backtracking_is_unique(cd5, gd5, wd5)[0] and not exact_backtracking_is_unique(cd5, gd5, wd5 - 1)[0]
    assert wd0 == Fraction(38) and wd5 == Fraction(30), f"Unexpected rawDown W*: {wd0} -> {wd5}"
    print(f"  PASS: 4-phase oscillation (12805 -> 61950 -> 13900 -> 61950) & Lean witnesses (Up: {wu0}->{wu2}, Down: {wd0}->{wd5}) verified!")


def check_4_probe_c_homometric_and_2color():
    print("[Check 4] Verifying Probe C (Polynomial Factorization, 2-Color Elimination, and Coalescent/Quantized Digest Collisions)...")
    def pdiff(pts):
        return tuple(sorted(abs(b - a) for a, b in combinations(pts, 2)))

    def can_pts(pts):
        s = sorted(pts)
        m = s[0]
        a = tuple(x - m for x in s)
        mx = a[-1]
        b = tuple(mx - x for x in reversed(a))
        return min(a, b)

    # 4a. Classical n=6, d=11 Rosenblatt-Seymour polynomial identity
    A6 = (0, 1, 2, 6, 8, 11)
    B6 = (0, 1, 6, 7, 9, 11)
    assert can_pts(A6) != can_pts(B6) and pdiff(A6) == pdiff(B6)

    # Verify polynomial factorization:
    # F_A(z) = (1 + z^2)(1 + z + z^4)(1 - z^3 + z^5)
    # F_B(z) = (1 + z^2)(1 + z + z^4)(1 - z^2 + z^5)
    def poly_mul(p, q):
        out = [0] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                out[i + j] += a * b
        return out

    f0 = [1, 0, 1]                   # 1 + z^2
    f1 = [1, 1, 0, 0, 1]             # 1 + z + z^4
    f2 = [1, 0, 0, -1, 0, 1]         # 1 - z^3 + z^5
    f2_star = list(reversed(f2))     # 1 - z^2 + z^5
    FA = poly_mul(poly_mul(f0, f1), f2)
    FB = poly_mul(poly_mul(f0, f1), f2_star)
    assert [i for i, v in enumerate(FA) if v == 1] == list(A6) and all(v in (0, 1) for v in FA)
    assert [i for i, v in enumerate(FB) if v == 1] == list(B6) and all(v in (0, 1) for v in FB)

    # Verify 62/62 (100%) 2-color elimination on (A6, B6)
    def col_digest(pts, cols):
        res = [(-c, 0) for c in cols]
        for (i, x), (j, y) in combinations(enumerate(pts), 2):
            res.append((cols[i] + cols[j], abs(y - x)))
        return tuple(sorted(res))

    B6_cdigests = {col_digest(B6, cb) for cb in product((1, 2), repeat=6)}
    surv6 = sum(1 for ca in product((1, 2), repeat=6)
                if len(set(ca)) == 2 and col_digest(A6, ca) in B6_cdigests)
    assert surv6 == 0

    # 4b. Prime n=7, d=12 2-color homometric survival witness
    A7 = (0, 1, 3, 6, 7, 8, 12)
    cA7 = (2, 2, 2, 2, 1, 1, 1)
    B7 = (0, 1, 5, 6, 7, 9, 12)
    cB7 = (1, 1, 1, 2, 2, 2, 2)
    assert can_pts(A7) != can_pts(B7)
    assert col_digest(A7, cA7) == col_digest(B7, cB7)

    # 4c. n=9, d=11 3-color Minkowski-sum homometric witness: P = {0, 1, 4}, Q = {0, 2, 7}
    P3, Q3, Q3s = (0, 1, 4), (0, 2, 7), (0, 5, 7)
    A9 = tuple(sorted(p + q for p in P3 for q in Q3))
    B9 = tuple(sorted(p + q for p in P3 for q in Q3s))
    cA9 = tuple({p + q: idx + 1 for idx, p in enumerate(P3) for q in Q3}[x] for x in A9)
    cB9 = tuple({p + q: idx + 1 for idx, p in enumerate(P3) for q in Q3s}[x] for x in B9)
    assert len(A9) == 9 and can_pts(A9) != can_pts(B9)
    def multi_col_digest(pts, cols):
        res = [((0, c), 0) for c in cols]
        for (i, x), (j, y) in combinations(enumerate(pts), 2):
            pair = tuple(sorted((cols[i], cols[j])))
            res.append((pair, abs(y - x)))
        return tuple(sorted(res))
    assert multi_col_digest(A9, cA9) == multi_col_digest(B9, cB9)

    # 4d. Minimal delta-Coalescent Homometric Collisions at delta = 2
    # Left-Anchor 7 -> 6 (d = 22)
    LA_A = [Fraction(x) for x in (0, 1, 4, 8, 10, 20, 22)]
    LA_B = [Fraction(x) for x in (0, 1, 6, 10, 18, 20, 22)]
    assert pdiff(LA_A) != pdiff(LA_B)
    _, g_la_a = coalesce_raw_genome(LA_A, [1] * 7, Fraction(2), "left_anchor")
    _, g_la_b = coalesce_raw_genome(LA_B, [1] * 7, Fraction(2), "left_anchor")
    t_la_a = [Fraction(0)]
    for g in g_la_a: t_la_a.append(t_la_a[-1] + g)
    t_la_b = [Fraction(0)]
    for g in g_la_b: t_la_b.append(t_la_b[-1] + g)
    assert len(t_la_a) == 6 and len(t_la_b) == 6
    assert can_pts(t_la_a) != can_pts(t_la_b) and pdiff(t_la_a) == pdiff(t_la_b)

    # Centroid 8 -> 6 (d = 22)
    CE_A = [Fraction(x) for x in (0, 2, 4, 11, 12, 13, 16, 22)]
    CE_B = [Fraction(x) for x in (0, 2, 12, 14, 17, 18, 19, 22)]
    assert pdiff(CE_A) != pdiff(CE_B)
    _, g_ce_a = coalesce_raw_genome(CE_A, [1] * 8, Fraction(2), "centroid")
    _, g_ce_b = coalesce_raw_genome(CE_B, [1] * 8, Fraction(2), "centroid")
    t_ce_a = [Fraction(0)]
    for g in g_ce_a: t_ce_a.append(t_ce_a[-1] + g)
    t_ce_b = [Fraction(0)]
    for g in g_ce_b: t_ce_b.append(t_ce_b[-1] + g)
    assert len(t_ce_a) == 6 and len(t_ce_b) == 6
    assert can_pts(t_ce_a) != can_pts(t_ce_b) and pdiff(t_ce_a) == pdiff(t_ce_b)

    # 4e. Minimal n=4, d=7 well-separated delta-quantized Partial Digest collision (delta = 2)
    QA = (0, 2, 4, 7)
    QB = (0, 2, 5, 7)
    assert can_pts(QA) != can_pts(QB) and pdiff(QA) != pdiff(QB)
    assert all(QA[i + 1] - QA[i] >= 2 for i in range(3))
    assert all(QB[i + 1] - QB[i] >= 2 for i in range(3))
    assert tuple(d // 2 for d in pdiff(QA)) == tuple(d // 2 for d in pdiff(QB)) == (1, 1, 1, 2, 2, 3)
    print("  PASS: All Probe C polynomial, 2-color/3-color, delta-coalescent, and delta-quantized theorems verified!")


def check_5_discrete_lean_theorem_and_all_four_coalescence_modes():
    print("[Check 5] Verifying Lean Theorem 1 (unequal flanks) & Non-Monotonicity across all 4 Coalescence Modes...")
    rng = random.Random(1337)
    for _ in range(300):
        X = [rng.randint(0, 2) for _ in range(rng.randint(0, 5))]
        R = [rng.randint(0, 2) for _ in range(rng.randint(0, 4))]
        Y = [rng.randint(0, 2) for _ in range(rng.randint(2, 5))]
        Z = [rng.randint(0, 2) for _ in range(rng.randint(0, 5))]
        if Y == Y[::-1] or X == Z[::-1]:
            continue
        G1 = X + R + Y + R[::-1] + Z
        G2 = X + R + Y[::-1] + R[::-1] + Z
        assert G1 != G2 and G1 != G2[::-1]
        for k in range(len(R) + 2):
            def unoriented_k_multiset(s, kw):
                if kw == 0:
                    return Counter([()] * (len(s) + 1))
                return Counter(min(tuple(s[i:i + kw]), tuple(s[i:i + kw][::-1]))
                               for i in range(max(0, len(s) - kw + 1)))
            assert unoriented_k_multiset(G1, k) == unoriented_k_multiset(G2, k)

    # Verify strict downward drop W*(G, d2) < W*(G, d1) for d1 = 0 < d2 across ALL FOUR coalescence modes!
    # 1. Centroid: rawDownCoords (38 -> 30 at d: 0 -> 5)
    # 2. Left-Anchor: exact 1-color inverted repeat with internal micro-doublets shattered at d = 2!
    la_xs = [Fraction(x) for x in (0, 9, 19, 20, 30, 31, 41, 49, 57, 67, 77, 78, 88, 89, 99, 110)]
    c0, g0 = coalesce_raw_genome(la_xs, [1] * len(la_xs), Fraction(0), "left_anchor")
    c2, g2 = coalesce_raw_genome(la_xs, [1] * len(la_xs), Fraction(2), "left_anchor")
    w_la0, _ = algebraic_W_star(c0, g0)
    w_la2, _ = algebraic_W_star(c2, g2)
    assert w_la2 < w_la0, f"Expected Left-Anchor drop: {w_la0} -> {w_la2}"

    # 3. Gap-Deletion: Core-symmetrization deleting unpaired gap 2 inside core Y = (10, 2, 5, 10, 5, 10) at d = 3!
    gd_gaps = [9, 10, 10, 10, 2, 5, 10, 5, 10, 10, 10, 11]
    gd_xs = [Fraction(0)]
    for g in gd_gaps:
        gd_xs.append(gd_xs[-1] + g)
    c_gd0, g_gd0 = coalesce_raw_genome(gd_xs, [1] * len(gd_xs), Fraction(0), "gap_deletion")
    c_gd3, g_gd3 = coalesce_raw_genome(gd_xs, [1] * len(gd_xs), Fraction(3), "gap_deletion")
    w_gd0, _ = algebraic_W_star(c_gd0, g_gd0)
    w_gd3, _ = algebraic_W_star(c_gd3, g_gd3)
    assert w_gd3 < w_gd0, f"Expected Gap-Deletion drop: {w_gd0} -> {w_gd3}"

    # 4. Span-Aware Centroid: Core-symmetrization on rawDownCoords (cluster span 44 - 39 = 5 < 6!)
    sa_xs = [Fraction(x) for x in (0, 9, 19, 29, 39, 40, 44, 53, 63, 73, 84)]
    c_sa0, g_sa0 = coalesce_raw_genome(sa_xs, [1] * len(sa_xs), Fraction(0), "span_aware")
    c_sa6, g_sa6 = coalesce_raw_genome(sa_xs, [1] * len(sa_xs), Fraction(6), "span_aware")
    w_sa0, _ = algebraic_W_star(c_sa0, g_sa0)
    w_sa6, _ = algebraic_W_star(c_sa6, g_sa6)
    assert w_sa0 == Fraction(38) and w_sa6 == Fraction(30)
    print(f"  PASS: All 4 modes verified strict drop from delta=0 "
          f"(Centroid 38->30, Left-Anchor {w_la0}->{w_la2}, Gap-Del {w_gd0}->{w_gd3}, Span-Aware {w_sa0}->{w_sa6})!")


def main():
    print("=" * 78)
    print("INDEPENDENT ZERO-CODE-REUSE PYTHON FRACTION VERIFICATION SUITE")
    print("=" * 78)
    check_1_window_subbarcode_duality()
    check_2_probe_a_ukkonen_and_negative_evidence()
    check_3_probe_b_oscillation_and_lean_witnesses()
    check_4_probe_c_homometric_and_2color()
    check_5_discrete_lean_theorem_and_all_four_coalescence_modes()
    print("=" * 78)
    print("ALL VERIFICATION CHECKS PASSED (0 FAILURES).")
    print("=" * 78)


if __name__ == "__main__":
    main()
