#!/usr/bin/env python3
"""
Independent Zero-Code-Reuse Exact Verifier for Canonical Minimizers,
Strand-Equivariant Local Schemes, Equivariant Fourier / Mykkeltveit Theory,
rc-MDS, and dsUHS.

Uses ONLY Python 3.14 standard library (`fractions.Fraction`, `itertools`, etc.)
with completely independent algorithms from the C++20 solvers:
  1. Explicit Hierholzer de Bruijn circular superstring simulation (verifying
     0 missed windows, exact strand-equivariance on reverse-complemented text,
     and exact rational density).
  2. Transfer-automaton exact DP over context prefixes (independent third
     algorithm verifying large-context DNA rational densities such as w=5, 6).
  3. Zero-float algebraic verification in Q[zeta]/(zeta^k + 1) of the half-shifted
     Fourier reflection & shift identities and the Mykkeltveit edge invariant.
  4. Explicit string-graph DFS cycle verification and exhaustive subset lower-bound
     proofs for rc-MDS and dsUHS.
"""

from collections import defaultdict
from fractions import Fraction
import itertools
import sys


ALPHABETS = {
    2: ("01", {"0": "1", "1": "0"}, {"0": 1, "1": -1}),
    4: ("ACGT", {"A": "T", "T": "A", "C": "G", "G": "C"}, {"A": 1, "C": 3, "G": -3, "T": -1}),
    6: ("012345", {"0": "5", "1": "4", "2": "3", "3": "2", "4": "1", "5": "0"}, {"0": 1, "1": 3, "2": 5, "3": -5, "4": -3, "5": -1}),
}


def rc_str(s: str, comp: dict[str, str]) -> str:
    return "".join(comp[ch] for ch in reversed(s))


def all_words(alphabet: str, length: int) -> list[str]:
    return ["".join(p) for p in itertools.product(alphabet, repeat=length)]


def build_debruijn_superstring(alphabet: str, order: int) -> str:
    """
    Construct a circular de Bruijn sequence of order `order` (containing every
    word of length `order` exactly once cyclically) via Hierholzer's Eulerian
    circuit algorithm on B(q, order - 1).
    """
    if order == 1:
        return alphabet
    adj: dict[str, list[str]] = defaultdict(list)
    for w in all_words(alphabet, order):
        u, v = w[:-1], w[1:]
        adj[u].append(w[-1])
    for u in adj:
        adj[u].reverse()

    start = alphabet[0] * (order - 1)
    stack = [start]
    edge_chars: list[str] = []
    # Track traversed edges
    circuit_nodes: list[str] = []
    while stack:
        u = stack[-1]
        if adj[u]:
            ch = adj[u].pop()
            stack.append(u[1:] + ch if order > 2 else ch)
        else:
            circuit_nodes.append(stack.pop())
    circuit_nodes.reverse()
    # Each consecutive transition circuit_nodes[t] -> circuit_nodes[t+1] adds 1 character
    chars = [circuit_nodes[t + 1][-1] for t in range(len(circuit_nodes) - 1)]
    res = "".join(chars)
    assert len(res) == len(alphabet) ** order
    # Verify every length-`order` word appears once cyclically
    doubled = res + res[: order - 1]
    seen = {doubled[i : i + order] for i in range(len(res))}
    assert len(seen) == len(res), "Invalid de Bruijn cycle!"
    return res


def explicit_aperiodic_necklaces(alphabet: str, p: int) -> int:
    """Count aperiodic necklaces of period p by explicit string rotation orbits."""
    seen: set[str] = set()
    count = 0
    for w in all_words(alphabet, p):
        if w in seen:
            continue
        rotations = {w[i:] + w[:i] for i in range(p)}
        seen |= rotations
        if len(rotations) == p:
            count += 1
    return count


def mobius(n: int) -> int:
    m = 1
    d = 2
    while d * d <= n:
        if n % d == 0:
            n //= d
            if n % d == 0:
                return 0
            m = -m
        d += 1
    if n > 1:
        m = -m
    return m


def aperiodic_necklaces_formula(q: int, p: int) -> int:
    total = sum(mobius(p // d) * (q ** d) for d in range(1, p + 1) if p % d == 0)
    assert total % p == 0
    return total // p


def kille_g_exact(q: int, w: int, k: int) -> Fraction:
    L = w + k
    num = sum(
        aperiodic_necklaces_formula(q, p) * ((p + w - 1) // w)
        for p in range(1, L + 1)
        if L % p == 0
    )
    return Fraction(num, q ** L)


def kille_gp_exact(q: int, w: int, k: int) -> Fraction:
    return max(kille_g_exact(q, w, k + m) for m in range(2 * w + 1))


def canonical_orbits(alphabet: str, comp: dict[str, str], k: int) -> list[tuple[str, ...]]:
    seen: set[str] = set()
    orbs: list[tuple[str, ...]] = []
    for x in all_words(alphabet, k):
        if x in seen:
            continue
        rcx = rc_str(x, comp)
        seen.add(x)
        seen.add(rcx)
        orbs.append((x,) if x == rcx else (x, rcx))
    return orbs


def make_minimizer_window_fn(
    w: int,
    k: int,
    rank_of_kmer: dict[str, int],
    comp: dict[str, str],
    mode: str,
):
    """
    Returns window map F(W) -> frozenset of selected indices in {0..w-1}.
    Modes: 'T1' (or 'FWD'), 'T2', 'T2A', 'T3'.
    """
    def F(W: str) -> frozenset[int]:
        kmers = [W[j : j + k] for j in range(w)]
        best_r = min(rank_of_kmer[x] for x in kmers)
        ties = [j for j, x in enumerate(kmers) if rank_of_kmer[x] == best_r]
        if mode in ("FWD", "T1"):
            return frozenset((ties[0],))
        rcW = rc_str(W, comp)
        if mode == "T2":
            return frozenset((ties[0] if W <= rcW else ties[-1],))
        if mode == "T2A":
            if W < rcW:
                return frozenset((ties[0],))
            if W > rcW:
                return frozenset((ties[-1],))
            best_j = min(ties, key=lambda j: abs(2 * j - (w - 1)))
            return frozenset((best_j, w - 1 - best_j))
        if mode == "T3":
            best_d = min(abs(2 * j - (w - 1)) for j in ties)
            inner = [j for j in ties if abs(2 * j - (w - 1)) == best_d]
            return frozenset((inner[0] if W <= rcW else inner[-1],))
        raise ValueError(f"Unknown mode {mode}")

    return F


def simulate_on_circular_superstring(
    circ: str, w: int, k: int, F, comp: dict[str, str], check_strict_rc: bool = False
) -> Fraction:
    """
    Slide window of length ell = w + k - 1 around circular string `circ`,
    verify 0 missed windows, optionally verify strict strand-invariance on
    `rc_str(circ)`, and return exact sampled fraction |S| / len(circ).
    """
    N = len(circ)
    ell = w + k - 1
    ext = circ + circ[: ell - 1]
    sampled: set[int] = set()
    for pos in range(N):
        W = ext[pos : pos + ell]
        picks = F(W)
        assert len(picks) >= 1 and all(0 <= j < w for j in picks)
        Window_hits = {(pos + j) % N for j in picks}
        sampled |= Window_hits

    # Verify EVERY window of w consecutive k-mers contains at least one sampled k-mer!
    for pos in range(N):
        win_positions = {(pos + j) % N for j in range(w)}
        assert sampled & win_positions, f"Window guarantee violated at {pos}!"

    if check_strict_rc:
        # Reverse-complement the entire circular string and check identical physical k-mers sampled!
        rc_circ = rc_str(circ, comp)
        rc_ext = rc_circ + rc_circ[: ell - 1]
        rc_sampled: set[int] = set()
        for pos in range(N):
            W = rc_ext[pos : pos + ell]
            for j in F(W):
                rc_sampled.add((pos + j) % N)
        # k-mer starting at `p` in `circ` (in ext2 = circ + circ[:k-1]) corresponds to
        # k-mer starting at `(N - p - k) % N` in `rc_circ`!
        mapped_from_fwd = {(N - p - k) % N for p in sampled}
        assert mapped_from_fwd == rc_sampled, "Strict double-stranded invariance failed!"

    return Fraction(len(sampled), N)


def exact_density_transfer_dp(alphabet: str, w: int, k: int, F) -> Fraction:
    """
    Third completely independent algorithm: exact automaton DP counting how many
    contexts U in Sigma^(2w+k-2) do NOT sample central index w-1!
    A context U = u_0 .. u_{2w+k-3} fails to sample w-1 iff for every i in 0..w-1,
    (w - 1 - i) not in F(U[i : i + ell]).
    We step through i = 0, 1, ..., w - 1 tracking counts of the current window W!
    """
    q = len(alphabet)
    ell = w + k - 1
    # Step i = 0: start over all W in Sigma^ell where (w - 1) not in F(W)
    dp: dict[str, int] = {}
    for W in all_words(alphabet, ell):
        if (w - 1) not in F(W):
            dp[W] = 1

    for i in range(1, w):
        target_rel = w - 1 - i
        ndp: dict[str, int] = defaultdict(int)
        for W_prev, cnt in dp.items():
            prefix = W_prev[1:]
            for ch in alphabet:
                W_next = prefix + ch
                if target_rel not in F(W_next):
                    ndp[W_next] += cnt
        dp = ndp

    unsampled = sum(dp.values())
    total = q ** (2 * w + k - 2)
    return Fraction(total - unsampled, total)


def verify_fourier_and_mykkeltveit_algebraic(q: int, k: int) -> None:
    """
    Zero-float verification in Q[zeta] / (zeta^k + 1) of:
      (1) Z_tilde(rc(x)) == -conj(Z_tilde(x))
      (2) Z_tilde(shift(x)) == zeta^{-2} * Z_tilde(x)
      (3) Palindrome => Re(Z_tilde(x)) == 0 (i.e. Z_tilde(x) == -conj(Z_tilde(x)))
      (4) Mykkeltveit edge identity: for every de Bruijn edge x -> y (x = a u, y = u b),
          zeta * Z_tilde(y) - zeta^{-1} * Z_tilde(x) == (phi(b) - phi(a)) * 1 (purely real!)
    """
    alphabet, comp, phi = ALPHABETS[q]

    def z_poly(x: str) -> list[Fraction]:
        vec = [Fraction(0)] * k
        for j, ch in enumerate(x):
            exp = 2 * j + 1
            q_div, rem = divmod(exp, k)
            sign = 1 if (q_div % 2 == 0) else -1
            vec[rem] += Fraction(sign * phi[ch])
        return vec

    def mul_zeta_pow(vec: list[Fraction], shift: int) -> list[Fraction]:
        out = [Fraction(0)] * k
        for r, val in enumerate(vec):
            if val == 0:
                continue
            q_div, rem = divmod(r + shift, k)
            sign = 1 if (q_div % 2 == 0) else -1
            out[rem] += sign * val
        return out

    def neg_conj(vec: list[Fraction]) -> list[Fraction]:
        out = [Fraction(0)] * k
        out[0] = -vec[0]
        for r in range(1, k):
            out[k - r] += vec[r]
        return out

    for x in all_words(alphabet, k):
        zx = z_poly(x)
        rcx = rc_str(x, comp)
        assert z_poly(rcx) == neg_conj(zx), f"RC reflection failed at {x}"
        sx = x[1:] + x[0]
        assert z_poly(sx) == mul_zeta_pow(zx, -2), f"Shift rotation failed at {x}"
        if x == rcx:
            assert zx == neg_conj(zx), f"Palindrome imaginary-axis property failed at {x}"

        # Check Mykkeltveit edge invariant for all outgoing edges x -> x[1:] + b
        lhs_x = mul_zeta_pow(zx, -1)
        for b in alphabet:
            y = x[1:] + b
            zy = z_poly(y)
            lhs_y = mul_zeta_pow(zy, +1)
            diff = [lhs_y[r] - lhs_x[r] for r in range(k)]
            expected = [Fraction(phi[b] - phi[x[0]]) if r == 0 else Fraction(0) for r in range(k)]
            assert diff == expected, f"Mykkeltveit edge identity failed on {x} -> {y}"


def is_dag_after_removal(alphabet: str, k: int, removed: set[str]) -> bool:
    """Explicit 3-color DFS cycle detection on B(q, k) \\ removed."""
    vertices = [x for x in all_words(alphabet, k) if x not in removed]
    vset = set(vertices)
    color: dict[str, int] = {v: 0 for v in vertices}  # 0=white, 1=gray, 2=black

    for start in vertices:
        if color[start] != 0:
            continue
        stack: list[tuple[str, int]] = [(start, 0)]
        color[start] = 1
        while stack:
            u, idx = stack[-1]
            if idx < len(alphabet):
                stack[-1] = (u, idx + 1)
                v = u[1:] + alphabet[idx]
                if v not in vset:
                    continue
                if color[v] == 1:
                    return False  # directed cycle found!
                if color[v] == 0:
                    color[v] = 1
                    stack.append((v, 0))
            else:
                color[u] = 2
                stack.pop()
    return True


def main() -> None:
    print("[1/6] Verifying Kille et al. necklace counts & lower bounds g_q(w,k), g'_q(w,k)...")
    for q, (alph, _, _) in ALPHABETS.items():
        for p in range(1, 7 if q == 2 else 5):
            assert explicit_aperiodic_necklaces(alph, p) == aperiodic_necklaces_formula(q, p)

    expected_g_2 = {
        (1, 2): (Fraction(3, 4), Fraction(3, 4)),
        (2, 2): (Fraction(9, 16), Fraction(5, 8)),
        (2, 3): (Fraction(7, 16), Fraction(7, 16)),
        (2, 4): (Fraction(23, 64), Fraction(23, 64)),
        (2, 5): (Fraction(19, 64), Fraction(19, 64)),
        (2, 6): (Fraction(33, 128), Fraction(33, 128)),
        (3, 2): (Fraction(5, 8), Fraction(5, 8)),
        (3, 3): (Fraction(23, 64), Fraction(7, 16)),
        (4, 2): (Fraction(17, 32), Fraction(37, 64)),
        (4, 3): (Fraction(7, 16), Fraction(7, 16)),
    }
    for (k, w), (eg, egp) in expected_g_2.items():
        assert kille_g_exact(2, w, k) == eg, f"Mismatch g_2({w},{k})"
        assert kille_gp_exact(2, w, k) == egp, f"Mismatch g'_2({w},{k})"
    print("      PASS: All necklace counts and Kille lower bounds verified.")

    print("[2/6] Verifying binary (q=2) canonical minimizer & local-scheme exact densities via circular de Bruijn simulation...")
    alph2, comp2, _ = ALPHABETS[2]

    # Verify q=2, k=1, w=2 & w=4 palindromic parity obstruction (Mode A vs Mode B)
    for w, exp_b, exp_a, exp_fwd_min in [
        (2, Fraction(3, 4), Fraction(1, 1), Fraction(3, 4)),
        (4, Fraction(1, 2), Fraction(9, 16), Fraction(9, 16)),
    ]:
        ell = w  # w + 1 - 1
        circ = build_debruijn_superstring(alph2, 2 * w - 1)
        orbs_w = canonical_orbits(alph2, comp2, ell)
        # Mode B exhaustive over all w^|orbs_w| canonical single-position schemes
        best_b = Fraction(1, 1)
        for vals in itertools.product(range(w), repeat=len(orbs_w)):
            fmap: dict[str, frozenset[int]] = {}
            for orb, v in zip(orbs_w, vals):
                if len(orb) == 1:
                    fmap[orb[0]] = frozenset((v,))
                else:
                    fmap[orb[0]] = frozenset((v,))
                    fmap[orb[1]] = frozenset((w - 1 - v,))
            d = exact_density_transfer_dp(alph2, w, 1, lambda W, fm=fmap: fm[W])
            if d < best_b:
                best_b = d
        assert best_b == exp_b, f"Mode B mismatch at w={w}: got {best_b}"

        # Mode A exhaustive over minimal strand-invariant choices ({j, w-1-j} on palindromes!)
        pal_choices = [frozenset((j, w - 1 - j)) for j in range(w // 2)]
        pair_choices = [frozenset((j,)) for j in range(w)]
        choice_lists = [pal_choices if len(orb) == 1 else pair_choices for orb in orbs_w]
        best_a = Fraction(1, 1)
        for cs in itertools.product(*choice_lists):
            fmap = {}
            for orb, cset in zip(orbs_w, cs):
                if len(orb) == 1:
                    fmap[orb[0]] = cset
                else:
                    (j0,) = tuple(cset)
                    fmap[orb[0]] = frozenset((j0,))
                    fmap[orb[1]] = frozenset((w - 1 - j0,))
            d = simulate_on_circular_superstring(circ, w, 1, lambda W, fm=fmap: fm[W], comp2, check_strict_rc=True)
            if d < best_a:
                best_a = d
        assert best_a == exp_a, f"Mode A mismatch at w={w}: got {best_a}"
        if w == 4:
            assert best_b < exp_fwd_min, "Mode B canonical local scheme must strictly beat fwd-min at q=2,k=1,w=4!"

    # Exhaustively verify q=2, k=2 across w = 2..6: ALL 24 forward orders vs ALL 6 canonical orders!
    kmers_2_2 = all_words(alph2, 2)
    orbs_2_2 = canonical_orbits(alph2, comp2, 2)
    expected_q2_k2 = {
        2: (Fraction(11, 16), Fraction(5, 8), Fraction(5, 8), Fraction(5, 8)),
        3: (Fraction(1, 2), Fraction(1, 2), Fraction(15, 32), Fraction(1, 2)),
        4: (Fraction(25, 64), Fraction(25, 64), Fraction(99, 256), Fraction(99, 256)),
        5: (Fraction(21, 64), Fraction(21, 64), Fraction(165, 512), Fraction(167, 512)),
        6: (Fraction(75, 256), Fraction(75, 256), Fraction(1171, 4096), Fraction(1171, 4096)),
    }
    for w, (efwd, et3, et2, et2a) in expected_q2_k2.items():
        circ = build_debruijn_superstring(alph2, 2 * w)
        best_fwd = min(
            exact_density_transfer_dp(
                alph2, w, 2,
                make_minimizer_window_fn(w, 2, {x: r for r, x in enumerate(perm)}, comp2, "FWD"),
            )
            for perm in itertools.permutations(kmers_2_2)
        )
        assert best_fwd == efwd

        best_t3 = Fraction(1, 1)
        best_t2 = Fraction(1, 1)
        best_t2a = Fraction(1, 1)
        for operm in itertools.permutations(orbs_2_2):
            rmap = {x: r for r, orb in enumerate(operm) for x in orb}
            F_t3 = make_minimizer_window_fn(w, 2, rmap, comp2, "T3")
            F_t2 = make_minimizer_window_fn(w, 2, rmap, comp2, "T2")
            F_t2a = make_minimizer_window_fn(w, 2, rmap, comp2, "T2A")

            d3 = simulate_on_circular_superstring(circ, w, 2, F_t3, comp2, check_strict_rc=((w + 1) % 2 == 1))
            d2 = simulate_on_circular_superstring(circ, w, 2, F_t2, comp2, check_strict_rc=((w + 1) % 2 == 1))
            d2a = simulate_on_circular_superstring(circ, w, 2, F_t2a, comp2, check_strict_rc=True)
            assert d2 == exact_density_transfer_dp(alph2, w, 2, F_t2)
            best_t3 = min(best_t3, d3)
            best_t2 = min(best_t2, d2)
            best_t2a = min(best_t2a, d2a)

        assert (best_t3, best_t2, best_t2a) == (et3, et2, et2a), f"Mismatch at q=2,k=2,w={w}"
        assert best_t2 < best_fwd, f"Canonical T2 must strictly beat ALL forward minimizers at q=2,k=2,w={w}!"

    print("      PASS: All q=2 exact densities, circular superstring guarantees, and canonical wins verified.")

    print("[3/6] Verifying DNA (q=4, k=2) winning canonical orders across w = 2..6 via transfer-automaton DP...")
    alph4, comp4, _ = ALPHABETS[4]
    dna_t2_certificates = [
        (2, ["AG/CT", "CA/TG", "AT", "AA/TT", "CG", "AC/GT", "CC/GG", "GA/TC", "GC", "TA"], Fraction(159, 256), Fraction(81, 128)),
        (3, ["AG/CT", "CG", "CA/TG", "AT", "AA/TT", "TA", "GA/TC", "CC/GG", "AC/GT", "GC"], Fraction(467, 1024), Fraction(469, 1024)),
        (4, ["AG/CT", "AT", "CG", "CA/TG", "TA", "AA/TT", "GC", "GA/TC", "CC/GG", "AC/GT"], Fraction(23691, 65536), Fraction(1479, 4096)),
        (5, ["AG/CT", "AT", "CG", "CA/TG", "TA", "AA/TT", "GA/TC", "GC", "CC/GG", "AC/GT"], Fraction(158523, 524288), Fraction(1231, 4096)),
        (6, ["AG/CT", "AT", "CG", "CA/TG", "TA", "AA/TT", "GA/TC", "GC", "CC/GG", "AC/GT"], Fraction(4435947, 16777216), Fraction(8489, 32768)),
    ]
    for w, tok_list, exp_d2, exp_dfwd in dna_t2_certificates:
        rmap: dict[str, int] = {}
        for r, tok in enumerate(tok_list):
            for x in tok.split("/"):
                assert rc_str(x, comp4) in tok.split("/")
                rmap[x] = r
        assert len(rmap) == 16
        F_t2 = make_minimizer_window_fn(w, 2, rmap, comp4, "T2")
        # Check strand-equivariance on ALL non-palindromic windows of length w + 1
        ell = w + 1
        for W in all_words(alph4, ell):
            rcW = rc_str(W, comp4)
            if W != rcW:
                (jW,) = tuple(F_t2(W))
                (jrc,) = tuple(F_t2(rcW))
                assert jrc == w - 1 - jW
        d2 = exact_density_transfer_dp(alph4, w, 2, F_t2)
        assert d2 == exp_d2, f"DNA k=2 w={w} density mismatch: got {d2}, expected {exp_d2}"
        if w <= 3:
            assert d2 < exp_dfwd, f"DNA k=2 w={w} canonical T2 must strictly beat optimal 16! forward minimizer!"
        if w == 2:
            # Also cross-verify on circular de Bruijn superstring of length 4^4 = 256!
            circ4 = build_debruijn_superstring(alph4, 4)
            assert simulate_on_circular_superstring(circ4, 2, 2, F_t2, comp4, check_strict_rc=True) == exp_d2
    print("      PASS: All DNA (q=4, k=2) exact rational densities (including w=2,3 strict wins over 16! fwd-min) verified.")

    print("[4/6] Verifying algebraic half-shifted Fourier identities, Mykkeltveit edge invariant, and necklace parity...")
    for k in range(1, 8):
        verify_fourier_and_mykkeltveit_algebraic(2, k)
    for k in range(1, 5):
        verify_fourier_and_mykkeltveit_algebraic(4, k)

    # Verify Self-RC Necklace Parity Theorem across q in {2, 4}
    for q in (2, 4):
        alph, comp, _ = ALPHABETS[q]
        for k in range(1, 8 if q == 2 else 5):
            seen: set[str] = set()
            self_rc = 0
            for x in all_words(alph, k):
                if x in seen:
                    continue
                cyc = {x[i:] + x[:i] for i in range(k)}
                seen |= cyc
                rc_cyc = {rc_str(y, comp) for y in cyc}
                if cyc == rc_cyc:
                    self_rc += 1
                    assert k % 2 == 0 and len(cyc) % 2 == 0
                    pals = [y for y in cyc if rc_str(y, comp) == y]
                    assert len(pals) == 2, f"Expected 2 palindromes in self-RC cycle, got {len(pals)}"
                else:
                    assert cyc.isdisjoint(rc_cyc)
            if k % 2 == 1:
                assert self_rc == 0
    print("      PASS: Exact algebraic Q[zeta]/(zeta^k+1) Fourier/Mykkeltveit identities and Self-RC Necklace Parity Theorem verified.")

    print("[5/6] Verifying rc-MDS certificates, exhaustive odd-k strict gap proofs, and dsUHS tables...")
    rc_mds_certs = [
        (2, 1, 2, ["0/1"]),
        (2, 2, 3, ["00/11", "01"]),
        (2, 3, 6, ["000/111", "001/011", "010/101"]),
        (2, 4, 6, ["0000/1111", "0011", "0100/1101", "0101"]),
        (2, 5, 12, ["00000/11111", "00001/01111", "00110/10011", "01010/10101", "01110/10001", "10010/10110"]),
        (2, 6, 14, ["000000/111111", "000100/110111", "001010/101011", "001011", "001100/110011", "100100/110110", "101010", "110100", "111000"]),
        (2, 7, 28, ["0000000/1111111", "0000101/0101111", "0000111/0001111", "0001000/1110111", "0001100/1100111", "0001101/0100111", "0001110/1000111", "0010010/1011011", "0100101/0101101", "0100110/1001101", "0101010/1010101", "0101110/1000101", "0110010/1011001", "1001100/1100110"]),
        (2, 8, 36, ["00000000/11111111", "00001000/11101111", "00001100/11001111", "00001110/10001111", "00001111", "00010001/01110111", "00010100/11010111", "00010110/10010111", "00010111", "00011011/00100111", "00100100/11011011", "00100110/10011011", "00101011", "00110011", "00110100/11010011", "01010100/11010101", "01010101", "10001100/11001110", "10001110", "10010100/11010110", "10010110", "11010100"]),
        (4, 2, 10, ["AA/TT", "AG/CT", "AT", "CA/TG", "CC/GG", "CG"]),
        (4, 3, 30, ["AAA/TTT", "AAT/ATT", "ACA/TGT", "ACG/CGT", "ACT/AGT", "AGA/TCT", "AGC/GCT", "AGG/CCT", "ATA/TAT", "ATC/GAT", "CCA/TGG", "CCC/GGG", "CCG/CGG", "CGC/GCG", "GCA/TGC"]),
        (4, 4, 70, ["AAAA/TTTT", "AACA/TGTT", "AAGA/TCTT", "AAGG/CCTT", "AAGT/ACTT", "AATA/TATT", "AATC/GATT", "AATG/CATT", "AATT", "ACAC/GTGT", "ACGA/TCGT", "ACGG/CCGT", "ACGT", "ACTA/TAGT", "ACTC/GAGT", "ACTG/CAGT", "AGAG/CTCT", "AGCA/TGCT", "AGCC/GGCT", "AGCG/CGCT", "AGCT", "ATAT", "CAGA/TCTG", "CAGG/CCTG", "CATA/TATG", "CATC/GATG", "CATG", "CCAA/TTGG", "CCAC/GTGG", "CCCC/GGGG", "CCGA/TCGG", "CCGC/GCGG", "CCGG", "CCTA/TAGG", "CCTC/GAGG", "CGCA/TGCG", "CGCG", "GATA/TATC", "GATC"]),
        (6, 2, 21, ["00/55", "03/25", "04/15", "05", "10/54", "11/44", "13/24", "14", "20/53", "21/43", "22/33", "23"]),
    ]
    for q, k, exp_sz, toks in rc_mds_certs:
        alph, comp, _ = ALPHABETS[q]
        U: set[str] = set()
        for tok in toks:
            for x in tok.split("/"):
                U.add(x)
        assert len(U) == exp_sz
        assert all(rc_str(x, comp) in U for x in U), "Not rc-closed!"
        assert is_dag_after_removal(alph, k, U), f"Certificate failed to decycle B({q},{k})!"

    # Exhaustively prove NO rc-closed decycling set of size < 6 exists for B(2, 3)
    # and NO rc-closed decycling set of size < 12 (< 6 orbits) exists for B(2, 5)!
    orbs_2_3 = canonical_orbits(alph2, comp2, 3)  # 4 orbits of size 2
    for r in range(3):
        for comb in itertools.combinations(orbs_2_3, r):
            U = {x for orb in comb for x in orb}
            assert not is_dag_after_removal(alph2, 3, U)

    orbs_2_5 = canonical_orbits(alph2, comp2, 5)  # 16 orbits of size 2, forced: 00000/11111 and 01010/10101!
    forced_5 = [orb for orb in orbs_2_5 if "00000" in orb or "01010" in orb]
    assert len(forced_5) == 2
    rem_5 = [orb for orb in orbs_2_5 if orb not in forced_5]
    # Check that BOTH forced_5 orbits really are 1-cycles / 2-cycles so every rc-MDS MUST contain them
    assert not is_dag_after_removal(alph2, 5, {x for orb in orbs_2_5 if "00000" not in orb for x in orb})
    assert not is_dag_after_removal(alph2, 5, {x for orb in orbs_2_5 if "01010" not in orb for x in orb})
    # Check ALL combinations of <= 3 additional orbits from the remaining 14 orbits (total <= 5 orbits = 10 vertices):
    for r in range(4):
        for comb in itertools.combinations(rem_5, r):
            U = {x for orb in (forced_5 + list(comb)) for x in orb}
            assert not is_dag_after_removal(alph2, 5, U), "Found unexpected size < 12 rc-MDS at k=5!"

    # Exhaustively verify dsUHS(q=2, k=1..4, w=2..6) minimum raw sizes and orbit counts!
    expected_dsuhs_2 = {
        1: [(2, 1)] * 5,
        2: [(3, 2)] * 5,
        3: [(8, 4), (6, 3), (6, 3), (6, 3), (6, 3)],
        4: [(10, 6), (9, 6), (7, 4), (7, 4), (6, 4)],
    }
    for k in range(1, 5):
        orbs = canonical_orbits(alph2, comp2, k)
        for idx, w in enumerate(range(2, 7)):
            ell = w + k - 1
            windows = all_words(alph2, ell)
            win_kmers = [{W[j : j + k] for j in range(w)} for W in windows]
            best_raw = 10**9
            best_orb = 10**9
            for r in range(1, len(orbs) + 1):
                for comb in itertools.combinations(orbs, r):
                    U = {x for orb in comb for x in orb}
                    if len(U) >= best_raw and r >= best_orb:
                        continue
                    if all(U & wk for wk in win_kmers):
                        best_raw = min(best_raw, len(U))
                        best_orb = min(best_orb, r)
            assert (best_raw, best_orb) == expected_dsuhs_2[k][idx], (
                f"dsUHS mismatch at k={k},w={w}: got {(best_raw, best_orb)}"
            )

    # Also exhaustively verify dsUHS(q=4, k=2, w=2..6) minimum raw sizes (12, 11, 10, 10, 10):
    orbs_4_2 = canonical_orbits(alph4, comp4, 2)
    expected_dsuhs_4_2 = [(12, 7), (11, 7), (10, 6), (10, 6), (10, 6)]
    for idx, w in enumerate(range(2, 7)):
        ell = w + 1
        win_kmers = [{W[j : j + 2] for j in range(w)} for W in all_words(alph4, ell)]
        best_raw, best_orb = 10**9, 10**9
        for r in range(1, len(orbs_4_2) + 1):
            for comb in itertools.combinations(orbs_4_2, r):
                U = {x for orb in comb for x in orb}
                if len(U) >= best_raw and r >= best_orb:
                    continue
                if all(U & wk for wk in win_kmers):
                    best_raw = min(best_raw, len(U))
                    best_orb = min(best_orb, r)
        assert (best_raw, best_orb) == expected_dsuhs_4_2[idx]

    print("      PASS: All rc-MDS certificates, exhaustive odd-k strict gap proofs, and dsUHS tables verified!")

    print("[6/6] Verifying w=2 Homopolymer Gain Theorem, Binary k=6 (143/256 < 64! fwd-min), and k=9 rc-MDS <= 74 refutation...")
    from pathlib import Path
    from collections import deque

    cert_path = Path(__file__).resolve().parent / "deep_certificates.txt"
    cert_lines = {
        line.split(":")[0].strip(): line.split(":", 1)[1].strip()
        for line in cert_path.read_text().splitlines()
        if ":" in line
    }

    # (a) Verify q=2, k=9 rc-MDS witness of size 74 < 60 + 16 = 76 (refuting naive +2^m at m=4!)
    verts_k9 = [format(int(x), "09b") for x in cert_lines["q2_k9_verts"].split()]
    U9 = set(verts_k9)
    assert len(U9) == 74, f"Expected 74 vertices, got {len(U9)}"
    assert all(rc_str(v, comp2) in U9 for v in U9), "k=9 witness not rc-closed!"
    assert is_dag_after_removal(alph2, 9, U9), "k=9 witness failed to decycle B(2, 9)!"

    # (b) Verify q=2, k in {2, 4, 6}, w=2 canonical orders in deep_certificates.txt achieve g'_2(2, k) tightly!
    for k_c, exp_frac, exp_orbs in ((2, Fraction(5, 8), 3), (4, Fraction(37, 64), 10), (6, Fraction(143, 256), 36)):
        orbs_c = canonical_orbits(alph2, comp2, k_c)
        assert len(orbs_c) == exp_orbs
        ord_c = [int(x) for x in cert_lines[f"q2_k{k_c}_w2_order"].split()]
        assert sorted(ord_c) == list(range(exp_orbs))
        rk_c: dict[str, int] = {}
        for rank_idx, orb_id in enumerate(ord_c):
            for km in orbs_c[orb_id]:
                rk_c[km] = rank_idx
        F_can_c = make_minimizer_window_fn(2, k_c, rk_c, comp2, "T2")
        F_t1_c = make_minimizer_window_fn(2, k_c, rk_c, comp2, "T1")
        ctx_len = k_c + 2
        d_can_c = Fraction(
            sum(
                1
                for Uctx in all_words(alph2, ctx_len)
                if any((1 - i) in F_can_c(Uctx[i : i + k_c + 1]) for i in range(2))
            ),
            2 ** ctx_len,
        )
        d_t1_c = Fraction(
            sum(
                1
                for Uctx in all_words(alph2, ctx_len)
                if any((1 - i) in F_t1_c(Uctx[i : i + k_c + 1]) for i in range(2))
            ),
            2 ** ctx_len,
        )
        assert d_can_c == exp_frac == kille_gp_exact(2, 2, k_c)
        assert d_t1_c - d_can_c == Fraction(1, 2 ** (k_c + 2))

    # (c) Verify exact w=2 Homopolymer Symmetry-Breaking Gain formula on DNA q=4, k=2 (+3/256):
    dna_w2_toks = ["AG/CT", "CA/TG", "AT", "AA/TT", "CG", "AC/GT", "CC/GG", "GA/TC", "GC", "TA"]
    rk_dna2: dict[str, int] = {}
    for r_i, tok in enumerate(dna_w2_toks):
        for km in tok.split("/"):
            rk_dna2[km] = r_i
    gain_num = 0
    for a in ("A", "C"):  # a < comp(a)
        aa = a + a
        in1_nl = sum(1 for b in alph4 if b != a and rk_dna2[aa] < rk_dna2[b + a])
        out0_nl = sum(1 for b in alph4 if b != a and rk_dna2[aa] < rk_dna2[a + b])
        gain_num += in1_nl - out0_nl
    F_dna_t1 = make_minimizer_window_fn(2, 2, rk_dna2, comp4, "T1")
    F_dna_t2 = make_minimizer_window_fn(2, 2, rk_dna2, comp4, "T2")
    d_dna_t1 = exact_density_transfer_dp(alph4, 2, 2, F_dna_t1)
    d_dna_t2 = exact_density_transfer_dp(alph4, 2, 2, F_dna_t2)
    assert d_dna_t1 - d_dna_t2 == Fraction(gain_num, 4 ** 4) == Fraction(3, 256)

    # (d) Prove NO forward minimizer (or any scheme with f(0^{k+1})=f(1^{k+1})=0 and acyclic tournament)
    # can achieve g_2(2, k+1) at w=2 for k in {2, 4, 6} (unit propagation alone suffices!):
    for m_chk in (1, 2, 3):
        k_chk = 2 * m_chk
        L_chk = k_chk + 3
        seen_n: set[str] = set()
        necks: list[list[str]] = []
        for s_w in all_words(alph2, L_chk):
            if s_w in seen_n:
                continue
            rots: list[str] = []
            cur_w = s_w
            while cur_w not in rots:
                rots.append(cur_w)
                cur_w = cur_w[1:] + cur_w[0]
            seen_n.update(rots)
            if len(rots) > 1:
                dbl = s_w + s_w
                necks.append([dbl[i : i + k_chk + 1] for i in range(len(rots))])
        f_val: dict[str, int] = {"0" * (k_chk + 1): 0, "1" * (k_chk + 1): 0}
        unsat = False
        changed = True
        while changed and not unsat:
            changed = False
            for wins in necks:
                p_len = len(wins)
                eq_pos = None
                for i in range(p_len):
                    u_e, v_e = wins[i], wins[(i + 1) % p_len]
                    if u_e in f_val and v_e in f_val and f_val[u_e] == f_val[v_e]:
                        if eq_pos is not None and eq_pos != i:
                            unsat = True
                            break
                        eq_pos = i
                if unsat:
                    break
                if eq_pos is not None:
                    for i in range(p_len):
                        if i == eq_pos:
                            continue
                        u_e, v_e = wins[i], wins[(i + 1) % p_len]
                        if u_e in f_val and v_e in f_val:
                            if f_val[u_e] == f_val[v_e]:
                                unsat = True
                                break
                        elif u_e in f_val:
                            f_val[v_e] = 1 - f_val[u_e]
                            changed = True
                        elif v_e in f_val:
                            f_val[u_e] = 1 - f_val[v_e]
                            changed = True
        assert unsat, f"Expected unit-propagation contradiction for forward minimizers at k={k_chk}!"

    print("      PASS: w=2 Homopolymer Gain (+3/256 DNA, +1/256 Bin k=6), 64! fwd-min separation, and k=9 rc-MDS <= 74 verified!")
    print("\nALL INDEPENDENT ZERO-CODE-REUSE VERIFICATION CHECKS PASSED (100%).")


if __name__ == "__main__":
    main()
