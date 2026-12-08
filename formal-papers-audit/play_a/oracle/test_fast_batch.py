"""Exact differential tests (zero floats) for Play A fast batch:
- A2-1: ExpectedOrder / OrderClassification (26 sporadic + 17 Lie-type formulas)
- A2-4: BiluHanrotVoutier (sporadic tables & defective predicates for k=5..30)
- A2-5: koutschanKauersZeilberger_qTSPP (exact Z[X] polynomial check for n=0..4)
"""
from math import gcd, isqrt
from fractions import Fraction
import itertools

# ============================================================================
# 1. A2-1: ExpectedOrder (26 Sporadic + 17 Lie-type families)
# ============================================================================

SPORADIC_LEAN = {
    "M11": 2**4 * 3**2 * 5 * 11,
    "M12": 2**6 * 3**3 * 5 * 11,
    "M22": 2**7 * 3**2 * 5 * 7 * 11,
    "M23": 2**7 * 3**2 * 5 * 7 * 11 * 23,
    "M24": 2**10 * 3**3 * 5 * 7 * 11 * 23,
    "J1": 2**3 * 3 * 5 * 7 * 11 * 19,
    "J2": 2**7 * 3**3 * 5**2 * 7,
    "J3": 2**7 * 3**5 * 5 * 17 * 19,
    "J4": 2**21 * 3**3 * 5 * 7 * 11**3 * 23 * 29 * 31 * 37 * 43,
    "HS": 2**9 * 3**2 * 5**3 * 7 * 11,
    "McL": 2**7 * 3**6 * 5**3 * 7 * 11,
    "He": 2**10 * 3**3 * 5**2 * 7**3 * 17,
    "Ru": 2**14 * 3**3 * 5**3 * 7 * 13 * 29,
    "Suz": 2**13 * 3**7 * 5**2 * 7 * 11 * 13,
    "ONan": 2**9 * 3**4 * 5 * 7**3 * 11 * 19 * 31,
    "Co1": 2**21 * 3**9 * 5**4 * 7**2 * 11 * 13 * 23,
    "Co2": 2**18 * 3**6 * 5**3 * 7 * 11 * 23,
    "Co3": 2**10 * 3**7 * 5**3 * 7 * 11 * 23,
    "Fi22": 2**17 * 3**9 * 5**2 * 7 * 11 * 13,
    "Fi23": 2**18 * 3**13 * 5**2 * 7 * 11 * 13 * 17 * 23,
    "Fi24Prime": 2**21 * 3**16 * 5**2 * 7**3 * 11 * 13 * 17 * 23 * 29,
    "HN": 2**14 * 3**6 * 5**6 * 7 * 11 * 19,
    "Ly": 2**8 * 3**7 * 5**6 * 7 * 11 * 31 * 37 * 67,
    "Th": 2**15 * 3**10 * 5**3 * 7**2 * 13 * 19 * 31,
    "B": 2**41 * 3**13 * 5**6 * 7**2 * 11 * 13 * 17 * 19 * 23 * 31 * 47,
    "M": 2**46 * 3**20 * 5**9 * 7**6 * 11**2 * 13**3 * 17 * 19 * 23 * 29 * 31 * 41 * 47 * 59 * 71,
}

# Standard decimal orders from ATLAS / Wilson Table 1.2
SPORADIC_ATLAS = {
    "M11": 7920,
    "M12": 95040,
    "M22": 443520,
    "M23": 10200960,
    "M24": 244823040,
    "J1": 175560,
    "J2": 604800,
    "J3": 50232960,
    "J4": 86775571046077562880,
    "HS": 44352000,
    "McL": 898128000,
    "He": 4030387200,
    "Ru": 145926144000,
    "Suz": 448345497600,
    "ONan": 460815505920,
    "Co1": 4157776806543360000,
    "Co2": 42305421312000,
    "Co3": 495766656000,
    "Fi22": 64561751654400,
    "Fi23": 4089470473293004800,
    "Fi24Prime": 1255205709190661721292800,
    "HN": 273030912000000,
    "Ly": 51765179004000000,
    "Th": 90745943887872000,
    "B": 4154781481226426191177580544000000,
    "M": 808017424794512875886459904961710757005754368000000000,
}

assert len(SPORADIC_LEAN) == 26
for k in SPORADIC_LEAN:
    assert SPORADIC_LEAN[k] == SPORADIC_ATLAS[k], f"Sporadic mismatch for {k}: {SPORADIC_LEAN[k]} != {SPORADIC_ATLAS[k]}"
print("[A2-1] All 26 sporadic orders match ATLAS decimal values exactly.")

# Check Lie-type orders for small parameters against known isomorphisms / orders
def lie_order(kind, r, q):
    if kind == "A":
        z = gcd(r + 1, q - 1)
        u = q ** (r * (r + 1) // 2)
        for i in range(2, r + 2):
            u *= (q ** i - 1)
        assert u % z == 0
        return u // z
    elif kind == "2A":
        z = gcd(r + 1, q + 1)
        u = q ** (r * (r + 1) // 2)
        for i in range(2, r + 2):
            u *= (q ** i - 1 if i % 2 == 0 else q ** i + 1)
        assert u % z == 0
        return u // z
    elif kind in ("B", "C"):
        z = gcd(2, q - 1)
        u = q ** (r * r)
        for i in range(1, r + 1):
            u *= (q ** (2 * i) - 1)
        assert u % z == 0
        return u // z
    elif kind == "D":
        z = gcd(4, q ** r - 1)
        u = q ** (r * (r - 1)) * (q ** r - 1)
        for i in range(1, r):
            u *= (q ** (2 * i) - 1)
        assert u % z == 0
        return u // z
    elif kind == "2D":
        z = gcd(4, q ** r + 1)
        u = q ** (r * (r - 1)) * (q ** r + 1)
        for i in range(1, r):
            u *= (q ** (2 * i) - 1)
        assert u % z == 0
        return u // z
    elif kind == "G2":
        return q ** 6 * (q ** 2 - 1) * (q ** 6 - 1)
    elif kind == "3D4":
        return q ** 12 * (q ** 2 - 1) * (q ** 6 - 1) * (q ** 8 + q ** 4 + 1)
    elif kind == "F4":
        return q ** 24 * (q ** 2 - 1) * (q ** 6 - 1) * (q ** 8 - 1) * (q ** 12 - 1)
    elif kind == "E6":
        z = gcd(3, q - 1)
        u = q ** 36 * (q**2 - 1) * (q**5 - 1) * (q**6 - 1) * (q**8 - 1) * (q**9 - 1) * (q**12 - 1)
        assert u % z == 0
        return u // z
    elif kind == "2E6":
        z = gcd(3, q + 1)
        u = q ** 36 * (q**2 - 1) * (q**5 + 1) * (q**6 - 1) * (q**8 - 1) * (q**9 + 1) * (q**12 - 1)
        assert u % z == 0
        return u // z
    elif kind == "E7":
        z = gcd(2, q - 1)
        u = q ** 63 * (q**2 - 1) * (q**6 - 1) * (q**8 - 1) * (q**10 - 1) * (q**12 - 1) * (q**14 - 1) * (q**18 - 1)
        assert u % z == 0
        return u // z
    elif kind == "E8":
        return q ** 120 * (q**2 - 1) * (q**8 - 1) * (q**12 - 1) * (q**14 - 1) * (q**18 - 1) * (q**20 - 1) * (q**24 - 1) * (q**30 - 1)
    elif kind == "Sz":
        # q = 2^(2m+1)
        return q**2 * (q**2 + 1) * (q - 1)
    elif kind == "2G2":
        # q = 3^(2m+1)
        return q**3 * (q**3 + 1) * (q - 1)
    elif kind == "2F4":
        # q = 2^(2m+1)
        return q**12 * (q**6 + 1) * (q**4 - 1) * (q**3 + 1) * (q - 1)
    elif kind == "Tits":
        return 2**11 * 3**3 * 5**2 * 13

# Spot checks against well-known isomorphisms & orders:
assert lie_order("A", 1, 4) == 60
assert lie_order("A", 1, 5) == 60
assert lie_order("A", 1, 7) == 168
assert lie_order("A", 2, 2) == 168
assert lie_order("A", 1, 9) == 360  # A_6
assert lie_order("A", 3, 2) == 20160  # A_8
assert lie_order("B", 2, 3) == 25920  # PSp(4,3) ~ PSU(4,2) = 2A_3(2)
assert lie_order("2A", 3, 2) == 25920
assert lie_order("2A", 2, 3) == 6048
assert lie_order("Sz", 0, 8) == 29120
assert lie_order("2G2", 0, 27) == 10073444472 # 27^3*(27^3+1)*26 = 19683*19684*26 = 10073444472
assert lie_order("Tits", 0, 0) == 17971200
assert lie_order("2F4", 0, 2) // 2 == 17971200
print("[A2-1] Lie-type order formulas pass exact isomorphism spot checks.")

# ============================================================================
# 2. A2-4: BiluHanrotVoutier (Lehmer sequences & defective triples)
# ============================================================================

def lehmer_seq(c1, c2, k_max):
    # u_0 = 0, u_1 = 1, u_2 = 1, u_{k+2} = c1*u_{k+1} - c2*u_k if k+2 odd? Wait:
    # Let's check Lean's lehmerSeqInt! Wait: u_1 = 1, u_2 = 1, u_3 = c1 - c2, u_4 = c1 - 2*c2
    # Recurrence: for even k: u_{k+2} = u_{k+1} - c2 * u_k; for odd k: u_{k+2} = c1 * u_{k+1} - c2 * u_k
    u = [0, 1]
    for n in range(2, k_max + 1):
        if n % 2 == 0:
            u.append(u[n - 1] - c2 * u[n - 2])
        else:
            u.append(c1 * u[n - 1] - c2 * u[n - 2])
    return u

# Verify Lean's explicit formulas in BiluHanrotVoutier.lean lines 897-948:
for c1, c2 in [(1, 2), (5, 3), (7, 2), (9, 4)]:
    u = lehmer_seq(c1, c2, 12)
    assert u[3] == c1 - c2
    assert u[4] == c1 - 2 * c2
    assert u[5] == c1**2 - 3 * c1 * c2 + c2**2
    assert u[6] == (c1 - c2) * (c1 - 3 * c2)
    assert u[7] == c1**3 - 5 * c1**2 * c2 + 6 * c1 * c2**2 - c2**3
    assert u[8] == u[4] * (c1**2 - 4 * c1 * c2 + 2 * c2**2)
    assert u[10] == u[5] * (c1**2 - 5 * c1 * c2 + 5 * c2**2)
    assert u[12] == u[6] * u[4] * (c1**2 - 4 * c1 * c2 + c2**2)

BHV_SPORADIC_GE7 = {
    (7, 1, 2), (7, 1, 5), (7, 3, 2), (7, 5, 3), (7, 13, 4), (7, 14, 9),
    (9, 5, 2), (9, 7, 2), (9, 7, 3),
    (13, 1, 2), (14, 3, 4), (14, 5, 2), (14, 7, 2), (14, 7, 3), (14, 19, 5), (14, 22, 9),
    (15, 7, 2), (15, 10, 3), (18, 1, 2), (18, 3, 2), (18, 5, 3), (24, 3, 2), (24, 5, 2),
    (26, 7, 2), (30, 1, 2), (30, 2, 3),
}

def is_square(n):
    return n >= 0 and isqrt(n) ** 2 == n

def is_bhv_defective_lean(k, a, b):
    if (k, a, b) in BHV_SPORADIC_GE7:
        return True
    if k == 5:
        if is_square(a):
            return (a, b) in {(1, -1), (1, 2), (1, 3), (1, 4), (4, 11), (144, 55), (144, 377)}
        else:
            return abs(a**2 - 3*a*b + b**2) in {1, 5}
    if k == 8:
        if is_square(a):
            return (a, b) in {(1, 2), (4, 7)}
        else:
            return abs(a**2 - 4*a*b + 2*b**2) in {1, 2}
    if k == 10:
        if is_square(a):
            return (a, b) in {(4, 3), (25, 7), (25, 18)}
        else:
            return abs(a**2 - 5*a*b + 5*b**2) in {1, 5}
    if k == 12:
        if is_square(a):
            return (a, b) in {(1, -1), (1, 2), (1, 3), (1, 4), (1, 5), (4, 15)}
        else:
            return abs(a**2 - 4*a*b + b**2) in {1, 2, 3, 6}
    return False

def is_lehmer_pair_params(a, b):
    if a <= 0 or b == 0 or gcd(a, abs(b)) != 1:
        return False
    if a - 4 * b == 0:
        return False
    if b == 1 and a in (1, 2, 3, 4):
        return False
    return True

def strip_factors(n, f):
    f = abs(f)
    if f <= 1:
        return n
    while True:
        g = gcd(n, f)
        if g == 1:
            return n
        n //= g

def has_primitive_divisor_fast(u, a, b, k):
    rem = abs(u[k])
    if rem <= 1:
        return False
    rem = strip_factors(rem, a * (a - 4 * b))
    if rem <= 1:
        return False
    for j in range(1, k):
        rem = strip_factors(rem, u[j])
        if rem <= 1:
            return False
    return rem > 1

# Exhaustive differential test over small |c1|, |c2|:
mismatches = []
for a in range(1, 160):
    for b in range(-50, 400):
        if not is_lehmer_pair_params(a, b):
            continue
        u = lehmer_seq(a, b, 30)
        for k in range(5, 31):
            if k == 6:
                continue
            has_prim = has_primitive_divisor_fast(u, a, b, k)
            pred_def = is_bhv_defective_lean(k, a, b)
            if has_prim == pred_def:  # contradiction if both True or both False!
                mismatches.append((k, a, b, has_prim, pred_def))

print(f"[A2-4] BHV search (1 <= a < 160, -50 <= b < 400, 5 <= k <= 30, k!=6): {len(mismatches)} mismatches.")
if mismatches:
    print("  MISMATCHES:", mismatches[:10])

# ============================================================================
# 3. A2-5: koutschanKauersZeilberger_qTSPP (exact Z[X] polynomial check)
# ============================================================================

def poly_mul(p, q):
    res = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            res[i + j] += a * b
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res

def q_int_poly(m):
    if m == 0:
        return [0]
    return [1] * m

def enumerate_tspp_orbits(n):
    # Cells in [0, n-1]^3; totally symmetric means invariant under S_3,
    # determined by monotone cells 0 <= x <= y <= z < n!
    # A totally symmetric lower set in [0, n-1]^3 corresponds to a lower set
    # in the poset M_n = {(x,y,z) : 0 <= x <= y <= z < n} with componentwise <=!
    # Wait: let's verify Lean's hawkesEquiv / orbitCount equivalence directly from raw cells!
    monotone_cells = [(x, y, z) for x in range(n) for y in range(x, n) for z in range(y, n)]
    # Generate all lower sets of monotone_cells via recursion
    # Precompute dependencies: cell c' <= c in monotone_cells
    # Wait: in [0,n-1]^3, if a lower set is S_3-invariant, is restricting to monotone cells
    # an isomorphism of lower-set lattices?
    # Let's check for n <= 3 by enumerating subsets of monotone_cells that are closed under
    # decrementing coordinates AND sorting!
    idx = {c: i for i, c in enumerate(monotone_cells)}
    m = len(monotone_cells)
    # Wait: for n=3, m=10, 2^10 = 1024; for n=4, m=20, still fast by DFS!
    preds = []
    for x, y, z in monotone_cells:
        ps = set()
        for nx, ny, nz in [(x-1, y, z), (x, y-1, z), (x, y, z-1)]:
            if nx >= 0 and ny >= 0 and nz >= 0:
                s = tuple(sorted((nx, ny, nz)))
                ps.add(idx[s])
        preds.append(sorted(ps))
    # Wait: we must also check that S_3-closure of a monotone lower set is a lower set in [0,n-1]^3!
    # For any (a,b,c) <= (x,y,z) where sort(x,y,z) in M: sort(a,b,c) <= sort(x,y,z) componentwise!
    # That's a standard order-preserving property of sorting, so DFS over monotone lower sets is exact.
    counts = {}
    def dfs(pos, mask):
        if pos == m:
            orb = bin(mask).count("1")
            counts[orb] = counts.get(orb, 0) + 1
            return
        # Option 0: omit pos
        dfs(pos + 1, mask)
        # Option 1: include pos if all predecessors in mask
        if all((mask >> p) & 1 for p in preds[pos]):
            dfs(pos + 1, mask | (1 << pos))
    dfs(0, 0)
    max_orb = max(counts.keys())
    poly = [counts.get(i, 0) for i in range(max_orb + 1)]
    return poly

for n in range(0, 5):
    lhs = enumerate_tspp_orbits(n)
    rhs = [1]
    triples = [(i, j, k) for i in range(1, n + 1) for j in range(i, n + 1) for k in range(j, n + 1)]
    for i, j, k in triples:
        lhs = poly_mul(lhs, q_int_poly(i + j + k - 2))
        rhs = poly_mul(rhs, q_int_poly(i + j + k - 1))
    assert lhs == rhs, f"qTSPP mismatch at n={n}: {lhs} != {rhs}"
    print(f"[A2-5] q-TSPP exact Z[X] identity verified for n={n} (deg={len(lhs)-1}, T_3({n})={sum(enumerate_tspp_orbits(n))}).")
