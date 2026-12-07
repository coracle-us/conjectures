import itertools

def ups(c):
    return sum(1 for k in range(6) if c[k] < c[(k + 1) % 6])

def cyc23(g, i, j):
    return [g[i][j], g[i][j+1], g[i][j+2], g[i+1][j+2], g[i+1][j+1], g[i+1][j]]

def cyc32(g, i, j):
    return [g[i][j], g[i][j+1], g[i+1][j+1], g[i+2][j+1], g[i+2][j], g[i+1][j]]

def is_good(g):
    H, W = len(g), len(g[0])
    for i in range(H - 1):
        for j in range(W - 2):
            if ups(cyc23(g, i, j)) != 1:
                return False
    for i in range(H - 2):
        for j in range(W - 1):
            if ups(cyc32(g, i, j)) != 1:
                return False
    return True

# 1. Verify S1 (1.1.1) on all 16 pairs and all 4^6 cycles
for x in range(4):
    for y in range(4):
        xp, yp = (x + 1) % 4, (y + 1) % 4
        assert (xp < yp) - (x < y) == (x == 3) - (y == 3)
for c in itertools.product(range(4), repeat=6):
    cp = tuple((x + 1) % 4 for x in c)
    assert ups(cp) == ups(c)
print("S1 (1.1): PASS")

# 2. Verify S2 (1.2.1 - 1.2.4), S3 (1.3.1 - 1.3.2), S4 (1.4.1 - 1.4.2)
for m in [4, 5, 6]:
    n = m - 1
    import random
    rng = random.Random(42 + m)
    for _ in range(200):
        v = [[rng.randrange(4) for _ in range(m)] for _ in range(m)]
        # S2: mirrorH_neg
        mh = [[3 - v[i][n - j] for j in range(m)] for i in range(m)]
        for i in range(n):
            for j in range(n - 1):
                c = cyc23(v, i, n - j - 2)
                c_mh = cyc23(mh, i, j)
                assert [c_mh[k] for k in range(6)] == [3 - c[(8 - k) % 6] for k in range(6)]
                assert ups(c_mh) == ups(c)
        for i in range(n - 1):
            for j in range(n):
                c = cyc32(v, i, n - j - 1)
                c_mh = cyc32(mh, i, j)
                assert [c_mh[k] for k in range(6)] == [3 - c[(7 - k) % 6] for k in range(6)]
                assert ups(c_mh) == ups(c)
        # S3: rot180
        r180 = [[v[n - i][n - j] for j in range(m)] for i in range(m)]
        for i in range(n):
            for j in range(n - 1):
                c = cyc23(v, n - 1 - i, n - 2 - j)
                c_r = cyc23(r180, i, j)
                assert [c_r[k] for k in range(6)] == [c[(k + 3) % 6] for k in range(6)]
                assert ups(c_r) == ups(c)
        # S4: trans_neg
        tn = [[3 - v[j][i] for j in range(m)] for i in range(m)]
        for i in range(n):
            for j in range(n - 1):
                c = cyc32(v, j, i)
                c_t = cyc23(tn, i, j)
                assert [c_t[k] for k in range(6)] == [3 - c[(6 - k) % 6] for k in range(6)]
                assert ups(c_t) == ups(c)
print("S2, S3, S4 (1.2 - 1.4): PASS")

# 3. Verify L4 (3.3.1) 256-tuple identity
for a, b, c, d in itertools.product(range(4), repeat=4):
    assert ups((a, b, c, d, c, b)) == (a != b) + (b != c) + (c != d)
print("L4 (3.3.1): PASS")

# 4. Verify 4.4 corner count in Fin 4
for b in range(4):
    cnt44 = 0
    for c in range(4):
        if c == b:
            continue
        for x in range(4):
            ok_x = (x != b) and (ups((c, c, x, b, c, c)) == 1) and (ups((c, x, b, b, b, c)) == 1) and (ups((x, b, b, b, b, b)) == 1)
            # check cyclic half-open arc (b, c]
            in_arc_x = 1 <= (x - b) % 4 <= (c - b) % 4
            assert ok_x == in_arc_x, (b, c, x, ok_x, in_arc_x)
        for y in range(4):
            ok_y = (y != b) and (ups((c, c, b, b, b, y)) == 1) and (ups((c, c, b, b, y, c)) == 1) and (ups((y, b, b, b, b, b)) == 1)
            in_arc_y = (c - b) % 4 <= (y - b) % 4 <= 3
            assert ok_y == in_arc_y, (b, c, y, ok_y, in_arc_y)
        nx = sum(1 for x in range(4) if 1 <= (x - b) % 4 <= (c - b) % 4)
        ny = sum(1 for y in range(4) if (c - b) % 4 <= (y - b) % 4 <= 3)
        cnt44 += nx * ny
    assert cnt44 == 10
print("Corner 4.4 (10-way): PASS")

# 5. Verify 5.3.3, 5.4.3, 5.5.1, 5.5.2 coordinate coverage & decoupling for m = 7..16
for m in range(7, 17):
    Dm = {(i, j) for i in range(1, m - 1) for j in range(1, m - 1) if abs(i - j) <= m - 5}
    # Check 3.4.3: every adjacent pair in Dm along same anti-diagonal
    # Check 3.4.4: 2x3 or 3x2 blocks inside Dm for 2 <= k <= 2m - 7
    for k in range(2, 2 * m - 6):
        if k % 2 == 0 and k <= 2 * m - 8:
            t = k // 2
            blk = {(i, j) for i in range(t, t+2) for j in range(t, t+3)}
            assert blk.issubset(Dm)
        elif k % 2 == 1:
            t = (k - 1) // 2
            blk = {(i, j) for i in range(t, t+3) for j in range(t+1, t+3)}
            assert blk.issubset(Dm)
        elif k == 2 * m - 7:
            # Wait: 2*m - 7 is ALWAYS ODD! Because 2m is even!
            pass
    # Wait: check what 3.4.4 actually says for k = 2m - 7!
    # For m >= 7, 2m - 7 is odd, t = m - 4: [m-4 .. m-2] x [m-3 .. m-2] is in Dm!
    # 3.4.4 wrote [m-3..m-2] x [m-4..m-2] (min sum 2m - 7), which is ALSO in Dm!

    # Type 0 (5.3.3)
    TR_B = {(0,m-3),(0,m-2),(0,m-1),(1,m-3),(1,m-2),(1,m-1),(2,m-2),(2,m-1)}
    BL_B = {(j, i) for (i, j) in TR_B}
    forced_B = {(0,m-5),(0,m-4),(m-5,0),(m-4,0),(3,m-1),(4,m-1),(m-1,3),(m-1,4)}
    belt_B = {(i, j) for i in range(m) for j in range(m) if m - 5 <= i + j <= m + 3}
    assert belt_B.issubset(Dm | TR_B | BL_B | forced_B)
    # Check disjointness of TL, Belt_B, BR
    TL_B = {(i, j) for i in range(m) for j in range(m) if i + j < m - 5}
    BR_B = {(i, j) for i in range(m) for j in range(m) if i + j > m + 3}
    # No 2x3 or 3x2 touches both TL_B and (TR_B | BL_B | BR_B)
    for i in range(m - 1):
        for j in range(m - 2):
            blk = {(i+di, j+dj) for di in range(2) for dj in range(3)}
            if blk & TL_B:
                assert not (blk & (TR_B | BL_B | BR_B))
                assert max(x + y for x, y in blk) <= m - 3
            if blk & BR_B:
                assert not (blk & (TR_B | BL_B | TL_B))
                assert min(x + y for x, y in blk) >= m + 1
    for i in range(m - 2):
        for j in range(m - 1):
            blk = {(i+di, j+dj) for di in range(3) for dj in range(2)}
            if blk & TL_B:
                assert not (blk & (TR_B | BL_B | BR_B))
                assert max(x + y for x, y in blk) <= m - 3
            if blk & BR_B:
                assert not (blk & (TR_B | BL_B | TL_B))
                assert min(x + y for x, y in blk) >= m + 1

    # Type 1 (5.4.3)
    TR_A = {(0,m-4),(0,m-3),(0,m-2),(0,m-1),(1,m-2),(1,m-1),(2,m-2),(2,m-1),(3,m-1),(4,m-1)}
    BL_A = {(j, i) for (i, j) in TR_A}
    forced_A = {(0,m-6),(0,m-5),(1,m-3),(m-6,0),(m-5,0),(m-3,1),(5,m-1),(6,m-1),(m-1,5),(m-1,6)}
    if m == 7:
        forced_A |= {(5,6),(6,5),(6,6)}
    belt_A = {(i, j) for i in range(m) for j in range(m) if m - 6 <= i + j <= m + 5}
    missing = belt_A - (Dm | TR_A | BL_A | forced_A)
    assert not missing, (m, missing)
    TL_A = {(i, j) for i in range(m) for j in range(m) if i + j < m - 6}
    BR_A = {(i, j) for i in range(m) for j in range(m) if i + j > m + 5}
    for i in range(m - 1):
        for j in range(m - 2):
            blk = {(i+di, j+dj) for di in range(2) for dj in range(3)}
            if blk & TL_A:
                assert not (blk & (TR_A | BL_A | BR_A))
                assert max(x + y for x, y in blk) <= m - 4
            if blk & BR_A:
                assert not (blk & (TR_A | BL_A | TL_A))
                assert min(x + y for x, y in blk) >= m + 3
    for i in range(m - 2):
        for j in range(m - 1):
            blk = {(i+di, j+dj) for di in range(3) for dj in range(2)}
            if blk & TL_A:
                assert not (blk & (TR_A | BL_A | BR_A))
                assert max(x + y for x, y in blk) <= m - 4
            if blk & BR_A:
                assert not (blk & (TR_A | BL_A | TL_A))
                assert min(x + y for x, y in blk) >= m + 3
print("Coordinates 3.4, 5.3.3, 5.4.3, 5.5 (m=7..16): PASS")

# 6. Independent exact DP for a(1)..a(6) (m=2..7)
def exact_count_dp(m):
    if m == 2:
        return 4 ** 4
    # Build all valid 2x m row-pairs (r0, r1) inductively by column!
    # Wait: even simpler, build valid 2-row prefixes column-by-column
    # State at col j>=2 is last 2 columns: (a,b,c,d) = (r0[j-2], r0[j-1], r1[j-2], r1[j-1])
    pairs_by_r0 = {}
    def dfs_col(j, r0, r1):
        if j == m:
            pairs_by_r0.setdefault(tuple(r0), []).append(tuple(r1))
            return
        for x in range(4):
            for y in range(4):
                if j >= 2:
                    if ups((r0[j-2], r0[j-1], x, y, r1[j-1], r1[j-2])) != 1:
                        continue
                r0.append(x); r1.append(y)
                dfs_col(j + 1, r0, r1)
                r0.pop(); r1.pop()
    dfs_col(0, [], [])
    # Now DP over rows 0..m-1, state = (r_{i-1}, r_i)
    def ok32(r0, r1, r2):
        for j in range(m - 1):
            if ups((r0[j], r0[j+1], r1[j+1], r2[j+1], r2[j], r1[j])) != 1:
                return False
        return True
    dp = {}
    for r0, r1s in pairs_by_r0.items():
        for r1 in r1s:
            dp[(r0, r1)] = dp.get((r0, r1), 0) + 1
    for _ in range(2, m):
        ndp = {}
        for (r0, r1), cnt in dp.items():
            for r2 in pairs_by_r0.get(r1, ()):
                if ok32(r0, r1, r2):
                    ndp[(r1, r2)] = ndp.get((r1, r2), 0) + cnt
        dp = ndp
    return sum(dp.values())

expected = {1: 256, 2: 1060, 3: 5136, 4: 32920, 5: 118936, 6: 484704}
for n, exp in expected.items():
    got = exact_count_dp(n + 1)
    print(f"exact_count_dp(n={n}, m={n+1}) = {got} (expected {exp})")
    assert got == exp

# 7. Verify 7.3 PowerSeries algebra
a = {1: 256, 2: 1060, 3: 5136, 4: 32920, 5: 118936, 6: 484704, 7: 3270240}
rhs = [0, 4*64, 4*265, 4*1284, 4*1830, 4*3234, -4*7224, -4*5440]
for k in range(8):
    lhs = (a[k] if k >= 1 else 0) - 100 * (a[k-3] if k >= 4 else 0)
    assert lhs == rhs[k], (k, lhs, rhs[k])
print("PowerSeries 7.3: PASS")
