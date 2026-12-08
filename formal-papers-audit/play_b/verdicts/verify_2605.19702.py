#!/usr/bin/env python3
"""Independent exact verifier for arXiv:2605.19702 directly from k-tinhofer.tex (zero floats)."""

import itertools


def color_refinement(n, adj, init_colors):
    """Exact 1-WL color refinement from k-tinhofer.tex L201-203."""
    colors = list(init_colors)
    while True:
        sigs = []
        for u in range(n):
            nbr_cols = tuple(sorted(colors[v] for v in adj[u]))
            sigs.append((colors[u], nbr_cols))
        uniq = {s: i for i, s in enumerate(sorted(set(sigs)))}
        new_colors = [uniq[s] for s in sigs]
        if new_colors == colors:
            return new_colors
        colors = new_colors


def quotient_graph(n, adj, colors):
    """Exact quotient graph Q(G, pi) from k-tinhofer.tex L209."""
    classes = {}
    for u, c in enumerate(colors):
        classes.setdefault(c, []).append(u)
    sizes = {c: len(vs) for c, vs in classes.items()}
    edges = {}
    for c1, vs1 in classes.items():
        u = vs1[0]
        for c2 in classes:
            cnt = sum(1 for w in adj[u] if colors[w] == c2)
            edges[(c1, c2)] = cnt
    return sizes, edges


def count_triangles(n, adj):
    t = 0
    for u in range(n):
        for v in range(u + 1, n):
            if v in adj[u]:
                for w in range(v + 1, n):
                    if w in adj[u] and w in adj[v]:
                        t += 1
    return t


def build_c6_and_2c3(k_isolated):
    # G_L = K_k^bar + C_6, G_R = K_k^bar + (C_3 + C_3)
    n = k_isolated + 6
    adj_L = [set() for _ in range(n)]
    adj_R = [set() for _ in range(n)]
    for i in range(6):
        u, v = k_isolated + i, k_isolated + ((i + 1) % 6)
        adj_L[u].add(v)
        adj_L[v].add(u)
    for base in (k_isolated, k_isolated + 3):
        for i in range(3):
            u, v = base + i, base + ((i + 1) % 3)
            adj_R[u].add(v)
            adj_R[v].add(u)
    return n, adj_L, adj_R


def verify_lemma33_and_thm12():
    for k in range(3):
        n, adj_L, adj_R = build_c6_and_2c3(k)
        # Individualize the k isolated vertices with distinct colors 1..k, rest color 0
        init = [i + 1 for i in range(k)] + [0] * 6
        c_L = color_refinement(n, adj_L, init)
        c_R = color_refinement(n, adj_R, init)
        assert quotient_graph(n, adj_L, c_L) == quotient_graph(n, adj_R, c_R)
        assert count_triangles(n, adj_L) == 0
        assert count_triangles(n, adj_R) == 2

    # nonRefinableTwelveGraph = C_6 + (C_3 + C_3) (uncolored, 12 vertices)
    n12 = 12
    adj12 = [set() for _ in range(n12)]
    for i in range(6):
        u, v = i, (i + 1) % 6
        adj12[u].add(v)
        adj12[v].add(u)
    for base in (6, 9):
        for i in range(3):
            u, v = base + i, base + ((i + 1) % 3)
            adj12[u].add(v)
            adj12[v].add(u)
    c12 = color_refinement(n12, adj12, [0] * n12)
    assert len(set(c12)) == 1  # Single color class (all 2-regular)
    # Yet C_6 vertices have 0 triangles and C_3 vertices have 1 triangle -> distinct Aut orbits!
    assert count_triangles(n12, adj12) == 2


def build_sec5_subgadget_k1():
    """
    Build the exact coupled IMP Y_5 + CFI X_3(P_4, P_5, P_m) + output P_0 and input-0 lock
    from k-tinhofer.tex L211-215 & L573-578 for k=1.
    Vertices:
      - P_1..P_5: pairs (a_i, b_i) for i in 1..5, colors 1..5
      - P_0: (a_0, b_0), color 0, edges (a_0, a_1), (b_0, b_1), (a_0, a_2), (b_0, b_2)
      - P_m: (a_m, b_m), color 6
      - F in Y_5: 16 vertices (even-weight 5-bit strings), color 7
      - F' in X_3: 4 vertices (even-weight 3-bit strings on (P_4, P_5, P_m)), color 8
      - Const-0 anchor c0: 1 vertex color 9, connected to a_m and b_m (symmetric, or two parallel edges)
    """
    verts = {}
    colors = []
    idx = 0

    def add_v(name, col):
        nonlocal idx
        verts[name] = idx
        colors.append(col)
        idx += 1

    for i in range(6):  # P_0..P_5
        add_v(('a', i), i)
        add_v(('b', i), i)
    add_v(('a', 'm'), 6)
    add_v(('b', 'm'), 6)

    F5 = [bits for bits in itertools.product([0, 1], repeat=5) if sum(bits) % 2 == 0]
    for bits in F5:
        add_v(('F', bits), 7)

    F3 = [bits for bits in itertools.product([0, 1], repeat=3) if sum(bits) % 2 == 0]
    for bits in F3:
        add_v(('Fp', bits), 8)

    add_v(('const0', 0), 9)
    add_v(('const0', 1), 9)

    n = idx
    adj = [set() for _ in range(n)]

    def add_e(u_name, v_name):
        u, v = verts[u_name], verts[v_name]
        adj[u].add(v)
        adj[v].add(u)

    # IMP P_0 edges to P_1, P_2
    add_e(('a', 0), ('a', 1))
    add_e(('b', 0), ('b', 1))
    add_e(('a', 0), ('a', 2))
    add_e(('b', 0), ('b', 2))

    # Y_5 CFI edges (P_1..P_5 to F)
    for bits in F5:
        for i in range(5):
            end = ('b', i + 1) if bits[i] == 1 else ('a', i + 1)
            add_e(('F', bits), end)

    # X_3(P_4, P_5, P_m) CFI edges
    p_names = [4, 5, 'm']
    for bits in F3:
        for pos, pname in enumerate(p_names):
            end = ('b', pname) if bits[pos] == 1 else ('a', pname)
            add_e(('Fp', bits), end)

    # P_m connected to const0 vertices symmetrically (parallel edges modeled by 2 const0 vertices)
    for c_idx in (0, 1):
        add_e(('a', 'm'), ('const0', c_idx))
        add_e(('b', 'm'), ('const0', c_idx))

    return verts, colors, adj, F5, F3


def is_color_aut(perm, colors, adj):
    n = len(colors)
    for u in range(n):
        if colors[perm[u]] != colors[u]:
            return False
        if {perm[v] for v in adj[u]} != adj[perm[u]]:
            return False
    return True


def verify_sec5_refutations():
    verts, colors, adj, F5, F3 = build_sec5_subgadget_k1()
    n = len(colors)

    # 1. Refute Claim 5.2 (not_claim_c_1): swap P_4 and P_5 (fixing P_m, P_0, P_1, P_2, P_3)
    perm_swap45 = list(range(n))
    for i in (4, 5):
        u, v = verts[('a', i)], verts[('b', i)]
        perm_swap45[u], perm_swap45[v] = v, u
    for bits in F5:
        nb = (bits[0], bits[1], bits[2], 1 - bits[3], 1 - bits[4])
        perm_swap45[verts[('F', bits)]] = verts[('F', nb)]
    for bits in F3:
        nb = (1 - bits[0], 1 - bits[1], bits[2])
        perm_swap45[verts[('Fp', bits)]] = verts[('Fp', nb)]
    assert is_color_aut(perm_swap45, colors, adj)
    assert perm_swap45 != list(range(n))  # Not discrete!

    # 2. Refute Lemma 5.1 (not_lemma_comp_k_not_succ_tin):
    # Flip P_m, P_4, AND P_3 (fixing P_0, P_1, P_2, P_5):
    # P_m IS flipped, while #{P_1, P_2, P_3, P_4, P_5 flipped} = 2 (EVEN, not odd!).
    perm_flip_pm = list(range(n))
    for i in (3, 4, 'm'):
        u, v = verts[('a', i)], verts[('b', i)]
        perm_flip_pm[u], perm_flip_pm[v] = v, u
    for bits in F5:
        nb = (bits[0], bits[1], 1 - bits[2], 1 - bits[3], bits[4])
        perm_flip_pm[verts[('F', bits)]] = verts[('F', nb)]
    for bits in F3:
        nb = (1 - bits[0], bits[1], 1 - bits[2])
        perm_flip_pm[verts[('Fp', bits)]] = verts[('Fp', nb)]
    assert is_color_aut(perm_flip_pm, colors, adj)

    # 3. Check 1-WL leaves F5 as one color class, while P_0 breaks symmetry in Aut(N)
    # Specifically, bits1 = (0,0,0,0,0) has 0 neighbors in {P_1,P_2} connected via b,
    # Wait: (0,0,0,0,0) connects to a_1, a_2 (which connect to a_0);
    # (1,0,1,0,0) connects to b_1, a_2 (which connect to b_0 and a_0 — DIFFERENT P_0 endpoints!).
    stable = color_refinement(n, adj, colors)
    f5_cols = {stable[verts[('F', bits)]] for bits in F5}
    assert len(f5_cols) == 1  # All of F5 in 1WL cell, yet (0,0,0,0,0) and (1,0,1,0,0) differ in dist-2 to P_0!
    d2_00000 = len({w for v in adj[verts[('F', (0, 0, 0, 0, 0))]] for w in adj[v] if colors[w] == 0})
    d2_10100 = len({w for v in adj[verts[('F', (1, 0, 1, 0, 0))]] for w in adj[v] if colors[w] == 0})
    assert d2_00000 == 1 and d2_10100 == 2  # Distinct Aut orbits -> not 1-Tinhofer!


def main():
    verify_lemma33_and_thm12()
    verify_sec5_refutations()
    print("ALL_CHECKS_PASSED_2605_19702")


if __name__ == "__main__":
    main()
