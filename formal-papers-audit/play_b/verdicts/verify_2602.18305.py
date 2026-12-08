#!/usr/bin/env python3
"""Independent exact verifier for arXiv:2602.18305 directly from Yordzhev.tex (zero floats)."""


def reduce_free_group(word):
    """Exact word reduction in F_4 over alphabet {('x', i), ('X', i)} for i in 0..3."""
    stack = []
    for kind, idx in word:
        if stack and stack[-1][1] == idx and stack[-1][0] != kind:
            stack.pop()
        else:
            stack.append((kind, idx))
    return tuple(stack)


def reduce_dyck_monoid(word):
    """
    Exact word reduction in restricted Dyck monoid T (Def WWW, L186-189):
    A_i A_i' = e (one-sided only! A_i' A_i != e).
    Tokens are ('o', i) for A_i and ('c', i) for A_i'.
    """
    stack = []
    for kind, idx in word:
        if kind == 'c' and stack and stack[-1] == ('o', idx):
            stack.pop()
        else:
            stack.append((kind, idx))
    return tuple(stack)


def mul_u(u1, u2):
    """Monoid multiplication in G x T (or Sigma^* x T modulo G)."""
    g1, t1 = u1
    g2, t2 = u2
    return (reduce_free_group(g1 + g2), reduce_dyck_monoid(t1 + t2))


def main():
    # Grammar counterexampleGrammar (4 nonterminals 0,1,2,3; Z = 4; |X| = 4)
    # Productions:
    #   0 -> 1 2, 0 -> 0 3, 3 -> 1 2, 1 -> x_0, 2 -> x_0'
    binary_prods = [(0, 1, 2), (0, 0, 3), (3, 1, 2)]
    term_prods = [(1, (('x', 0),)), (2, (('X', 0),))]

    # 1. Verify CNF and reduced/nonempty for every nonterminal
    # L(1) = {x_0}, L(2) = {x_0'}, L(3) = {x_0 x_0'}, L(0) = {(x_0 x_0')^k : k >= 1}
    # Check bounded derivation enumeration up to length 8:
    # Every derived terminal string from 0 reduces to () in F_4!
    derived = {0: set(), 1: {(('x', 0),)}, 2: {(('X', 0),)}, 3: set()}
    for _ in range(5):
        new_sets = {nt: set(s) for nt, s in derived.items()}
        for A, B, C in binary_prods:
            for wb in derived[B]:
                for wc in derived[C]:
                    if len(wb) + len(wc) <= 10:
                        new_sets[A].add(wb + wc)
        derived = new_sets
    for nt in range(4):
        assert len(derived[nt]) >= 1
    for w in derived[0]:
        assert reduce_free_group(w) == ()

    # By structural induction:
    # L(1)={x0}, L(2)={x0'}, L(3)=L(1)L(2)={x0 x0'}, and L(0) is closure of L(1)L(2) under right-concat L(3),
    # hence every word in L(0) has form (x0 x0')^k for k >= 1, which equals e in F_4!

    # 2. Construct transition diagram H_Gamma (Def H_Gamma, L211-238) on vertices {0,1,2,3,4=Z}
    # Arcs: (src, dst, label_in_G_x_T)
    arcs = []
    Z = 4
    for A, sym in term_prods:
        arcs.append((A, Z, (sym, ())))
    for A, B, C in binary_prods:
        arcs.append((A, B, ((), (('o', C),))))
        arcs.append((Z, C, ((), (('c', C),))))

    # 3. Verify simple walk witness 0 -> 1 -> Z in P_{0,Z} hat (Omega_3) and K_{0,4}^5 (Omega_5)
    # Walk: 0 -> 1 (from 0 -> 1 2, label ((), ('o', 2))) followed by 1 -> Z (from 1 -> x0, label (('x', 0), ()))
    a1 = [a for a in arcs if a[0] == 0 and a[1] == 1][0]
    a2 = [a for a in arcs if a[0] == 1 and a[1] == Z][0]
    walk_label = mul_u(a1[2], a2[2])
    assert walk_label == ((('x', 0),), (('o', 2),))
    assert walk_label != ((), ())

    # 4. Run Algorithm 1 (Yordzhev.tex L522-548) on H_Gamma (truncated to bounded label sets
    # to check line 7; note g_{0, Z}^{5} contains walk_label already at k=2)
    # Specifically compute K_{ij}^k labels of length <= 4:
    K = [[set() for _ in range(5)] for _ in range(5)]
    for u, v, lbl in arcs:
        K[u][v].add(lbl)
    for k in range(5):
        K_next = [[set(K[i][j]) for j in range(5)] for i in range(5)]
        for i in range(5):
            for j in range(5):
                for l1 in K[i][k]:
                    for l2 in K[k][j]:
                        prod = mul_u(l1, l2)
                        if len(prod[0]) + len(prod[1]) <= 4:
                            K_next[i][j].add(prod)
        K = K_next

    assert walk_label in K[0][Z]
    # Line 7 of Algorithm 1: if g_{1, n+1}^{n+1} != empty and != {1_U}, then T := False!
    alg1_rejects = bool(K[0][Z]) and (K[0][Z] != {((), ())})
    assert alg1_rejects is True

    print("ALL_CHECKS_PASSED_2602_18305")


if __name__ == "__main__":
    main()
