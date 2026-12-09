"""Generate zero-Mathlib Lean 4.33.1 winning-strategy certificates for H1 and G2.

Produces a shared 32-way parallelized certificate tree covering both
  H1 = [0, 0, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 7]   (counts (0,2,2,2,2,2,3))
  G2 = [1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 7, 7] (counts (2,2,2,2,2,2,4))
using radix-32 (5-bit per pile size) state encoding matching OOOOOOB/Bridge7.lean.

Strictly zero-float Python (integer arithmetic only).
"""

import ast
import os
import sys
from collections import defaultdict
from functools import lru_cache

sys.setrecursionlimit(100000)

# Must match OOOOOOB/Bridge7.lean moveA/moveB indices 0..34 verbatim
MOVES = (
    [(i, -1) for i in range(7)]
    + [(i, i) for i in range(7)]
    + [(i, j) for i in range(7) for j in range(i + 1, 7)]
)
assert len(MOVES) == 35


def apply_move(c, m):
    i, j = MOVES[m]
    if j == -1:
        if c[i] < 1:
            return None
        d = list(c)
        d[i] -= 1
        if i > 0:
            d[i - 1] += 1
        return tuple(d)
    elif i == j:
        if c[i] < 2:
            return None
        d = list(c)
        d[i] -= 2
        if i > 0:
            d[i - 1] += 2
        return tuple(d)
    else:
        if c[i] < 1 or c[j] < 1:
            return None
        d = list(c)
        d[i] -= 1
        d[j] -= 1
        if i > 0:
            d[i - 1] += 1
        if j > 0:
            d[j - 1] += 1
        return tuple(d)


def options_c(c):
    out = []
    for m in range(35):
        d = apply_move(c, m)
        if d is not None:
            out.append((m, d))
    return out


@lru_cache(maxsize=None)
def is_P(c):
    for _, d in options_c(c):
        if is_P(d):
            return False
    return True


def tot(c):
    return sum((i + 1) * c[i] for i in range(7))


def all_even(c):
    return c[0] == 0 and c[2] == 0 and c[4] == 0 and c[6] == 0


def pack32(c):
    v = 0
    for i in range(7):
        assert c[i] < 32
        v |= c[i] << (5 * i)
    return v


def compute_shared_set(starts):
    by_sum = defaultdict(set)
    chosen = set()
    for st in starts:
        assert is_P(st)
        chosen.add(st)
        by_sum[tot(st)].add(st)
    max_s = max(tot(st) for st in starts)
    for s in range(max_s, 0, -1):
        ps = by_sum.get(s)
        if not ps:
            continue
        uncovered = []
        for p in ps:
            if all_even(p):
                continue
            for _, o in options_c(p):
                p_opts = [q for _, q in options_c(o) if is_P(q)]
                if any(all_even(q) or q in chosen for q in p_opts):
                    continue
                uncovered.append((o, p_opts))
        while uncovered:
            freq = defaultdict(int)
            for _, p_opts in uncovered:
                for q in p_opts:
                    freq[q] += 1
            best_q = max(freq.keys(), key=lambda q: (freq[q], -sum(1 for x in q if x), -sum(q)))
            chosen.add(best_q)
            by_sum[tot(best_q)].add(best_q)
            uncovered = [(o, p_opts) for (o, p_opts) in uncovered if best_q not in p_opts]
    return chosen


def build_kt_expr(arr):
    if not arr:
        return "KT.nil"
    m = len(arr) // 2
    k, reps = arr[m]
    return f"(KT.nd {k} 0x{reps:x} {build_kt_expr(arr[:m])} {build_kt_expr(arr[m + 1:])})"


def split_top(arr, depth, counter):
    if depth == 0:
        idx = counter[0]
        counter[0] += 1
        name = f"sub{idx:02d}"
        return ("LEAF", name, arr)
    m = len(arr) // 2
    k, reps = arr[m]
    left = split_top(arr[:m], depth - 1, counter)
    right = split_top(arr[m + 1:], depth - 1, counter)
    return ("NODE", k, reps, left, right)


def emit_tree_expr(node):
    if node[0] == "LEAF":
        return node[1]
    _, k, reps, l, r = node
    return f"(KT.nd {k} 0x{reps:x} {emit_tree_expr(l)} {emit_tree_expr(r)})"


def collect_leaves(node, out):
    if node[0] == "LEAF":
        out.append((node[1], node[2]))
    else:
        collect_leaves(node[3], out)
        collect_leaves(node[4], out)


def main():
    # Self-check AST zero-float discipline
    tree_ast = ast.parse(open(__file__, "r", encoding="utf-8").read(), filename=__file__)
    for nd in ast.walk(tree_ast):
        assert not (isinstance(nd, ast.Constant) and type(nd.value).__name__ == "float")
        assert not isinstance(nd, ast.Div)

    h1 = (0, 2, 2, 2, 2, 2, 3)
    g2 = (2, 2, 2, 2, 2, 2, 4)
    chosen = compute_shared_set([h1, g2])
    nodes = sorted([p for p in chosen if not all_even(p)], key=pack32)
    assert all(sum(p) <= 31 for p in nodes)

    node_pairs = []
    for p in nodes:
        reps = []
        for m1 in range(35):
            o = apply_move(p, m1)
            if o is None:
                continue
            found = None
            for m2 in range(35):
                q = apply_move(o, m2)
                if q is not None and (all_even(q) or q in chosen):
                    found = m2
                    break
            assert found is not None
            reps.append(found)
        r_int = 0
        for idx, m2 in enumerate(reps):
            r_int |= m2 << (6 * idx)
        node_pairs.append((pack32(p), r_int))

    counter = [0]
    top = split_top(node_pairs, 5, counter)  # 32 chunks
    leaves = []
    collect_leaves(top, leaves)
    assert len(leaves) == 32

    lean_root = os.path.join(
        os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
        "lean",
        "OOOOOOB",
    )
    cert_dir = os.path.join(lean_root, "Cert")
    os.makedirs(cert_dir, exist_ok=True)

    # 1. CertTree.lean
    sub_defs = [f"def {name} : KT :=\n  {build_kt_expr(arr)}\n" for name, arr in leaves]
    cert_tree_src = (
        "import OOOOOOB.Bridge7\n\n"
        "/-!\n# Shared Winning-Strategy Certificate Tree (`H1` and `G2`, 11,691 non-even P-states)\n-/\n\n"
        "namespace OOOOOOB\n\n"
        + "\n".join(sub_defs)
        + f"\ndef certTree : KT :=\n  {emit_tree_expr(top)}\n\nend OOOOOOB\n"
    )
    open(os.path.join(lean_root, "CertTree.lean"), "w", encoding="utf-8").write(cert_tree_src)

    # 2. 32 parallel chunks OOOOOOB/Cert/Chunk00.lean .. Chunk31.lean
    for name, _ in leaves:
        chunk_id = name.replace("sub", "Chunk")
        chunk_src = (
            "import OOOOOOB.CertTree\n\n"
            "namespace OOOOOOB\n\n"
            "set_option maxRecDepth 200000 in\n"
            "set_option maxHeartbeats 8000000 in\n"
            f"theorem {name}_ok : {name}.all (checkNode certTree) = true := rfl\n\n"
            "end OOOOOOB\n"
        )
        open(os.path.join(cert_dir, f"{chunk_id}.lean"), "w", encoding="utf-8").write(chunk_src)

    # 3. CertCheck.lean
    sp_defs = []
    sp_idx = [0]

    def gen_spine_proof(node, indent="  "):
        if node[0] == "LEAF":
            return f"{indent}exact {node[1]}_ok"
        _, k, r, l, ri = node
        sname = f"sp{sp_idx[0]:02d}"
        sp_idx[0] += 1
        sp_defs.append(f"private theorem {sname} : checkNode certTree {k} 0x{r:x} = true := by decide")
        nxt = indent + "  "
        return (
            f"{indent}apply kt_all_nd\n"
            f"{indent}· exact {sname}\n"
            f"{indent}·\n{gen_spine_proof(l, nxt)}\n"
            f"{indent}·\n{gen_spine_proof(ri, nxt)}"
        )

    proof_body = gen_spine_proof(top)
    imports = "\n".join(f"import OOOOOOB.Cert.Chunk{i:02d}" for i in range(32))
    spine_expr = emit_tree_expr(top)
    cert_check_src = (
        f"{imports}\n\n"
        "namespace OOOOOOB\n\n"
        "theorem kt_all_nd (P : Nat → Nat → Bool) (k r : Nat) (l r' : KT)\n"
        "    (hp : P k r = true) (hl : l.all P = true) (hr : r'.all P = true) :\n"
        "    (KT.nd k r l r').all P = true := by\n"
        "  simp only [KT.all, hp, hl, hr, Bool.and_self]\n\n"
        + "section\nset_option maxHeartbeats 2000000\n\n"
        + "\n".join(sp_defs)
        + "\n\ntheorem certTree_ok : certTree.all (checkNode certTree) = true := by\n"
        + f"  change ({spine_expr}).all (checkNode certTree) = true\n"
        + f"{proof_body}\n\nend\n\n"
        + "end OOOOOOB\n"
    )
    open(os.path.join(lean_root, "CertCheck.lean"), "w", encoding="utf-8").write(cert_check_src)

    print(f"GENERATED_CERTIFICATES nodes={len(node_pairs)} chunks=32 (H1={pack32(h1)}, G2={pack32(g2)})")


if __name__ == "__main__":
    main()
