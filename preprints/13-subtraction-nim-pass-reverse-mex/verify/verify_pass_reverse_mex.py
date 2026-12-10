#!/usr/bin/env python3
"""
Exact integer-only verification script for Preprint 13:
Larsson-Manabe-Miyadera Conjectures 1, 2, and 3 (arXiv:2605.14321).
Zero floating-point arithmetic enforced via built-in AST audit.
"""

import ast
import sys
from pathlib import Path


def assert_zero_floats_ast(source_path: Path) -> None:
    tree = ast.parse(source_path.read_text(encoding="utf-8"), filename=str(source_path))
    forbidden_modules = {"math", "cmath", "numpy", "scipy", "decimal", "fractions", "statistics"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal forbidden at line {node.lineno}: {node.value!r}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError(f"True division '/' forbidden at line {node.lineno}; use '//'")
        if isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            raise AssertionError(f"Augmented true division '/=' forbidden at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError(f"float() call forbidden at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_modules:
                    raise AssertionError(f"Forbidden import {alias.name!r} at line {node.lineno}")
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in forbidden_modules:
                raise AssertionError(f"Forbidden import from {node.module!r} at line {node.lineno}")


def gcd2(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return a


def gcd3(a: int, b: int, c: int) -> int:
    return gcd2(gcd2(a, b), c)


def mex(vals) -> int:
    s = set(vals)
    v = 0
    while v in s:
        v += 1
    return v


def compute_vwall3(s1: int, s2: int, s3: int, n: int) -> list[int]:
    g = [0] * n
    for x in range(n):
        opts = []
        if x >= s1:
            opts.append(g[x - s1])
        if x >= s2:
            opts.append(g[x - s2])
        if x >= s3:
            opts.append(g[x - s3])
        g[x] = mex(opts)
    return g


def find_period_preperiod(s1: int, s2: int, s3: int) -> tuple[list[int], int, int]:
    cap = 1024
    while cap <= 131072:
        g = compute_vwall3(s1, s2, s3, cap)
        tail = g[cap - s3:]
        match = -1
        for i in range(cap - s3 - 1, -1, -1):
            if g[i:i + s3] == tail:
                match = i
                break
        if match >= 0:
            p = (cap - s3) - match
            q = match
            while q > 0 and g[q - 1] == g[q - 1 + p]:
                q -= 1
            if q + 2 * p + 2 * s3 + 10 <= cap:
                return g, q, p
        cap *= 2
    raise RuntimeError(f"No period found for ({s1}, {s2}, {s3})")


def check_cond_a(g: list[int], q: int, p: int, s1: int, s3: int) -> bool:
    for w in range(p):
        if g[q + w] != 0:
            continue
        d = None
        for k in range(1, p + 1):
            idx = (w - k * s1) % p
            if g[q + idx] == 0:
                d = k
                break
        assert d is not None
        if d >= 4 and d % 2 == 0:
            z1 = g[q + (w + s3 - s1) % p]
            z2 = g[q + (w + s3 - 3 * s1) % p]
            if z1 == 0 or z2 != 0:
                return False
    return True


def verify_conjecture1() -> None:
    total = 0
    cond_a_cnt = 0
    rev_ev_cnt = 0
    rev_glob_cnt = 0
    for s3 in range(3, 31):
        for s2 in range(2, s3):
            for s1 in range(1, s2):
                if gcd3(s1, s2, s3) != 1:
                    continue
                total += 1
                g, q, p = find_period_preperiod(s1, s2, s3)
                for x in range(q + p + s3):
                    assert g[x] < 4
                    assert (g[x] == 1) == (x >= s1 and g[x - s1] == 0)

                tp = 0
                tm = 0
                ev_ok = True
                for w in range(p):
                    x = q + w
                    if (g[q + (w + s1) % p] == 0 and
                            g[q + (w + s2) % p] == 0 and
                            g[q + (w + s3) % p] == 0):
                        tp += 1
                    if (g[q + (w - s1) % p] == 0 and
                            g[q + (w - s2) % p] == 0 and
                            g[q + (w - s3) % p] == 0):
                        tm += 1
                    rm = mex((g[x + s1], g[x + s2], g[x + s3]))
                    assert (g[x] == 0) == (rm == 0)
                    if g[x] != rm:
                        ev_ok = False
                        assert g[x] == 3 and rm == 2 and g[x + s1] == 0
                assert tp == tm

                glob_ok = ev_ok and all(
                    g[x] == mex((g[x + s1], g[x + s2], g[x + s3]))
                    for x in range(q)
                )
                ca = check_cond_a(g, q, p, s1, s3)
                assert ca == ev_ok
                if ca:
                    cond_a_cnt += 1
                if ev_ok:
                    rev_ev_cnt += 1
                if glob_ok:
                    rev_glob_cnt += 1

    # Concrete global counterexample: {1, 4, 10}
    g, q, p = find_period_preperiod(1, 4, 10)
    assert q == 16 and p == 11
    assert check_cond_a(g, 16, 11, 1, 10) is True
    assert all(g[x] == mex((g[x + 1], g[x + 4], g[x + 10])) for x in range(16, 27))
    assert g[10] == 3 and mex((g[11], g[14], g[20])) == 0

    # Abstract cycle counterexample: gCyc7 on {3, 4, 6}, p = 7
    cyc = [0, 2, 0, 1, 3, 1, 2]
    buf = cyc * 3
    for r in range(7):
        assert buf[r] == mex((buf[(r - 3) % 7], buf[(r - 4) % 7], buf[(r - 6) % 7]))
        assert (buf[(r + 3) % 7] == 1) == (buf[r] == 0)
        assert buf[r] == mex((buf[(r + 3) % 7], buf[(r + 4) % 7], buf[(r + 6) % 7]))
    assert check_cond_a(buf, 0, 7, 3, 6) is False

    print(
        f"[CONJ 1] primitive triples (s3<=30): {total}/{total} PASS "
        f"(CondA=RevEv={cond_a_cnt}, RevGlob={rev_glob_cnt}, "
        f"witnesses {{1,4,10}} & gCyc7 PASS)"
    )


def verify_conjecture2() -> None:
    pairs = 0
    for m in range(1, 21):
        for delta in range(1, 21):
            s1, s2, s3 = m, m + delta, 2 * m + delta
            g, q, p = find_period_preperiod(s1, s2, s3)
            assert q == 0
            for x in range(p + s3 + 5):
                assert g[x] == mex((g[x + s1], g[x + s2], g[x + s3]))
            assert check_cond_a(g, 0, p, s1, s3)
            pairs += 1
    print(f"[CONJ 2] additive family {{m, m+delta, 2m+delta}} (1<=m,delta<=20): {pairs}/{pairs} PASS")


def compute_pass_nim(s1: int, s2: int, s3: int, n: int) -> tuple[list[int], list[int], list[int]]:
    g0 = compute_vwall3(s1, s2, s3, n)
    g1 = [0] * n
    h1 = [0] * n
    h1[0] = mex((g0[0],))
    for x in range(1, n):
        opts_g = [g0[x]]
        opts_h = [g0[x]]
        for s in (s1, s2, s3):
            if x >= s:
                opts_g.append(g1[x - s])
                opts_h.append(h1[x - s])
        g1[x] = mex(opts_g)
        h1[x] = mex(opts_h)
    return g0, g1, h1


def fam_a_per(n: int, r: int) -> int:
    if r < 2 * n - 4:
        return 2 + (r % 2)
    if r == 2 * n - 4:
        return 0
    if r == 2 * n - 3:
        return 1
    if r == 2 * n - 2:
        return 2
    if r < 4 * n - 4:
        return r % 2
    if r == 4 * n - 4:
        return 2
    if r == 4 * n - 3:
        return 3
    if r == 4 * n - 2:
        return 0
    return 3


def fam_a_g1_closed(n: int, k: int) -> int:
    if k == 0:
        return 0
    if k == 1:
        return 2
    if k < 2 * n + 1:
        return (k + 1) % 2
    if k == 2 * n + 1:
        return 4
    if k == 2 * n + 2:
        return 0
    if k < 4 * n + 1:
        return 2 + (k + 1) % 2
    if k == 4 * n + 1:
        return 0
    if k == 4 * n + 2:
        return 1
    if k == 4 * n + 3:
        return 3
    if k < 6 * n + 1:
        return (k + 1) % 2
    if k == 6 * n + 1:
        return 2
    if k == 6 * n + 2:
        return 3
    if k == 6 * n + 3:
        return 0
    if k == 6 * n + 4:
        return 4
    return fam_a_per(n, (k - (6 * n + 5)) % (4 * n))


def verify_conjecture3() -> None:
    split_checks = 0
    fam_a_ok = fam_b_ok = fam_c_ok = 0
    cex_a = cex_b = cex_c = 0
    for a in range(1, 5):
        for n in range(1, 11):
            # Family (a): {a, 2na, (2n+1)a}
            s1, s2, s3 = a, 2 * n * a, (2 * n + 1) * a
            period = 4 * n * a
            thr = a * (6 * n + 4) + 1
            xmax = thr + 2 * period + s3 + 5
            nlen = xmax + period + s3 + 5
            g0, g1, _ = compute_pass_nim(s1, s2, s3, nlen)
            _, bg1, bh1 = compute_pass_nim(1, 2 * n, 2 * n + 1, nlen // a + 3)
            for x in range(nlen):
                assert g1[x] == (bg1[x // a] if x % a == 0 else bh1[x // a])
                split_checks += 1
            if n >= 3:
                for k in range(nlen // a + 3):
                    assert bg1[k] == fam_a_g1_closed(n, k)
                    assert bh1[k] == ((k + 1) % 2) + 2 * ((k // (2 * n)) % 2)
                assert g1[a * (6 * n + 4)] == 4
                for x in range(thr, xmax + 1):
                    assert g1[x] < 4
                    assert g0[x] == mex((g0[x + s1], g0[x + s2], g0[x + s3]))
                    assert g1[x] == mex((g1[x - s1], g1[x - s2], g1[x - s3]))
                    assert g1[x] == mex((g1[x + s1], g1[x + s2], g1[x + s3]))
                    assert g1[x + period] == g1[x]
                fam_a_ok += 1
            elif n == 1:
                for k in range(nlen // a + 3):
                    eg = 0 if k == 0 else (2 if k == 1 else (1 if k == 2 else (4 if k == 3 else (k + 3) % 4)))
                    assert bg1[k] == eg and bh1[k] == ((k + 1) % 2) + 2 * ((k // 2) % 2)
                for x in range(thr, xmax + 1):
                    assert g1[x] < 4
                    assert g0[x] == mex((g0[x + s1], g0[x + s2], g0[x + s3]))
                    assert g1[x] == mex((g1[x - s1], g1[x - s2], g1[x - s3]))
                    assert g1[x] == mex((g1[x + s1], g1[x + s2], g1[x + s3]))
                    assert g1[x + period] == g1[x]
                fam_a_ok += 1
            elif n == 2:
                x = 18 * a
                assert x >= a * 16 + 1
                assert g1[x] == 4
                assert mex((g1[x - s1], g1[x - s2], g1[x - s3])) == 0
                assert mex((g1[x + s1], g1[x + s2], g1[x + s3])) == 3
                cex_a += 1

            # Family (b): {a, (2n+1)a, (2n+3)a}
            s1, s2, s3 = a, (2 * n + 1) * a, (2 * n + 3) * a
            period = 2 * a
            thr = a * (2 * n + 3) + 1
            xmax = thr + 4 * period + s3 + 5
            nlen = xmax + period + s3 + 5
            g0, g1, _ = compute_pass_nim(s1, s2, s3, nlen)
            _, bg1, bh1 = compute_pass_nim(1, 2 * n + 1, 2 * n + 3, nlen // a + 3)
            for x in range(nlen):
                assert g1[x] == (bg1[x // a] if x % a == 0 else bh1[x // a])
                split_checks += 1
            if n >= 2:
                for k in range(nlen // a + 3):
                    eg = 0 if k == 0 else (2 if k in (1, 2 * n + 1, 2 * n + 3) else (k + 1) % 2)
                    assert bg1[k] == eg and bh1[k] == (k + 1) % 2
                assert all(v < 4 for v in g1)
                for x in range(thr, xmax + 1):
                    assert g0[x] == mex((g0[x + s1], g0[x + s2], g0[x + s3]))
                    assert g1[x] == mex((g1[x - s1], g1[x - s2], g1[x - s3]))
                    assert g1[x] == mex((g1[x + s1], g1[x + s2], g1[x + s3]))
                    assert g1[x + period] == g1[x]
                fam_b_ok += 1
            elif n == 1:
                x = 6 * a
                assert x >= 5 * a + 1 and g1[x] == 1
                assert mex((g1[x - s1], g1[x - s2], g1[x - s3])) == 0
                cex_b += 1

            # Family (iii)/(c): {a, (2n+1)a, (2n+5)a}
            s1, s2, s3 = a, (2 * n + 1) * a, (2 * n + 5) * a
            period = 2 * a
            thr = a * (2 * n + 5) + 1
            xmax = thr + 4 * period + s3 + 5
            nlen = xmax + period + s3 + 5
            g0, g1, _ = compute_pass_nim(s1, s2, s3, nlen)
            _, bg1, bh1 = compute_pass_nim(1, 2 * n + 1, 2 * n + 5, nlen // a + 3)
            for x in range(nlen):
                assert g1[x] == (bg1[x // a] if x % a == 0 else bh1[x // a])
                split_checks += 1
            if n != 2:
                for k in range(nlen // a + 3):
                    eg = 0 if k == 0 else (2 if k in (1, 2 * n + 1, 2 * n + 5) else (k + 1) % 2)
                    assert bg1[k] == eg and bh1[k] == (k + 1) % 2
                assert all(v < 4 for v in g1)
                for x in range(thr, xmax + 1):
                    assert g0[x] == mex((g0[x + s1], g0[x + s2], g0[x + s3]))
                    assert g1[x] == mex((g1[x - s1], g1[x - s2], g1[x - s3]))
                    assert g1[x] == mex((g1[x + s1], g1[x + s2], g1[x + s3]))
                    assert g1[x + period] == g1[x]
                fam_c_ok += 1
            else:
                x = 10 * a
                assert x >= 9 * a + 1 and g1[x] == 1
                assert mex((g1[x - s1], g1[x - s2], g1[x - s3])) == 0
                cex_c += 1

    print(
        f"[CONJ 3] Pass-Nim (1<=a<=4, 1<=n<=10): splits={split_checks}, "
        f"(a)={fam_a_ok}+{cex_a}cex, (b)={fam_b_ok}+{cex_b}cex, (c)={fam_c_ok}+{cex_c}cex PASS"
    )


def main() -> int:
    assert_zero_floats_ast(Path(__file__))
    print("[AST] Zero-float / integer-only AST audit PASS")
    verify_conjecture1()
    verify_conjecture2()
    verify_conjecture3()
    print("ALL PYTHON VERIFICATION CHECKS PASSED WITH 0 FAILURES.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
