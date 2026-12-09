#!/usr/bin/env python3
"""
verify_duality.py
Zero-float exact-integer verifier for the Additive Sink-Wall Duality theorem,
unconditional Winning Ways formula, and arXiv:2601.18715v3 worked examples.
"""

import ast
import math
from pathlib import Path


def assert_zero_float_script(path: Path) -> None:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal found in {path}: {node.value}")
        if isinstance(node, ast.Div):
            raise AssertionError(f"True-division '/' found in {path}")


def p_period(m: int, delta: int) -> int:
    d = delta % (2 * m)
    if d <= m:
        return 3 * m + 2 * delta - d
    g = math.gcd(m, d)
    return (m // g) * (m + 2 * delta + d)


def d_jump(m: int, delta: int) -> int:
    q = delta // (2 * m)
    d = delta % (2 * m)
    return (q + 1) * m if d <= m else q * m + d


def n_period(m: int, delta: int) -> int:
    q = delta // (2 * m)
    d = delta % (2 * m)
    if d <= m:
        return (q + 1) * m
    return (m // math.gcd(m, d)) * (q * m + d)


def w_seq(m: int, delta: int, n: int) -> int:
    return n + m * (n // m) + (m + delta) * (n // d_jump(m, delta))


def sigma(v: int) -> int:
    if v == 0:
        return 2
    if v == 1:
        return 1
    if v == 2:
        return 0
    return v


def mex(vals: list[int]) -> int:
    for v in range(4):
        if v not in vals:
            return v
    return 3


def compute_nimbers(m: int, delta: int, max_x: int) -> tuple[list[int], list[int]]:
    s1, s2, s3 = m, m + delta, 2 * m + delta
    vw: list[int] = [0] * (max_x + 1)
    vs: list[int] = [0] * (max_x + 1)
    for x in range(max_x + 1):
        opts_w = []
        if x >= s1:
            opts_w.append(vw[x - s1])
        if x >= s2:
            opts_w.append(vw[x - s2])
        if x >= s3:
            opts_w.append(vw[x - s3])
        vw[x] = mex(opts_w)
        if x >= 1:
            opts_s = [
                vs[x - s1] if x >= s1 else 0,
                vs[x - s2] if x >= s2 else 0,
                vs[x - s3] if x >= s3 else 0,
            ]
            vs[x] = mex(opts_s)
    return vw, vs


def verify_game(m: int, delta: int) -> None:
    s1, s2, s3 = m, m + delta, 2 * m + delta
    p = p_period(m, delta)
    big_n = n_period(m, delta)
    lim = 3 * p + s3 + 2
    vw, vs = compute_nimbers(m, delta, lim)

    w_set: set[int] = set()
    n = 0
    while True:
        wn = w_seq(m, delta, n)
        if n < big_n:
            assert wn + w_seq(m, delta, big_n - 1 - n) == p - s3 - 1
        if wn > lim:
            break
        w_set.add(wn)
        n += 1

    for x in range(2 * p + 1):
        assert (vw[x] == 0) == (x in w_set)
        assert (vw[x] == 2) == ((x + s2) in w_set)
        assert vw[x + p] == vw[x]
        y_dual = p - ((x + s2) % p)
        assert vw[x] == sigma(vs[y_dual])

    for y in range(1, 2 * p + 1):
        assert vs[y + p] == vs[y]
        x_dual = (p - ((y + s2) % p)) % p
        assert vs[y] == sigma(vw[x_dual])


def main() -> None:
    assert_zero_float_script(Path(__file__).resolve())
    games = 0
    for m in range(1, 21):
        for delta in range(1, 41):
            verify_game(m, delta)
            games += 1
    print(f"Python zero-float verifier passed all {games} games (1 <= m <= 20, 1 <= delta <= 40).")

    # Worked examples from arXiv:2601.18715v3
    for name, m, delta in [("S={2,3,5}", 2, 1), ("ex:257 S={2,5,7}", 2, 3)]:
        p = p_period(m, delta)
        s1, s2, s3 = m, m + delta, 2 * m + delta
        vw, vs = compute_nimbers(m, delta, 2 * p)
        print(f"\n{name} (m={m}, delta={delta}, p={p}, N={n_period(m, delta)}):")
        print("  x mod p    :", " ".join(f"{x:2d}" for x in range(p)))
        print("  v_wall(x)  :", " ".join(f"{vw[x]:2d}" for x in range(p)))
        print("  sigma(v_s) :", " ".join(f"{sigma(vs[p - ((x + s2) % p)]):2d}" for x in range(p)))

    vw257, _ = compute_nimbers(2, 3, 25)
    pos_typo = (22 - ((w_seq(2, 3, 0) + 2) % 22)) % 22
    assert pos_typo == 20 and vw257[20] == 3
    print(f"\nSection 3 W_2 typo counterexample: S={{2,5,7}}, [-w_0 - 2]_22 = {pos_typo}, v_wall({pos_typo}) = {vw257[pos_typo]} != 2")

    vw235, vs235 = compute_nimbers(2, 1, 14)
    assert vs235[7] == 0 and vw235[14 + 3 - 7] == 1 and vw235[14 - 3 - 7] == 2
    print(f"Section 3 item 4 sign counterexample: S={{2,3,5}}, v_sink(7)={vs235[7]}, v_wall(14+3-7)={vw235[10]} != sigma(0)=2, v_wall(14-3-7)={vw235[4]}")


if __name__ == "__main__":
    main()
