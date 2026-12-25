"""Exact game values on small graphs, compared with both theorems. Standard library only; not part of the proof.
Usage: python3 -I exact_small.py
Covers every labelled graph on at most 6 vertices with minimum degree >= 3, and seeded random graphs on 7 to 13 vertices."""
import random
from itertools import combinations


def values(n, closed):
    """(Dominator-start value, Staller-start value) by full search over dominated sets."""
    full, memo = (1 << n) - 1, {}

    def play(done, dominator):
        if done == full:
            return 0
        key = (done, dominator)
        if key not in memo:
            nxt = {done | c for c in closed} - {done}
            memo[key] = 1 + (min if dominator else max)(play(s, not dominator) for s in nxt)
        return memo[key]

    return play(0, True), play(0, False)


def check(n, edges, tally):
    closed = [1 << v for v in range(n)]
    for u, v in edges:
        closed[u] |= 1 << v
        closed[v] |= 1 << u
    least = min(c.bit_count() for c in closed) - 1
    if least < 3:
        return
    d, s = values(n, closed)
    if 13 * d > 7 * n or 13 * s > 7 * n - 3:
        raise SystemExit(f"Theorem 3 bound violated: {n} {edges}")
    if least >= 4 and (2 * d > n or 8 * s > 4 * n - 3):
        raise SystemExit(f"Theorem 2 bound violated: {n} {edges}")
    tally[0] += 1
    tally[1] += least >= 4


def main():
    tally = [0, 0]
    for n in range(4, 7):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            check(n, [e for i, e in enumerate(pairs) if mask >> i & 1], tally)
    print("all labelled graphs, n <= 6: min degree >= 3:", tally[0], " min degree >= 4:", tally[1])
    rng, tally = random.Random(2026), [0, 0]
    for i in range(3000):
        n, low = rng.randint(7, 13), 3 + i % 2
        deg, edges = [0] * n, set()
        while min(deg) < low:
            u = min(range(n), key=lambda x: (deg[x], rng.random()))
            v = min((x for x in range(n) if x != u and (min(u, x), max(u, x)) not in edges),
                    key=lambda x: (deg[x] * (rng.random() < 0.8), rng.random()))
            edges.add((min(u, v), max(u, v)))
            deg[u] += 1
            deg[v] += 1
        check(n, sorted(edges), tally)
    print("random graphs, 7 <= n <= 13: min degree >= 3:", tally[0], " min degree >= 4:", tally[1])
    print("no violation of either theorem")


main()
