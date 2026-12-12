"""Small direct checks from the Leibniz expansion. No recurrence or imported project code."""
from itertools import permutations
from math import factorial, gcd, prod


def power_coefficients(m, max_degree):
    moves = []
    for perm in permutations(range(m)):
        inversions = sum(x > y for j, y in enumerate(perm) for x in perm[:j])
        moves.append((tuple(m*i + j for i, j in enumerate(perm)), (-1)**inversions))
    poly = {(0,) * (m*m): 1}
    for r in range(1, max_degree + 1):
        out = {}
        for old, coefficient in poly.items():
            for cells, sign in moves:
                exponents = list(old)
                for pos in cells:
                    exponents[pos] += 1
                new = tuple(exponents)
                out[new] = out.get(new, 0) + sign*coefficient
        poly = {mon: c for mon,c in out.items() if c}
        yield r, poly


def vp(n, p):
    count = 0
    while n % p == 0:
        n //= p
        count += 1
    return count


def main():
    cases = terms = 0
    for m, max_degree in [(1, 8), (2, 8), (3, 8), (4, 4)]:
        for r, poly in power_coefficients(m, max_degree):
            g = 0
            terms += len(poly)
            cases += 1
            for mon, c in poly.items():
                g = gcd(g, c*prod(factorial(n) for n in mon))
            cutoff = r - 1 + vp(factorial(r-1), 2)
            stable = 1
            for p in (2, 3, 5, 7):
                u = sum(vp(factorial(i+i//(p-1)) // factorial(i),p) for i in range(r))
                stable *= p**u
                onset = r - 1 + vp(factorial((r-1)//(p-1)), p)
                a = (r-1)//(p-1)
                if vp(g,p) > u or (m >= onset and vp(g,p) != u):
                    raise ValueError(('prime bound', m, r, p, g))
                if m < a + vp(factorial(a), p) and vp(g,p) == u:
                    raise ValueError(('necessary width', m, r, p))
            if (g == stable) != (m >= cutoff) or stable % g or g % factorial(r):
                raise ValueError(('simultaneous threshold or normalization', m,r,g,stable))
    print(cases, 'exact determinant gcds from', terms, 'nonzero divided coefficients')


if __name__ == '__main__':
    main()
