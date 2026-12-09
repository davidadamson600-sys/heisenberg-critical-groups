"""Independent small examples. These computations are not premises of the Lean proof."""
from itertools import product
from math import comb


def layers(p, t):
    # Start from the reduced matrix, with the root deleted. Work modulo p^4.
    n = p**3 - 1
    def index(x, y, z):
        return ((x % p) * p + y % p) * p + z % p - 1
    r = [[0] * n for _ in range(n)]
    for x, y, z in product(range(p), repeat=3):
        u = index(x, y, z)
        if u < 0:
            continue
        r[u][u] = 6
        for v in (index(x+1, y, z), index(x, y+1, z+x), index(x+1, y+1, z+x+t)):
            if v >= 0:
                r[u][v] = r[v][u] = -1
    out = []
    for j in range(4):
        # A unit pivot splits off one unit factor by invertible row/column operations.
        # After all such pivots, divide the residual block by p and repeat.
        modulus = p**(4-j)
        before = len(r)
        k = 0
        while k < before:
            pivot = next(((a, b) for a in range(k, before) for b in range(k, before)
                          if r[a][b] % p), None)
            if pivot is None:
                break
            a, b = pivot
            r[k], r[a] = r[a], r[k]
            if b != k:
                for row in r:
                    row[k], row[b] = row[b], row[k]
            inv = pow(r[k][k], -1, modulus)
            nz = [(i, u) for i, u in enumerate(r[k]) if i > k and u % modulus]
            for row in r[k+1:]:
                mul = row[k] * inv % modulus
                if mul:
                    for i, u in nz:
                        row[i] = (row[i] - mul*u) % modulus
            k += 1
        out.append(k)
        r = [[v // p for v in row[k:]] for row in r[k:]]
    if r:
        raise ValueError("a factor remains divisible by p^4")
    return tuple(out[1:])


def transfer(p, t):
    # Polynomial row vectors in (Z/p^3)[Z]/(Z^p - 1), as in section 8.
    m = p**3
    def step(u, v, x):
        a = [(6*u[i] - u[(i-x) % p] - u[(i+x) % p] - v[i] - v[(i+x-1+t) % p]) % m
             for i in range(p)]
        b = [(u[i]+u[(i-x-t) % p]) % m for i in range(p)]
        return a, b
    one, zero = [1] + [0]*(p-1), [0]*p
    u, v, a, b = one, zero, zero, one
    for x in range(p):
        u, v = step(u, v, x)
        a, b = step(a, b, x)
    d = [(i+j) % m for i, j in zip(u, b)]
    d[0] -= 4
    def valuation(n):
        j = 0
        while n and n % p == 0:
            n //= p
            j += 1
        return j if n else 3
    cs = [sum(comb(i, j)*(d[i]-d[-1]) for i in range(j, p-1)) % m for j in range(p-1)]
    order, j = min((j + (p-1)*valuation(c), j) for j, c in enumerate(cs))
    if order >= 3*(p-1):
        raise ValueError("insufficient precision")
    return j, cs[j], order


def main():
    for p in (5, 7):
        for t in range(p):
            actual = layers(p, t)
            predicted = ((13, 15, 2) if t in (2, 4) else (19, 7, 2)) if p == 5 else (41, 3, 10)
            if actual != predicted:
                raise ValueError((p, t, actual, predicted))
            print(f"Reduced presentation at p={p}, t={t} gives {actual}.")
    data = [(5, 0, 2, 80, 6), (5, 2, 0, 100, 8), (5, 3, 2, 40, 6),
            (7, 0, 2, 329, 8), (7, 2, 2, 210, 8), (7, 3, 2, 21, 8),
            (7, 4, 2, 105, 8), (19, 4, 6, 4427, 24)]
    for p, t, j, c, order in data:
        actual = transfer(p, t)
        if actual != (j, c, order) or transfer(p, (1-t) % p) != actual:
            raise ValueError((p, t, actual))
        print(f"Transfer at p={p}, t={t} and its reflection gives {actual}.")
    print("All 12 small groups and all eight transfer rows match.")


if __name__ == "__main__":
    main()
