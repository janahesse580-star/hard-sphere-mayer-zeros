"""Deterministic checks of the two tree identities and the correlation bound.

Only the Python standard library is required. No optimization flag (-O).
The chromatic-polynomial and order-statistic computations use integers.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb, factorial


def require(value, msg):
    if not value:
        raise ArithmeticError(msg)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def partitions(size):
    """All set partitions as bit masks for the individual blocks."""
    if not size:
        yield ()
    else:
        top = 1 << (size - 1)
        for p in partitions(size - 1):
            yield p + (top,)
            for i, b in enumerate(p):
                yield p[:i] + (b | top,) + p[i + 1:]


def check_graphs(m):
    edges = list(combinations(range(m), 2))
    length = len(edges)
    size = 1 << length
    full = size - 1
    one = {1 << i: (a, b) for i, (a, b) in enumerate(edges)}
    fac = [factorial(k) for k in range(length + 1)]

    # [x] chi_G(x) computed by independent color classes. Each partition
    # of size k contributes [x] (x)_k = (-1)^(k-1) (k-1)!.
    coloring = [0] * size
    for p in partitions(m):
        forbidden = sum(bit for bit, (a, b) in one.items()
                        if any(block >> a & block >> b & 1 for block in p))
        coeff = (-1) ** (m - len(p))
        coeff *= fac[len(p) - 1]
        allowed = full ^ forbidden
        mask = allowed
        while True:
            coloring[mask] += coeff
            if not mask:
                break
            mask = (mask - 1) & allowed

    bfs_counts = [0] * size
    order_counts = [0] * size
    num = paths2 = siblings = cases = strict = 0
    for chosen in combinations(one, m - 1):
        tree = sum(chosen)
        if not coloring[tree]:
            continue
        adj = [[] for _ in range(m)]
        for bit in chosen:
            a, b = one[bit]
            adj[a].append((b, bit))
            adj[b].append((a, bit))
        # Tree paths are XORs of the paths from vertex zero.
        routes = [0] * m
        parent = [-1] * m
        queue = [0]
        for a in queue:
            for b, bit in adj[a]:
                if b == parent[a]:
                    continue
                parent[b] = a
                routes[b] = routes[a] | bit
                queue.append(b)
        require(len(queue) == m, "connectivity")
        level = [r.bit_count() for r in routes]
        num += 1
        paths2 += sum(comb(len(v), 2) for v in adj)
        siblings += sum(comb(parent.count(a), 2) for a in range(m))

        extra = 0
        incident = dict.fromkeys(chosen, 0)
        lengths = {}
        for c in bits(full ^ tree):
            a, b = one[c]
            path = routes[a] ^ routes[b]
            lengths[c] = path.bit_count()
            for e in bits(path):
                incident[e] |= c
            if level[a] < level[b]:
                a, b = b, a
            if level[a] == level[b] or (
                    level[a] == level[b] + 1 and parent[a] < b):
                extra |= c

        @lru_cache(maxsize=None)
        def good(r, chords):
            """Number of strict priority orders satisfying every constraint.

            Pick the largest edge. It must be a tree edge e. All incident
            path tests containing e are then satisfied. Put their chords
            back in arbitrary positions below e, explaining the factorial.
            """
            if not chords:
                return fac[r.bit_count()]
            k = r.bit_count() + chords.bit_count()
            ans = 0
            for e in bits(r):
                rem = chords & ~incident[e]
                row = k - 1
                col = r.bit_count() - 1 + rem.bit_count()
                ans += good(r ^ e, rem) * (fac[row] // fac[col])
            return ans

        @lru_cache(maxsize=None)
        def product_ratio(chords):
            if not chords:
                return 1, 1
            c = chords & -chords
            a, b = product_ratio(chords ^ c)
            return a * lengths[c], b * (lengths[c] + 1)

        chords = full ^ tree
        while True:
            graph = tree | chords
            bfs_counts[graph] += int(not (chords & extra))
            ways = good(tree, chords)
            order_counts[graph] += ways
            p, q = product_ratio(chords)
            gap = ways * q - fac[graph.bit_count()] * p
            require(gap >= 0, "correlation sign")
            if chords.bit_count() <= 1:
                require(gap == 0, "one chord")
            strict += int(gap > 0)
            cases += 1
            if not chords:
                break
            chords = (chords - 1) & ~tree
        good.cache_clear()
        product_ratio.cache_clear()
    require(num == m ** (m - 2), "tree count")
    require(paths2 == 3 * siblings, "wedge count")
    require(2 * m * siblings == num * (m - 1) * (m - 2), "sibling count")
    require(bfs_counts == coloring, "breadth-first partition")
    require(all(order_counts[g] == coloring[g] * fac[g.bit_count()]
                for g in range(size)), "random minimum spanning tree partition")
    print(m, size, sum(c > 0 for c in coloring), num, paths2, siblings, cases, strict)
    return size, cases


def rods():
    """An independent comparison with hard rods on a circle.

    For circumference L the minimum gaps have joint survival probability
    (1 - j/L)^(j-1) for j < L. Excluded volume in dimension one is 2.
    """
    cases = 0
    for length in (5, 6, 7, 9, 17, 41, 89):
        w = Fraction(length, 2)
        a = [Fraction(1)] + [
            w ** j * Fraction(length - j, length) ** (j - 1) / factorial(j)
            for j in range(1, length)]
        b = [Fraction(0)]
        for j in range(1, 2 * length + 1):
            lhs = j * a[j] if j < length else 0
            rhs = sum(k * b[k] * a[j - k] for k in range(max(1, j-length+1), j))
            b.append((lhs - rhs) / j)
            sign = (-1) ** (j - 1)
            limit = Fraction(j ** (j - 1), 2 ** (j - 1) * factorial(j))
            require(0 < sign * b[j] / w <= limit, "periodic comparison")
            if j <= length:
                require(sign * b[j] / w == limit, "coefficient stabilization")
            cases += 1
    print("exact circle coefficients", cases)


def scales():
    def B(j):
        return Fraction((j+1) ** (j-1), j ** j)
    require(B(2) ** 2 < B(3) < B(2), "exponential comparison")
    require(B(4) < B(3) == Fraction(16, 27), "third step")
    # e^(8/5) < e^2 < 9 and e^(4/5) > 1 + 4/5.
    require(9 * B(100) < B(3), "long paths")
    require(Fraction(5, 9) < B(3), "rounding")
    print("strict scale inequalities verified")


if __name__ == "__main__":
    print("vertices graphs connected trees wedges siblings cases strict")
    totals = [check_graphs(n) for n in range(2, 7)]
    print("totals (graphs, tree-chord pairs)", *map(sum, zip(*totals)))
    rods()
    scales()
    print("PASS")
