"""Exact sample checks of the matching map in Theorem 6.1.

All points are on an integer grid. The denominator of the map is carried
as a single integer. The proof of the continuum statement is in the paper.
"""
from itertools import permutations, product, combinations


def min_sq(points, side):
    return min(sum(min((a-b) % side, (b-a) % side)**2 for a, b in zip(p, q))
               for p, q in combinations(points, 2))


def nearest_axis(delta, side):
    """All nearest projections of coordinate errors, scaled by K.

    A common translation eliminates the mean. At a minimum each adjusted
    error is within side/2 of the mean, by varying its lift at fixed mean.
    The lifts are consequently obtained by cutting one period in sorted
    residue order, including possible ties. Exhaust all binary shifts.
    """
    k = len(delta)
    values = [x % side for x in delta]
    best, projections = None, set()
    for add in product((0, side), repeat=k):
        y = [a+b for a, b in zip(values, add)]
        u = sum(y)
        e = tuple(k*a-u for a in y)
        cost = sum(a*a for a in e)
        if best is None or cost < best:
            best, projections = cost, {e}
        elif cost == best:
            projections.add(e)
    return best, projections


def check(x, side, step):
    d, k = len(x[0]), len(x)
    grid = list(product(range(0, side, step), repeat=d))
    anchor = (0,)*d
    assignments = list(permutations(x))
    axes = {}
    times = [(1, 2), (1, 3), (3, 4)]
    images = [set() for _ in times]
    strict, tied = 0, 0
    sigma2 = min_sq(x, side)
    for rest in product(grid, repeat=k-1):
        y = (anchor,) + rest
        b2 = min_sq(y, side)
        cost, opt = None, set()
        for p in assignments:
            total, coords = 0, []
            for j in range(d):
                delta = tuple((q[j]-r[j]) % side for q, r in zip(y, p))
                if delta not in axes:
                    axes[delta] = nearest_axis(delta, side)
                e, vectors = axes[delta]
                total += e
                coords.append(vectors)
            if cost is None or total < cost:
                cost, opt = total, set()
            if total == cost:
                opt.update(product(*coords))
        if len(opt) > 1:
            tied += 1
            continue
        strict += 1
        err, = opt
        for i, (num, den) in enumerate(times):
            scale = k * den
            z = [tuple((scale*a[j]-(den-num)*err[j][r]) % (side*scale)
                       for j in range(d)) for r, a in enumerate(y)]
            assert min_sq(z, side*scale) >= k*k*((den-num)**2*sigma2+num*num*b2)
            # Outputs from distinct anchored inputs remain distinct
            # even after modding out a common translation.
            key = tuple((q-u) % (side*scale) for a in z[1:]
                        for q, u in zip(a, z[0]))
            assert key not in images[i]
            images[i].add(key)
    assert strict > 0 and strict + tied == len(grid)**(k-1)
    print(d, k, side, step, sigma2, strict, tied, len(times)*strict)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    print("d K period mesh spacingSquared unique tied checks")
    check([(0,), (2,), (4,), (6,)], 8, 1)
    check([(0, 0), (2, 1), (1, 4)], 6, 1)
    check([(0, 0), (4, 0), (0, 4), (4, 4)], 8, 2)
    check([(0, 0, 0), (2, 2, 0), (4, 0, 2)], 6, 2)
    print("PASS. Ties counted and excluded from the injection test.")
