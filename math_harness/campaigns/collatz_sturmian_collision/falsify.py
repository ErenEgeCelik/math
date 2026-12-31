"""Exact tests for circular exponent words. No closure oracle in the control test."""
from itertools import combinations, product
from math import gcd


def rot(w, i):
    return w[i:] + w[:i]


def numerator(w):
    b, q = 0, 1
    for e in reversed(w):
        b = q + (b << e)
        q *= 3
    return b


def mechanical(L, n):
    return tuple((i + 1) * L // n - i * L // n for i in range(n))


def a1():
    count = 0
    for n in range(2, 31):
        for L in range(n + 1, 4 * n):
            if gcd(n, L) != 1:
                continue
            w = mechanical(L, n)
            assert min(w) > 0 and sum(w) == L
            assert len({rot(w, i) for i in range(n)}) == n
            i = (1 - pow(L, -1, n)) % n
            a = L // n
            x, y = rot(w, i), rot(w, 1)
            assert i != 1 and x[:-2] == y[:-2]
            assert x[-2:] == (a, a + 1) and y[-2:] == (a + 1, a)
            assert numerator(y) - numerator(x) == 1 << (sum(x[:-2]) + a)
            count += 1
    print("A1 coprime pairs", count)


def witnesses():
    for d, states in [(-1, (5, 7)), (5, (23, 37, 29)),
                      (-5, (25, 35)), (-7, (35, 49))]:
        w = mechanical(5 if d == 5 else 3, len(states))
        for x, y, e in zip(states, rot(states, 1), w):
            assert x > 0 and x % 2 and 3 * x + d == y << e
            assert (gcd(x, abs(d)) == 1) == (d in (-1, 5))
    print("Signed witnesses -1, +5, -5, -7 passed")


def a2():
    count = 0
    for n in range(1, 8):
        for w in product((1, 2, 3), repeat=n):
            arcs = [rot(w, j)[:r] for j in range(n) for r in range(n + 1)]
            L = sum(w)
            b = max(sum(u) - L * len(u) // n for u in arcs)
            m = max(1 << L, 3 ** n)
            for u in arcs:
                k = n - len(u)
                assert 3 ** (k + 1) * numerator(u) <= len(u) * (1 << b) * m
                count += 1
    print("A2 circular arcs including both endpoints", count)


def strip(z):
    assert z > 0
    for p in (2, 3):
        while z % p == 0:
            z //= p
    return z


def check_cycle(world):
    bits = world["word"]
    cuts = [i for i, c in enumerate(bits) if c == "1"]
    w = [y - x for x, y in zip(cuts, cuts[1:] + [cuts[0] + len(bits)])]
    gap = (1 << sum(w)) - 3 ** len(w)
    nums = {numerator(rot(w, j)) for j in range(len(w))}
    small = min((strip(abs(x - y)) for x, y in combinations(nums, 2)), default=None)
    return gap <= 0 or (small is not None and small < gap), f"D={gap}, min={small}"


def check_planted5(ctrl):
    return False, f"no circular word for {ctrl['limit']} open-orbit labels"


def check_escape5n1(ctrl):
    return False, f"no closure hypothesis for {ctrl['steps']}-step prefixes"


def controls():
    # Rebuild the nine fixtures locally from the shortcut specifications.
    for name, a, d, start, override in [
        ("3n-1_5", 3, -1, 5, None), ("3n-1_17", 3, -1, 17, None),
        ("3n+5_19", 3, 5, 19, None), ("3n+5_23", 3, 5, 23, None),
        ("3n+7_5", 3, 7, 5, None), ("5n+1_13", 5, 1, 13, None),
        ("5n+1_17", 5, 1, 17, None), ("S20", 3, 1, 20, 9), ("N92", 3, 1, 92, 47)
    ]:
        x, bits = start, ""
        for _ in range(200):
            bits += str(x % 2)
            x = override if x == start and override else ((a*x+d) if x % 2 else x) // 2
            if x == start:
                break
        assert x == start
        breaks, detail = check_cycle({"word": bits})
        assert breaks, (name, detail)
        print(name, detail)
    assert not check_planted5({"limit": 1000})[0]
    assert not check_escape5n1({"steps": 40})[0]
    print("9/9 BREAKS, planted-5 and 5n+1-escape BLIND")


if __name__ == "__main__":
    a1()
    witnesses()
    a2()
    controls()
