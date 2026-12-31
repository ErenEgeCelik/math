#!/usr/bin/env python3
"""Exact checks adapted from tasks/v5_two_run_laurent/explore_two_run.py. Run without -O."""
from collections import Counter
from functools import cache
from itertools import product
from math import gcd


def triple(w, mult=3):
    """Read bits in chronological order, independently of the block formulas."""
    if len(w) > 512:
        mid = len(w)//2
        p, q, z = triple(w[:mid], mult)
        t, u, h = triple(w[mid:], mult)
        return p*t, q*u, u*z+p*h
    p = q = 1
    z = 0
    for bit in w:
        if bit == "1":
            z = mult*z + p
            q *= mult
        else:
            assert bit == "0"
        p *= 2
    return p, q, z


@cache
def suffix(gs):
    assert gs and min(gs) >= 1
    w = "".join("1" + "0"*g for g in gs)
    t, u, z = triple(w)
    h, rem = divmod(t-u+z, 2)
    assert rem == 0 and h % 2 == 1 and 0 < h <= t-u
    return w, t, u, h


def long_runs(w):
    return (w + w[:2]).count("011")


def check_cycle(world):
    """Harness adapter. Distinguish sign, exact closure and grammar coverage."""
    w = world["word"]
    p, q, z = triple(w, world["mult"])
    assert (p-q, z) == (world["D"], world["B"])
    if world["kind"] == "real_cycle_world":
        assert world["d"]*z == (p-q)*world["start"]
    p, q, z = triple(w)
    d = p-q
    r = z % abs(d)
    return (d < 0 or r != 0,
            f"3n+1 D={d}, B mod |D|={r}, long runs={long_runs(w)}")


def orbit(x, length, offset=1):
    path = [x]
    bits = ""
    for _ in range(length):
        bits += str(x % 2)
        x = (3*x+offset)//2 if x % 2 else x//2
        path.append(x)
    return bits, path


def controls():
    for x, w, expected in [(5, "110", (-1, 5)), (17, "11110111000", (-139, 2363))]:
        bits, path = orbit(x, len(w), -1)
        neg_bits, neg_path = orbit(-x, len(w))
        assert bits == neg_bits == w and path[-1] == x
        assert neg_path == [-y for y in path]
        p, q, z = triple(w)
        assert (p-q, z) == expected and z == (q-p)*x
        for i, y in enumerate(path[:-1]):
            assert triple(w[i:]+w[:i])[2] == (q-p)*y
        print("signed", -x, w, p-q, z, "runs", long_runs(w))
    assert inspect(3, (1,), 2, (3,), Counter(), True) == (-139, 139, 695)
    assert triple("11100011110") == (2048, 2187, 5699)
    assert 5699 == 139*41
    for start, dst, length, residue in [(20, 9, 8, 5), (92, 47, 54, 76056846052237)]:
        bits, path = orbit(dst, length-1)
        assert path[-1] == start
        w = "0"+bits
        p, q, z = triple(w)
        assert p > q and z % (p-q) == residue
        assert (p-q)*start-z == (2*dst-start)*q
        print("surgery", start, "D", p-q, "residue", residue, "runs", long_runs(w))


def minimum_check():
    # Check the same first-drop certificate as Lean, and the independent
    # residue-class reduction from the source argument.
    for x in range(3, 191):
        assert min(orbit(x, 59)[1]) < x
    assert min(orbit(27, 58)[1]) == 27
    # Each prefix is an entire residue class with an affine descent.
    survivors = {x for x in range(3, 192, 4) if x % 3}
    for w, r in [("1100", 3), ("11010", 11), ("11100", 23), ("1101100", 59)]:
        p, q, z = triple(w)
        assert orbit(r, len(w))[0] == w and q*r+z < p*r and q < p
        survivors = {x for x in survivors if x % p != r}
    assert len(survivors) == 14
    for start, steps, end in [(7, 7, 5), (79, 8, 76), (95, 8, 91),
                              (127, 15, 77), (31, 56, 23)]:
        _, path = orbit(start, steps)
        assert path[-1] == end
        survivors.difference_update(x for x in path[:-1] if x > end)
    assert not survivors and (3*191+1)**5 < 256*191**5


def degree(o):
    n = 36
    while 2*o*(10*n+1) > 1 << n:
        assert 4800*n*(10*n+1) < 1 << n
        n *= 6
    return n


def separators():
    # Fixed integer comparisons in the proof. No word or exponent table.
    for p, q, u in [(84, 53, 479), (1054, 665, 22900)]:
        assert (u-1)*3**q <= u*2**p < u*3**q
    assert 84*41+1 == 53*65 and gcd(84, 53) == 1
    assert 4*(479-40)*47**53 > 479*48**53
    assert 2*(479-90)*111**53 > 479*112**53
    assert 2*(22900-5000)*(4096-665) > 22900*4096
    assert 2*(22900-1500)**10*(65536-665) > 22900**10*65536
    assert 112*3**6 < 2**17 and 112*9 < 1024
    assert 4800*36*361 < 2**36
    assert 432**2 < 2**18 and 3**6*4**7*5**4 < 2**33
    for m in (36, 216, 1296):
        last = (1 << m)//(2*(10*m+1))
        assert degree(last) == m and degree(last+1) == 6*m
        assert (2*(last+1)//5)//3 >= 52*(6*m)+5
    print("minimum, separators and three degree transitions OK")


def power_grid(limit):
    counts = Counter()
    q = 1
    for o in range(1, limit+1):
        q *= 3
        l = q.bit_length()
        p = 1 << l
        if 5*l >= 8*o:
            continue
        if o <= 40:
            t = 48
        elif o <= 90:
            t = 112
        elif o <= 5000:
            t = 4096
        elif o < 15000:
            t = 65536
        else:
            n = degree(o)
            assert (2*o-l)//3 >= 52*n+5
            assert (p-q) << (52*n+5) >= p
            counts["Laurent"] += 1
            continue
        assert (p-q)*t >= p
        counts[t] += 1
    print("nearest powers", limit, "by threshold", dict(counts))


def cuts(w, p, q, z):
    d = p-q
    initial = z
    for i, bit in enumerate(w):
        assert triple(w[i:]+w[:i]) == (p, q, z)
        assert (z % abs(d) == 0) == (initial % abs(d) == 0)
        z, rem = divmod(3*z+d if bit == "1" else z, 2)
        assert rem == 0
    assert z == initial


def inspect(a, gs, b, hs, counts, all_cuts=False):
    u, t, f, h = suffix(gs)
    v, r, g, j = suffix(hs)
    x, y = "1"*a + u, "1"*b + v
    p, q, z = triple(x+y)
    d = p-q
    na = 3**b*g*h + (t << b)*j
    nb = 3**a*f*j + (r << a)*h
    assert (p, q) == ((t*r) << (a+b), 3**(a+b)*f*g)
    assert d+z == na << (a+1) and d+triple(y+x)[2] == nb << (b+1)
    assert (t*nb << b) == 3**a*f*na + h*d
    assert (r*na << a) == 3**b*g*nb + j*d
    assert na % 2 and nb % 2 and long_runs(x+y) == 2
    assert gcd(z, abs(d)) == gcd(na, abs(d)) == gcd(nb, abs(d))
    if all_cuts:
        cuts(x+y, p, q, z)
        counts["all_cuts_words"] += 1
    o, l = a+b+len(gs)+len(hs), len(x)+len(y)
    s = a+b
    e = sum(gs)+sum(hs)-len(gs)-len(hs)
    assert 2*o-l == s-e
    bound = min((1 << a)+(1 << b), 3**min(a, b))
    assert bound << (s//3) <= 1 << s
    if s >= 17:
        assert 112*bound <= 1 << s
    # Exact threshold for using the frozen gap via one projected numerator.
    assert (na << s < p << e) == (na < (t*r << e))
    assert na < 3**b*t*r and nb < 3**a*t*r
    counts["words"] += 1
    if d < 0:
        counts["negative_D"] += 1
        counts["signed_closures"] += int(z % -d == 0)
        return d, na, nb
    assert z % d
    # Take the strongest integer floors available at the two rational starts.
    r1, r2 = (na << a)//d, (nb << b)//d
    if min(r1, r2) >= 1:
        assert r1*r2*d < (r1+r2)*p
    if min(r1, r2) >= 96:
        assert 48*d < p
    counts["positive_D"] += 1
    counts["direct_miss"] += min(na, nb) >= d
    if 5*l >= 8*o:
        return d, na, nb
    counts["strip"] += 1
    counts["frozen_miss"] += min(na, nb) >= (t*r << e)
    counts["strip_direct_miss"] += min(na, nb) >= d
    assert 5*s > 2*o
    # When both projections miss, both rational starts reach their run floors.
    # This checks the necessary bounds even without assuming integrality.
    if min(na, nb) >= d:
        if s >= 17:
            assert 112*d < p
        assert (d << (s//3)) < p
        assert d*(1 << s) < p*((1 << a)+(1 << b))
        assert d*(1 << s) < p*3**min(a, b)
        assert o <= 40 and min(na << (a+1), nb << (b+1)) < 192*d
    return d, na, nb


def grids():
    assert inspect(4, (1,)*5, 3, (1,)*5, Counter(), True) == (5077565, 11522093, 28168327)
    short = [gs for m in range(1, 4) for gs in product(range(1, 4), repeat=m)]
    mixed = [(1,)*m for m in (1, 4, 9, 16, 32, 64)] + [
        (2,), (8,), (37,), (1, 2)*8, (3, 1, 1)*9, (1,)*47+(17,)]
    for name, gaps, top in [("short", short, 6), ("mixed", mixed, 12)]:
        counts = Counter()
        for a, b in product(range(1, top+1), repeat=2):
            for gs, hs in product(gaps, repeat=2):
                inspect(a, gs, b, hs, counts, name == "short" and max(a, b) <= 3)
        print(name, dict(counts))
    counts = Counter()
    for o in (17, 29, 41, 53, 90, 91, 665, 5000, 5001, 14999, 15000, 50000):
        l = (3**o).bit_length()
        for e in (0, 1, o//8):
            s = 2*o-l+e
            m = o-s
            for b in sorted({1, s//3, s//2, s-1}):
                for i in sorted({1, m//2, m-1}):
                    inspect(s-b, (1,)*(i-1)+(1+e,), b, (1,)*(m-i), counts)
    print("near powers", dict(counts))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    controls()
    minimum_check()
    separators()
    power_grid(20000)
    grids()
