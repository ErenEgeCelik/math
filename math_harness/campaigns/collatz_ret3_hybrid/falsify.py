#!/usr/bin/env python3
"""Exact checks for the finite certificates used by the Ret3 hybrid proof."""

from itertools import combinations, product
from math import gcd


def affine(word):
    """Return P, Q, B for the map x -> (Q*x+B)/P."""
    p, q, b = 1, 1, 0
    for bit in word:
        if bit in (True, "1"):
            q, b = 3 * q, 3 * b + p
        else:
            assert bit in (False, "0")
        p *= 2
    return p, q, b


def digits_85():
    digits = set()
    for positions in combinations(range(8), 5):
        p, q, b = affine(i in positions for i in range(8))
        assert (p, q) == (256, 243)
        digits.add(b)
    assert (len(digits), min(digits), max(digits)) == (56, 211, 1688)
    return digits


def quotient_edges(digits, p, q):
    """An input residue selects at most one digit in these alphabets."""
    by_residue = {b % p: b for b in digits}
    assert len(by_residue) == len(digits)
    lo, hi = min(digits), max(digits)
    edges = {}
    for x in range(lo + 1, hi):
        b = by_residue.get(x % p)
        if b is None:
            continue
        carry, remainder = divmod(x - b, p)
        assert remainder == 0
        y = b + q * carry
        if lo < y < hi:
            edges[x] = (y, b, carry)
    return edges


def mixed_orbits(edges):
    orbits = set()
    for start in edges:
        seen = {}
        x = start
        while x in edges and x not in seen:
            seen[x] = len(seen)
            x = edges[x][0]
        if x in seen:
            orbit = frozenset((v, *edges[v]) for v in list(seen)[seen[x]:])
            if len({b for _, _, b, _ in orbit}) > 1:
                orbits.add(orbit)
    return orbits


def check_equal_blocks():
    digits = digits_85()
    width = max(digits) - min(digits)
    q = 243
    gap_list = [
        q * r + 256 * s
        for r, s in product(range(1, 6), repeat=2)
        if q * r + 256 * s <= width
    ]
    assert gap_list == [499, 755, 1011, 1267, 742, 998, 1254, 985, 1241, 1228, 1471]

    for m, negative in enumerate((4, 2, 1)):
        scale = 2**m
        p = 256 * scale
        divisor = p - q
        assert gcd(scale, divisor) == 1
        assert all(b % divisor for b in digits)
        splices = {
            (a, a + q * r + p * s, r, s)
            for a in digits
            for r, s in product(range(1, 6), repeat=2)
            if a + q * r + p * s in digits
        }
        assert splices == {(421, 1688, 1, negative)}

        edges = quotient_edges(digits, p, q)
        raw_edges = quotient_edges({scale * b for b in digits}, p, q)
        normalized_edges = {}
        for x, (y, b, carry) in raw_edges.items():
            if y % scale == 0:
                assert x % scale == b % scale == carry % scale == 0
                normalized_edges[x // scale] = (y // scale, b // scale, carry // scale)
        assert normalized_edges == edges

        start, seam, end = 421 + p, 421 + q, 1688 - q * negative
        assert edges[start] == (seam, 421, 1)
        assert edges[seam] == (end, 1688, -negative)
        orbits = mixed_orbits(edges)
        if m == 0:
            assert end == 716 and end % p == 204
            assert all(b % p != 204 for b in digits)
            assert not orbits
        elif m == 1:
            assert end == 1202
            assert edges[end] == (end, end, 0)
            assert not orbits
        else:
            assert (start, seam, end, divisor) == (1445, 664, 1445, 781)
            assert orbits == {frozenset({(start, *edges[start]), (seam, *edges[seam])})}
            assert {scale * x % divisor for x in (start, seam)} == {313}
        print(f"Computed pad {m} splice {start} -> {seam} -> {end}, mixed orbits {len(orbits)}")

    assert 256 * 2**3 > width
    assert 256 * 2**3 - q > max(digits)


def check_grouped_tiles():
    tiles = ("110", "1100")
    assert [affine(tile) for tile in tiles] == [(8, 9, 5), (16, 9, 5)]
    assert (9 * 3 + 5) % 8 == 0

    minima = []
    for depth in range(1, 6):
        residues = []
        for prefix in product(tiles, repeat=depth):
            p, q, b = affine("".join(prefix))
            modulus = 8 * p
            inverse = pow(q, -1, modulus)
            residue = ((3 * p - b) * inverse) % modulus
            if depth == 5:
                assert b <= 11 * p and (5053849 * q) % modulus == 1
                assert residue == (5053849 * (11 * p - b)) % modulus
            residues.append(residue)
        minima.append(min(residues))
    assert minima == [19, 507, 699, 3219, 98299]

    maxima = []
    expected_limits = (4, 9, 14, 19, 24, 29, 34, 39, 43, 48, 53, 58, 63)
    for e, a_limit in enumerate(expected_limits, start=1):
        assert 8 ** (a_limit + 1) * 16**e < 9 ** (a_limit + 1 + e)
        caps = []
        geom = (16 ** (e - 1) - 9 ** (e - 1)) // 7
        for a in range(a_limit + 1):
            p, q, b = affine("1100" * (e - 1) + "110" * a + "1100")
            assert p > q and (p, q) == (8**a * 16**e, 9 ** (a + e))
            shift = 360 * 9**a * geom + 40 * 8**a * 16 ** (e - 1)
            assert shift == b + 5 * (p - q)
            assert shift < 93002 * (p - q)
            caps.append(b // (p - q))
        assert max(caps) == caps[-1]
        maxima.append(caps[-1])
    assert maxima == [20, 70, 182, 437, 1047, 2642, 7637, 33705, 4709,
                      9598, 19904, 42283, 92996]
    assert max(maxima[:12]) == 42283 and max(maxima) < minima[-1]
    print(f"Computed five-tile lower bound {minima[-1]}, grouped upper bound {max(maxima)}")


def check_cycle(world):
    """Test the target affine closure condition in each cycle failure world."""
    p, q, b = affine(world["word"])
    delta = p - q
    if delta <= 0:
        return True, f"positive closure requires P-Q>0, got {delta}"
    remainder = b % delta
    return remainder != 0, f"B={b}, P-Q={delta}, remainder={remainder}"


if __name__ == "__main__":
    check_equal_blocks()
    check_grouped_tiles()
    print("SURVIVED")
