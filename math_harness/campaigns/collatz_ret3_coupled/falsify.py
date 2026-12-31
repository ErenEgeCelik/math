"""Independent integer checks for the eleven Ret3Coupled targets."""

from itertools import combinations, product
from math import gcd


def digit(word):
    # Scan from the other end than the recursive Lean definition.
    b = 0
    for i, bit in enumerate(word):
        if bit == "1":
            b = 3 * b + (1 << i)
    return b


def numerator(p, q, digits):
    n = len(digits)
    return sum(b * p**i * q**(n - i - 1) for i, b in enumerate(digits))


def divides(d, n):
    return n == 0 if d == 0 else n % d == 0


def edge_excludes(p, q, gap):
    return all((gap - j * p) % q for j in range(1, (gap - 1) // p + 1))


def check_arithmetic():
    for p, q, n in product(range(10), range(10), range(9)):
        g = numerator(p, q, [1] * n)
        assert (p - q) * g == p**n - q**n
        assert divides(g, max(0, p**n - q**n))

    checked = integral = boundary = sharp = 0
    for p in range(2, 10):
        for q in range(1, p):
            for a in range(30):
                if (a + p) % (p - q) == 0:
                    assert divides(p**2 - q**2, numerator(p, q, [a, a + p + q]))
                    sharp += 1
            if gcd(p, q) != 1:
                continue
            for n in range(2, 7):
                g = numerator(p, q, [1] * n)
                for gap in range(1, p * q + p + q + 1):
                    excluded = edge_excludes(p, q, gap)
                    for bs in product((3, 3 + gap), repeat=n):
                        if min(bs) == max(bs):
                            continue
                        checked += 1
                        boundary += gap == p * q
                        if divides(g, numerator(p, q, bs)):
                            integral += 1
                            assert gap >= p + q and not excluded
                            if gap <= p * q:
                                assert gap % (p + q) == 0
                                assert all(bs[i - 1] != b for i, b in enumerate(bs))
            for n in range(1, 5):
                g = numerator(p, q, [1] * n)
                for bs in product(range(0, p + q), repeat=n):
                    checked += 1
                    assert min(bs) == max(bs) or numerator(p, q, bs) % g
    assert numerator(8, 3, [2, 13]) == 110 == 2 * (8**2 - 3**2)
    assert integral and boundary and sharp
    print(f"Abstract lists {checked}, inclusive PQ boundary {boundary}, "
          f"mixed integral two-digit lists {integral}, sharp witnesses {sharp}")


def check_blocks(blocks, p, q):
    w = "".join(blocks)
    n = len(blocks)
    assert all(1 << len(b) == p and 3**b.count("1") == q for b in blocks)
    assert 1 << len(w) == p**n and 3**w.count("1") == q**n
    b = digit(w)
    assert b == numerator(p, q, list(map(digit, blocks)))
    return divides(p**n - q**n, b)


def check_families():
    words = [f"{i:08b}" for i in range(256) if bin(i).count("1") == 5]
    pairs = wide = narrow = edge = 0
    survivors = []
    for u, v in combinations(sorted(words, key=digit), 2):
        gap = digit(v) - digit(u)
        assert 0 < gap <= 256 * 243 and gap % 499
        pairs += 1
        if gap >= 256:
            wide += 1
            narrow += gap < 499
            if edge_excludes(256, 243, gap):
                edge += 1
            else:
                survivors.append((digit(u), digit(v)))
        for n in range(2, 5):
            for ws in product((u, v), repeat=n):
                if u in ws and v in ws:
                    assert not check_blocks(ws, 256, 243)
    assert (len(words), pairs, wide, narrow, edge) == (56, 1540, 755, 421, 754)
    assert survivors == [(421, 1688)]
    print(f"8-bit pairs {pairs}, wide {wide}, wide below 499 {narrow}, "
          f"wide excluded by edge {edge}, edge survivor {survivors}")

    alphabet = ("11110100", "11110010", "10110101")
    assert list(map(digit, alphabet)) == [227, 259, 485]
    small = padded = 0
    for n in range(2, 9):
        for ws in product(alphabet, repeat=n):
            if alphabet[0] in ws and alphabet[-1] in ws:
                assert not check_blocks(ws, 256, 243)
                small += 1
    for m in range(17):
        u, v = ("0" * m + b for b in ("11111000", "00011111"))
        p = 256 << m
        assert (digit(u), digit(v)) == (211 << m, 1688 << m)
        assert gcd(p, 243) == 1 and edge_excludes(p, 243, digit(v) - digit(u))
        for n in range(2, 10):
            for ws in product((u, v), repeat=n):
                if u in ws and v in ws:
                    assert not check_blocks(ws, p, 243)
                    padded += 1
    print(f"Width-258 lists {small}, padded lists {padded} (m = 0..16)")


def check_cycle(world):
    """Detect joint failure with both marginal classes feasible, or bad slope."""
    w = world["word"]
    n, o = len(w), w.count("1")
    d = (1 << n) - 3**o
    if not o or d <= 0:
        return True, f"no positive start (O={o}, D={d})"
    base = 3**o - (1 << o)
    lo, hi = (base + d - 1) // d, (base << (n - o)) // d
    if lo > hi:
        return True, "empty integer interval"
    for r in range(n):
        rot = w[r:] + w[:r]
        for k in range(1, n - 1):
            s = rot[:k]
            a = 1 << k
            u = -digit(s) * pow(3, -s.count("1"), a) % a
            if lo + (u - lo) % a > hi:
                continue
            for j in range(1, n - k):
                t = rot[-j:]
                c = 3**t.count("1")
                if c == 1:
                    continue
                v = digit(t) * pow(2, -j, c) % c
                if lo + (v - lo) % c > hi:
                    continue
                joint = u + a * ((v - u) * pow(a, -1, c) % c)
                first = lo + (joint - lo) % (a * c)
                if first > hi:
                    return True, f"rotation {r}, cuts {k}/{j}, first {first} > {hi}"
    return False, "no joint obstruction"


def check_crt():
    cuts = 0
    for n in range(1, 13):
        for bits in product("01", repeat=n):
            w = "".join(bits)
            o, b = w.count("1"), digit(w)
            d = (1 << n) - 3**o
            base = 3**o - (1 << o)
            assert base <= b <= base << (n - o)
            if d <= 0 or not b or b % d:
                continue
            x = b // d
            assert not check_cycle({"word": w})[0]
            for k in range(n + 1):
                for j in range(n - k + 1):
                    s, t = w[:k], w[n - j:]
                    assert (3**s.count("1") * x + digit(s)) % (1 << k) == 0
                    assert (x << j) >= digit(t)
                    assert ((x << j) - digit(t)) % 3**t.count("1") == 0
                    cuts += 1
    assert cuts
    controls = {
        "3n-1_5": "110", "3n-1_17": "11110111000",
        "3n+5_19": "11100", "3n+5_23": "11010", "3n+7_5": "1100",
        "5n+1_13": "1110000", "5n+1_17": "1100100", "S20": "01011101",
        "N92": "011110101101110111101001110110111111001111000101010001",
    }
    for name, w in controls.items():
        rejected, detail = check_cycle({"word": w})
        assert rejected, (name, detail)
        if name == "S20":
            assert detail.endswith("182 > 129")
        if name == "N92":
            assert detail.endswith("28697906 > 13077366")
    # A necessary test alone does not characterize cycles.
    assert not check_cycle({"word": "00011"})[0] and digit("00011") % 23
    print(f"CRT valid cuts {cuts}, cycle/surgery controls {len(controls)}/9 BREAKS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check_arithmetic()
    check_families()
    check_crt()
