#!/usr/bin/env python3
"""Exact, independent checks of the two grammars, closure and cutoff certificates."""
from itertools import groupby, product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def triple(word, multiplier=3):
    p = q = 1
    z = 0
    for bit in word:
        if bit == "1":
            z = multiplier*z + p
            q *= multiplier
        else:
            assert bit == "0"
        p *= 2
    return p, q, z


def check_cycle(world):
    """Reinterpret the bits in the positive shortcut map before testing closure."""
    word = world["word"]
    p, q, z = triple(word, world["mult"])
    assert (p-q, z) == (world["D"], world["B"])
    if world["kind"] == "real_cycle_world":
        assert (p-q)*world["start"] == world["d"]*z
    p, q, z = triple(word)
    d = p-q
    return d <= 0 or z % d != 0, f"3x+1 D={d}, B mod |D|={z % abs(d)}"


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def signed_controls():
    for start, word, expected in [(-5, "110", (-1, 5)), (-17, "11110111000", (-139, 2363))]:
        p, q, z = triple(word)
        assert (p-q, z) == expected
        x = start
        for i, bit in enumerate(word):
            assert x % 2 == int(bit)
            a, b, v = triple(word[i:] + word[:i])
            assert (a, b) == (p, q) and v == x*(p-q) and p < q
            x = step(x)
        assert x == start
        print("signed", start, "D, B", expected, "all rotations checked")
    assert triple("10") == (4, 3, 1)


def descent():
    longest = 0
    for x in range(2, 16386):
        y = x
        for i in range(1, 106):
            y = step(y)
            if y < x:
                longest = max(longest, i)
                break
        assert y < x
    assert longest == 105
    assert (3*16384+1)**5 < 256*16384**5
    print("descent 2..16385, maximum steps", longest)


def capacity(n):
    return (1 << n)//(2*(10*n+1))


def geom(p, q, m):
    return sum(p**i * q**(m-i) for i in range(m))


def cutoff(m, long_runs):
    """Return the last odd count below the first overlapping threshold."""
    p, q = 301994, 190537
    if (3**m).bit_length()*q < p*m:
        p, q = (3**m).bit_length(), m
    assert 3**q < 2**p
    b = (m-1).bit_length()
    a, c = geom(p, q, m), q**m
    if long_runs:
        a, c = 5*a, 2*c
    n = 36
    while a*(52*6*n+5+b) > (capacity(n)+1)*c:
        n *= 6
    assert 12*(capacity(n)+1) <= capacity(6*n)+1
    assert a*(52*36*n+5+b) <= (capacity(6*n)+1)*c
    upper = (a*(52*n+5+b)-1)//c
    assert upper*c < a*(52*n+5+b) <= (upper+1)*c
    assert upper <= capacity(n)
    return n, upper


def separators():
    assert 3**17 < 2**27 and geom(27, 17, 3) == 1477*17
    assert 1477*7 <= 36*289 and 3*2**11 < 8192
    assert 128**5 * 243 < 127**5 * 256
    for p, q, u, n, t in [(1054, 665, 22900, 5000, 2**11),
                           (50508, 31867, 137000, 28154, 2**18)]:
        assert (u-1)*3**q <= u*2**p < u*3**q
        assert u*t < 2*(u-n)*(t-q)
    assert 15*(52*216+5) <= capacity(36)+1
    assert 28155 == 15*(52*36+5)
    power = 1
    for o in range(1, 28156):
        power *= 3
        p = 1 << power.bit_length()  # smallest admissible power of two
        k = 11 if o <= 5000 else (2*o//5+1)//6
        assert p <= (p-power) << k
    assert cutoff(1, False) == (36, 1876)
    assert cutoff(3, True) == (36, 23943)
    assert cutoff(68, False) == (216, 767510338524423429)
    grid = [1, 2, 3, 16, 17, 18, 19, 32, 68, 100, 256]
    for m in grid:
        for long_runs in (False, True):
            cutoff(m, long_runs)
    print("both separators, nearest powers through 28155 and", 2*len(grid), "cutoffs")


def inspect(word):
    """Check local bounds and every cut independently of the Lean walk proof."""
    p, q, z = triple(word)
    d = p-q
    cut = (word+word).index("01")+1
    w = word[cut:]+word[:cut]
    runs = [len(list(g)) for _, g in groupby(w)]
    assert len(runs) % 2 == 0
    ordinary = list(zip(runs[::2], runs[1::2]))
    blocks = []
    for a, b in ordinary:
        assert triple("1"*a + "0"*b) == (1 << (a+b), 3**a, 3**a-2**a)
        if a > 1:
            blocks.append((a-1, []))
        if blocks:
            blocks[-1][1].append(b)
    if blocks:
        for a, b in ordinary:
            if a > 1:
                break
            blocks[-1][1].append(b)
        s = sum(a for a, _ in blocks)
        assert 2*word.count("1") <= len(word)+s
        full = ""
        for a, gaps in blocks:
            tail = "".join("1"+"0"*g for g in gaps)
            t, u, v = triple(tail)
            assert u+v <= t and t+v < u+2*t
            block = "1"*a + tail
            r, h, j = triple(block)
            assert r+j-h == (1 << a)*(t+v-u)
            full += block
        assert len(full) == len(w) and full in w+w
    for i in range(len(word)):
        a, b, v = triple(word[i:]+word[:i])
        r, h, j = triple(word[:i])
        assert (a, b) == (p, q) and r*v == h*z+d*j
        assert (d > 0 and v % d == 0) == (word == "10"*(len(word)//2)
                                          or word == "01"*(len(word)//2))
    return len(blocks) == 3


def main():
    signed_controls()
    descent()
    separators()
    count = triples = 0
    for n in range(2, 13):
        for i in range(1, 2**n-1):
            triples += inspect(format(i, f"0{n}b"))
            count += 1
    for sizes in product((2, 3, 24, 25, 26), repeat=3):
        word = "".join("1"*a+"00"+"10"*i for a, i in zip(sizes, (0, 1, 7)))
        assert inspect(word)
        triples += 1
        count += 1
    assert inspect("110"+"10"*257+"11100"+"10"*13+"11000")
    print("checked", count+1, "words including", triples+1, "three-run words")


if __name__ == "__main__":
    main()
