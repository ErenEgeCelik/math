"""Exact finite witnesses and hostile controls for Round 4. Run without -O."""
from fractions import Fraction
from itertools import product
from math import gcd


def data(word, multiplier=3):
    a, b, r = 1, 1, 0
    for e in word:
        assert e >= 1
        a, r, b = a * multiplier, multiplier * r + b, b << e
    return a, b, r


def run(x, word, d=1):
    assert x > 0 and x % 2
    for e in word:
        x, rem = divmod(3*x + d, 1 << e)
        assert e > 0 and rem == 0 and x > 0 and x % 2
    return x


def cylinder(word, d=1):
    # Odd endpoint is equivalent to a*x + d*r = b (mod 2*b).
    a, b, r = data(word)
    return (b - d*r) * pow(a, -1, 2*b) % (2*b), 2*b


def start(word, d=1, residue=0, modulus=1):
    r, width = cylinder(word, d)
    t = (residue-r)*pow(width, -1, modulus) % modulus
    return r + (t+2*modulus)*width


def lock(x, p, c, s, d=1):
    q, rem = divmod(p*(x+d)+s*d, c)
    y = q-d
    assert rem == 0 and 0 < y < x and y % 2
    assert c*(y+1)-p*(x+1)-s == (p-c+s)*(d-1)
    return y


HIGH = ((1, 8, 1), (1, 9, 1))
TILES = ((243, 256, -108, ((2, 1, 7), (1, 3, 7))),
         (57, 128, 60, ((2, 5, 3), (3, 5, 3))))
CONSTANTS = (1, -1, 5, 7)


def patterns():
    for n in range(5):
        yield from product((0, 1), repeat=n)


def high_tail(x, y, bs, look, tile, d):
    p, c, s, visitors = tile
    assert y == lock(x, p, c, s, d)
    for bit in bs:
        h, v = HIGH[bit], visitors[bit]
        assert (len(h), sum(h)) == (len(v), sum(v))
        x, y = run(x, h, d), run(y, v, d)
        assert y == lock(x, p, c, s, d)
    run(x, HIGH[look], d)


def high_and_composed():
    count = composed = 0
    for bs, look in product(patterns(), range(2)):
        tail = sum((HIGH[i] for i in bs+(look,)), ())
        for d, tile in product(CONSTANTS, TILES):
            x = start(tail, d)
            assert (x+d-228*d) % 512 == 0
            high_tail(x, lock(x, *tile[:3], d), bs, look, tile, d)
            count += 1
        for n in range(6):
            h = (2,)+(1, 2)*n+HIGH[0]
            v = (1,)+(2, 1)*n+(2, 2, 1, 1, 1, 1, 3, 7)
            x = start(h+tail)
            y = (x-3)//2
            assert 0 < y < x and x == 2*y+3
            m, w = run(x, h), run(y, v)
            assert (len(v)-len(h), sum(v)-sum(h)) == (5, 7)
            high_tail(m, w, bs, look, TILES[0], 1)
            composed += 1
    print(f"Computed: {count} high tilings, {composed} composed prefixes with tails")


def odd_moduli():
    count = 0
    for leading, d in product((False, True), CONSTANTS):
        for m in range(1, 7 if leading else 9):
            D = 3**(m+1)-2**(m+1)
            assert gcd(D, 6) == 1
            if leading:
                p, s = 5*3**m-2**(m+2), 2**m
                residue = d*pow(2, -1, D) % D
            else:
                p, s = 3**(m+1)-2**m, 2*(3**m-2**m)
                residue = -d*pow(3, -1, D) % D
            assert 0 < p < 2*D
            blocks = []
            for a in range(2, 7):
                if leading:
                    h, v = (1,)*(m-1)+(a, 1), (1,)*(m-1)+(a-1, 2)
                else:
                    h, v = (a,)+(1,)*m, (a-1,)+(1,)*(m-1)+(2,)
                blocks.append((h, v))
                # Exercise the reverse implication on a start outside the entry class.
                outside = start(h, d, residue+1, D)
                assert outside % D != residue and run(outside, h, d) % D != residue
            x = start(sum((h for h, _ in blocks), ())+blocks[0][0], d, residue, D)
            y = lock(x, p, 2*D, s, d)
            for h, v in blocks:
                assert x % D == residue and (p*(x+d)+s*d) % (4*D) == 0
                assert len(h) == len(v) == m+1 and sum(h) == sum(v)
                x, y = run(x, h, d), run(y, v, d)
                assert x % D == residue and y == lock(x, p, 2*D, s, d)
                count += 1
            run(x, blocks[0][0], d)
    assert run(73, (2, 1)) == 83 and (3*73+1) % 5 == 0
    assert lock(73, 7, 10, 2) == 51 and 7*(83+1)+2 == 10*(58+1)
    assert 58 % 2 == 0 and run(51, (1, 3)) == 29
    print(f"Computed: {count} modulus tiles, off-class tests, 73 -> 83 needs lookahead")


def unpadded():
    for n, k, minimum in product((1, 2, 9, 64), (1, 2, 3, 17), (0, 10**40)):
        t = 3*(minimum+1)
        y = 1+2*4**n*t
        x = 1+(1 << k)*(y-1)
        assert x >= minimum and 0 < y < x and (x+1) % 3
        X, Y = run(x, (2,)*n), run(y, (2,)*n)
        assert Y < X and X == 1+(1 << k)*(Y-1)
    for t in (*range(32), 2**90):
        x = 235349+262144*t
        y = (x+1)//2
        X, Y = run(x, (9,)), run(y, (1, 2, 2, 2, 1, 8))
        assert 0 < y < x == 2*y-1 and 256*Y == 243*X+7
    print("Computed: 32 unpadded trains, 33 nine-bridge lifts")


def cylinder_budget():
    # Align one pair by choosing a signed offset. The next host lift must give
    # an integral visitor in exactly the same odd-endpoint cylinder.
    words = ((), (1,), (2,), (1, 2), (3, 1), (1, 8, 1), (9,), (1, 2, 2, 2, 1, 8))
    passed = failed = 0
    signs = set()
    for h, v, p, k in product(words, words, (1, 3, 17), range(12)):
        x, width = cylinder(h)
        y, period = cylinder(v)
        s = (y << k)-p*x
        signs.add((s > 0)-(s < 0))
        run(x, h)
        run(x+width, h)
        Y = run(y, v)
        z, rem = divmod(p*(x+width)+s, 1 << k)
        ok = rem == 0 and (z-y) % period == 0
        assert ok == (k+sum(v) <= sum(h))
        if ok:
            Z = run(z, v)
            assert (Z-Y) << (k+sum(v)) == p*3**len(v)*width
            passed += 1
        else:
            failed += 1
    assert signs == {-1, 0, 1} and passed and failed
    print(f"Computed: cylinder lift pairs {passed} compatible, {failed} rejected")


def method_controls():
    for h, v, p, c, s, expected in (
        ((1, 8, 1), (2, 1, 7), 243, 256, -108, Fraction(-5287, 128)),
        ((2, 1), (1, 2), 7, 10, 2, Fraction(-1))):
        for mult in (3, 5):
            a, b, r = data(h, mult)
            A, B, R = data(v, mult)
            assert (a, b) == (A, B)
            residual = Fraction(c*(R+b-a)-p*(r+b-a)-(b-a)*s, c)
            assert residual == (0 if mult == 3 else expected)
    assert run(1, (1,), -1) == 1
    print("Computed: rescaled 3n+d finite locks BLIND; 3n-1 escape BREAKS; "
          "5n+1 transport BREAKS (-5287/128, -1)")


# Literal control callbacks from the Round 4 scout. No control labels are read.
def shortcut(x):
    if x % 2:
        return (3 * x + 1) // 2
    return x // 2


def check_cycle(world):
    start = x = world["start"]
    for index, expected in enumerate(world["word"], start=1):
        observed = str(x % 2)
        if observed != expected:
            return True, f"shortcut {index}: x={x}, parity {observed} vs {expected}"
        x = shortcut(x)
    if x != start:
        return True, f"closure: {x} vs {start}"
    return False, "literal parity and closure agree"


def check_planted5(world):
    # This fixture changes the terminal label while keeping the host recurrence.
    # Exercise literal shortcut execution without observing that label.
    starts = range(1, world["limit"] + 1)
    probes = 0
    for start in starts:
        x = start
        for _ in range(8):
            x = shortcut(x)
            assert x > 0
            probes += 1
    return False, f"{probes} shortcut probes; the label is outside the arithmetic predicate"


def check_escape5n1(world):
    mismatches = 0
    for start, expected in zip(world["samples"], world["bit_deltas"]):
        x = start
        for _ in range(world["steps"]):
            x = shortcut(x)
        mismatches += x.bit_length() - start.bit_length() != expected
    total = len(world["samples"])
    return mismatches > 0, f"bit-length changes differ on {mismatches}/{total} samples"


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require Python assertions")
    high_and_composed()
    odd_moduli()
    unpadded()
    cylinder_budget()
    method_controls()
    assert check_cycle({"start": 5, "word": "110"})[0]
    assert not check_planted5({"limit": 1000})[0]
    print("Computed: literal 3n-1 cycle BREAKS, planted-5 BLIND")
