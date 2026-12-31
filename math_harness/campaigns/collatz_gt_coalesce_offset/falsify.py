#!/usr/bin/env python3
"""Exact finite checks for the Growing Trains coalescence and offset campaign."""
from fractions import Fraction
from itertools import product
from math import gcd, lcm


def run(x, word, d=1):
    assert x > 0 and x % 2
    for e in word:
        assert e > 0
        x, rem = divmod(3*x + d, 1 << e)
        assert not rem and x > 0 and x % 2
    return x


def balance(word):
    total = value = 0
    for e in word:
        value = 3*value + ((1 << e) - 2)*(1 << total)
        total += e
    return value


def lift(word, r, modulus):
    """Solve for x with terminal value r modulo an even modulus."""
    assert r % 2 and modulus % 2 == 0
    scale = 1 << sum(word)
    period = scale * modulus
    rhs = scale*(r+1) - balance(word)
    x = (rhs * pow(3**len(word), -1, period) - 1) % period
    assert run(x, word) % modulus == r
    return x, period


def edge_table(b):
    """The intercept fixes the input price, and the slope fixes the output."""
    h = 2*(4**b - 3**b)
    for length in range(1, 5):
        for v in product(range(1, 5), repeat=length):
            val = balance(v)
            if val:
                q = Fraction(3**b * val, 3**length * h)
                out = q * Fraction(3**length * 4**b, 3**b << sum(v))
                yield v, q, out


def check_chains():
    table = {b: list(edge_table(b)) for b in range(1, 5)}
    hosts = cheap = 0
    for K in range(1, 9):
        N = lcm(*range(1, K+1))
        n = N+1
        assert balance((2,)*n) == 2*(4**n - 3**n)
        for b in range(1, K+1):
            assert N % b == 0 and gcd(4**b - 3**b, 4**n - 3**n) == 1
        x = 1 + 6*4**n*(10**20 + K)
        assert (x+1) % 3 and run(x, (2,)*n) == 1 + 6*3**n*(10**20 + K)
        if K > 4:
            continue
        for t in range(1, 22):
            x = 1 + 2*4**n*t
            if (x+1) % 3 == 0:
                continue
            hosts += 1
            cuts = [x]
            for _ in range(n):
                cuts.append(run(cuts[-1], (2,)))
            # At each cut, minimize the full remaining product for each lock.
            # Any positive terminal price with a valid odd endpoint is allowed.
            best = [{} for _ in cuts]
            for i in reversed(range(n)):
                for b in range(1, min(K, n-i)+1):
                    for v, q, out in table[b]:
                        y1, rem = divmod((cuts[i]+1)*q.numerator, q.denominator)
                        if rem or y1 % 2:
                            continue
                        end = out*(cuts[i+b]+1)
                        if end.denominator != 1 or end.numerator % 2:
                            continue
                        assert run(y1-1, v) + 1 == end
                        cheap += q < 1
                        tail = 1 if i+b == n else best[i+b].get(out)
                        if tail is not None:
                            cost = q*tail
                            best[i][q] = min(best[i].get(q, cost), cost)
            assert min(best[0].values()) == 1
    assert cheap > 0
    print(f"Computed: K=1..8 power differences and large starts, {hosts} bounded chain "
          f"searches (K=1..4), {cheap} locally cheap edges, minimum full product 1")


def check_covers():
    for a in range(3, 26):
        h, v = (1, a), (2, a-2)
        assert balance(h) == 2*balance(v) and sum(h) == sum(v)+1
        base, period = lift(h, 1, 2)
        for k in range(1, 9):
            mod = 3**k
            j = (-(base+1)*pow(period, -1, mod)) % mod
            x = base + period*j
            X = run(x, h)
            y = ((x+1) // mod << k) - 1
            assert 0 < y < x and mod*(y+1) == (1 << k)*(x+1)
            assert run(y, (1,)*k) == x and run(y, (1,)*k+h) == X
            z = (x+1)//2 - 1
            assert 0 < z < x and 2*(z+1) == x+1 and run(z, v) == X
            for d in (5, 7):
                assert run(d*x, h, d) == run(d*z, v, d) == d*X
    print("Computed: inverse trains and exit coalescence for a=3..25, k=1..8")


BRIDGES = (
    (8, 358115, 524288, (2, 2, 1, 1, 1, 1, 3, 7), 243, 256, 108),
    (9, 1139939, 4194304, (2, 2, 1, 1, 1, 1, 1, 2, 10), 729, 1024, 70),
)


def check_offsets():
    for i in range(128):
        x = 11 + 16*i
        assert run(x, (1, 2)) == run(x-2, (2, 1)) + 2
    for a, r, modulus, v, p, c, shift in BRIDGES:
        h = (1, a, 1)
        assert lift(v, 1, 2) == (r-2, modulus)
        for j in range(32):
            m = r + j*modulus
            assert c*(run(m-2, v)+1) + shift == p*(run(m, h)+1)
        for n in range(11):
            host, visitor = (2,) + (1, 2)*n, (1,) + (2, 1)*n
            base, period = lift(host, r, modulus)
            for j in range(3):
                x = base + (j+1)*period
                y = (x-3)//2
                assert 0 < y < x and x == 2*y+3
                m, w = run(x, host), run(y, visitor)
                assert m % modulus == r and w+2 == m
                X, Y = run(m, h), run(w, v)
                assert c*(Y+1) + shift == p*(X+1)
    print("Computed: 128 pairs, 32 lifts per bridge, 3 compositions per exit and n=0..10")


# Callbacks for run_controls.py. These compare host arithmetic only.
def shortcut(x):
    return (3*x+1)//2 if x % 2 else x//2


def check_cycle(world):
    x = world["start"]
    for i, bit in enumerate(world["word"]):
        if x % 2 != int(bit):
            return True, f"host parity differs at shortcut {i}"
        x = shortcut(x)
    return x != world["start"], f"host return value {x}"


def check_escape5n1(world):
    diffs = 0
    assert len(world["samples"]) == len(world["bit_deltas"])
    for start, delta in zip(world["samples"], world["bit_deltas"]):
        x = start
        for _ in range(world["steps"]):
            x = shortcut(x)
        diffs += x.bit_length() - start.bit_length() != delta
    return diffs > 0, f"{diffs} host bit-length disagreements"


def check_planted5(world):
    for x in range(5, world["limit"]+1, 6):
        assert run(2*((x+1)//3)-1, (1,)) == x
    return False, "same host recurrence, no label test"


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for these checks")
    check_chains()
    check_covers()
    check_offsets()
    print("Controls: scaled 3n+5 and 3n+7 exits BLIND, planted-5 BLIND. "
          "Host mismatches do not imply cycle exclusion.")
