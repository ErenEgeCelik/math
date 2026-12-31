"""Exact checks adapted from tasks/v5_gt_cover_289/search_289.py.

Includes an independent modular test of the all-two terminal-cut construction.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm, prod

ALPHABET = (2, 8, 9)
LAGS = (2, 3)


def ones(n):
    assert n >= 0
    return (1,) * n


def padded(exits, L):
    return tuple(e for a in exits for e in (a,) + ones(L))


def bal(w):
    """Shifted affine constant, by appending one gap at a time."""
    d = b = 0
    for e in w:
        assert e >= 1
        d = 3 * d + ((2**e - 2) << b)
        b += e
    return d


def weight(w):
    return F(bal(w), 2 * 3**(len(w) - 1))


def decode(x, n, s):
    """Invert T at length n and excess s, with no enumeration of gap sizes."""
    v = [1] * n
    last = 0
    for i in range(s):
        a = x.numerator
        if a <= 0 or x.denominator % 2 == 0:
            return None
        j = (a & -a).bit_length() - 1 - i
        if not last <= j < n:
            return None
        v[j] += 1
        x -= F(1 << (i + j), 3**j)
        last = j
    return None if x else tuple(v)


def tile(exits, L, q):
    h = padded(exits, L)
    v = decode(q * weight(h), len(h), sum(h) - len(h))
    if v is not None:
        assert sum(v) == sum(h) and len(v) == len(h)
        assert bal(v) * q.denominator == bal(h) * q.numerator
        assert bal(h) % q.denominator == 0
    return v


def search():
    # Find pure-three common prices, then search for new words at the first hit.
    common = {}
    for L in range(1, 9):
        for p in range(1, 3**L, 2):
            if p % 3 == 0:
                continue
            q = F(p, 3**L)
            pair = {(a,): tile((a,), L, q) for a in (8, 9)}
            if all(pair.values()):
                common[q] = (L, pair)
    print("Computed common 8/9 prices", list(map(str, common)))
    q = min(common, key=lambda f: f.denominator)
    L, tiles = common[q]
    assert (L, q) == (4, F(19, 81))
    counts = []
    for n in range(1, 7):
        hits = 0
        for w in product(ALPHABET, repeat=n):
            if 2 in w:
                v = tile(w, L, q)
                if v:
                    tiles[w] = v
                    hits += 1
        counts.append(hits)
    print("Computed 2-containing hits, lengths 1..6", counts)
    expected = {(8,), (9,)} | {(2, 8, 9, a, 9, 8) for a in ALPHABET}
    expected |= {(2, 8, 9, 2, 2, a) for a in (8, 9)}
    assert set(tiles) == expected and counts == [0, 0, 0, 0, 0, 5]
    for w, v in tiles.items():
        print("Computed", ''.join(map(str, w)), "->", *v)
    return common, tiles


def price(k):
    return F(19, 3**(4-k) * 2**k)


def certify(h, v, q, r, d):
    """Both affine equations and unconditional odd reset, as in v2 Cert."""
    assert h and v and min(h + v) > 0
    assert q * 3**len(v) * 2**sum(h) == r * 3**len(h) * 2**sum(v)
    assert bal(v) * 3**len(h) == q * bal(h) * 3**len(v)
    assert d % 2 and 3**len(h) % d == bal(h) % d == 0


def retime(w, v, k, j):
    h = ones(k) + padded(w, 4)[:len(v)-j]
    certify(h, v, price(k), price(j), 3**(4-j))
    return h


def host_start(h, d):
    """Solve for shifted entry z=x+1 with odd output and d | z."""
    b = sum(h)
    mod = 1 << (b + 1)
    # 3^n z + D(h) = 0 mod 2^(b+1) gives odd terminal X.
    a = (-bal(h) * pow(3**len(h) * d, -1, mod)) % mod
    return d * (a + (mod << 512)) - 1


def run(x, w):
    assert x > 0 and x % 2
    for e in w:
        x, rem = divmod(3*x + 1, 1 << e)
        assert e >= 1 and not rem and x > 0 and x % 2
    return x


def replay(edges, d, tail):
    """Each edge is (h,v,input price,output price). Check every actual lock."""
    h = tuple(e for a, _, _, _ in edges for e in a) + ones(tail)
    x = x0 = host_start(h, d)
    y = edges[0][2] * (x+1) - 1
    assert y.denominator == 1
    y = y.numerator
    for a, v, q, r in edges:
        assert y+1 == q*(x+1)
        x, y = run(x, a), run(y, v)
        assert y+1 == r*(x+1)
        assert (x+1) % (2*r.denominator) == 0
    run(x, ones(tail))
    return x0.bit_length()


def stress(common, tiles):
    for m in (0, 10, 20, 40):
        sizes = []
        for q, (L, pair) in common.items():
            edges = [(ones(m), ones(m), q, q)]
            for w, v in pair.items():
                h = padded(w, L)
                certify(h, v, q, q, q.denominator)
                edges.append((h, v, q, q))
            sizes.append(replay(edges, q.denominator, 0))
        # All ordered pairs of tiles and every three-boundary lag assignment.
        for words in product(tiles, repeat=2):
            for ks in product(LAGS, repeat=3):
                edges = []
                for w, k, j in zip(words, ks, ks[1:]):
                    v = tiles[w]
                    edges.append((ones(m), ones(m), price(k), price(k)))
                    edges.append((retime(w, v, k, j), v, price(k), price(j)))
                assert prod(map(price, ks[:-1])) < 1
                sizes.append(replay(edges, 3**(4-ks[0]), ks[-1]))
        # A longer mixed schedule, with nonconstant common trains and both clocks.
        edges = []
        for i, w in enumerate(tuple(tiles) * 3):
            k, j = 2+i%2, 3-i%2
            v, a = tiles[w], ones(m + i % 5)
            edges += [(a, a, price(k), price(k)),
                      (retime(w, v, k, j), v, price(k), price(j))]
        sizes.append(replay(edges, 9, j))
        # Attain the equality case on 22, then stay at the identity.
        sizes.append(replay([(ones(m), ones(m), F(3), F(3)),
                             ((2, 1), (3,), F(3), F(1)),
                             ((2, 1), (2, 1), F(1), F(1))], 1, 0))
        # Dropping the pure-three restriction really permits repeated 22 tiles.
        for L in (1, 2, 4, 8):
            h = padded((2, 2), L)
            v = (2,) + ones(L+1) + (2,) + ones(L-1)
            q = F(bal(v), bal(h))
            assert 0 < q < 1 and q.denominator % 2
            assert q.denominator == 3 * geometric(L, 2)
            edges = [(ones(m), ones(m), q, q), (h, v, q, q)] * 3
            sizes.append(replay(edges, q.denominator, 0))
        print("Computed m", m, "replays", len(sizes), "host bits", min(sizes), max(sizes))


def bounded_checks():
    # Independent enumeration of short positive visitor words tests the decoder.
    seen = {}
    for n in range(1, 7):
        for v in product(range(1, 5), repeat=n):
            t = weight(v)
            assert decode(t, n, sum(v) - n) == v
            assert t not in seen or seen[t] == tuple(e for e in v[:len(seen[t])])
            seen.setdefault(t, v)
    # All cheap p/3^L, including unreduced ones. Test the necessary second extra
    # directly, without a bound on visitor length, excess or terminal skew.
    cases = 0
    for L in range(1, 9):
        for b in range(1, 13):
            h = padded((2,)*b, L)
            R = F(2**(L+2), 3**(L+1))
            assert weight(h) == (1-R**b)/(1-R)
            for p in range(1, 3**L, 2):
                x = F(p, 3**L) * weight(h)
                cases += 1
                if x < 1:
                    continue
                assert x > 1
                a = (x-1).numerator
                j = (a & -a).bit_length() - 2
                assert 0 <= j and x < 1 + 2 * F(2, 3)**j
    print("Computed direct word inversions", sum(4**i for i in range(1, 7)),
          "pure-2 price tests", cases)
    # Sharp boundary and escape from the grammar via a non-three denominator.
    certify((2, 1), (3,), F(3), F(1), 1)
    assert run(9, (2, 1)) == run(29, (3,))


def geometric(L, b):
    # Numerator of 1 + R + ... + R^(b-1), coprime to 6.
    A, B = 3**(L+1), 2**(L+2)
    return (A**b - B**b) // (A-B)


def advance(z, a, L, c):
    return (3*z + 2**a - 2) * 3**L * pow(2**(a+L), -1, c) % c


def residue(z, w, L, c):
    for a in w:
        z = advance(z, a, L, c)
    return z


def obstruction(L, K):
    """Return a compressed forbidden word 2^N + suffix. No factoring needed."""
    assert L >= 1 and K >= 1
    period = lcm(*range(1, K+1))
    suffix = []
    for b in range(1, K+1):
        M = geometric(L, b)
        assert gcd(M, 6) == 1
        if M == 1:
            continue
        assert residue(0, (2,)*b, L, M) == 0
        # At each block focus on a divisor c whose every prime sees K misses.
        remaining = M
        while remaining > 1:
            c = remaining
            z = residue(0, suffix, L, c)
            for _ in range(K):
                g = gcd(advance(z, 8, L, c), c)
                a = 8
                if g > 1:
                    c, a = g, 9
                z = advance(z, a, L, c)
                assert gcd(z, c) == 1
                suffix.append(a)
            remaining //= c
    suffix.append(2)  # bound even an optionally counted terminal price
    # Independent verification: a prime surviving every K-window must divide
    # the product of the K shifted states in each window.
    for b in range(2, K+1):
        M = geometric(L, b)
        z, possible, window = 0, M, []
        for a in suffix:
            z = advance(z, a, L, M)
            window.append(z)
            if len(window) >= K:
                possible = gcd(possible, prod(window[-K:]))
        assert possible == 1
    groups = 8*K*(len(suffix)+1) + 2*L + 4
    group_size = (3**L+1)//2
    assert 2*group_size >= 3**L
    need = K*(1 + groups*group_size)
    N = ((need+period-1)//period)*period
    assert N % period == 0 and N//K - 1 >= groups*group_size
    return N, tuple(suffix)


def terminal_cut_tests():
    # For a modulus M_b, compute D_n mod M_b by binary powering the
    # upper-triangular matrix [[A,2*3^L],[0,B]] of the padded recurrence.
    def mul(x, y, mod):
        a, b, c = x
        d, e, f = y
        return a*d % mod, (a*e + b*f) % mod, c*f % mod

    def constant(L, n, mod):
        mat = (3**(L+1), 2*3**L, 2**(L+2))
        res = (1, 0, 1)
        while n:
            if n % 2:
                res = mul(res, mat, mod)
            mat = mul(mat, mat, mod)
            n //= 2
        return res[1]

    cases = 0
    for L, K, minimum in product((1, 2, 4, 8, 13), (1, 2, 3, 6, 12), (0, 1001)):
        m = prod(range(1, K+1))
        N = m * (minimum + K + 8*3**L*K)
        assert N >= minimum and (N+1-K)//K >= 8*3**L
        for b in range(1, K+1):
            mod = geometric(L, b)
            assert N % b == 0 and gcd(mod, 6) == 1
            assert bal(padded((2,)*b, L)) == 2*3**L*mod
            assert constant(L, b+1, 1000003) == bal(padded((2,)*(b+1), L)) % 1000003
            assert constant(L, N, mod) == 0
            assert gcd(constant(L, N+1, mod), mod) == 1
            cases += 1
    print("Computed terminal-cut checks", cases)


def check_cycle(w):
    # Audit only the host recurrence on the actual proposed closed shortcut word.
    x = w["start"]
    for i, bit in enumerate(w["word"]):
        if x % 2 != int(bit):
            return True, "3x+1 parity mismatch at shortcut " + str(i)
        x = (3*x+1)//2 if x % 2 else x//2
    return x != w["start"], "literal 3x+1 closure test"


def check_planted5(w):
    return False, "unchanged 3x+1 steps, no label test"


def check_escape5n1(w):
    fail = all((5*x+1)//2 != (3*x+1)//2 for x in w["samples"])
    return fail, "first shortcut differs on every odd sample"


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to run the exact checks")
    common, tiles = search()
    stress(common, tiles)
    bounded_checks()
    terminal_cut_tests()
    for L, K in product((1, 2, 4, 8), (1, 2, 3, 6)):
        N, suffix = obstruction(L, K)
        print("Computed L K N suffix-length", L, K, N, len(suffix),
              ''.join(map(str, suffix)) if (L, K) == (4, 3) else "")
