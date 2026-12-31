"""Independent exact checks of the word, congruence and quotient formulas."""
from itertools import product
from math import gcd


def words(n):
    for bits in product("01", repeat=n):
        yield "".join(bits)


def data(w):
    # Read left to right, multiplying earlier contributions on every one.
    p, q, b = 1, 1, 0
    for bit in w:
        if bit == "1":
            q *= 3
            b = 3*b + p
        p *= 2
    return p, q, b


def core(n):
    if not n:
        return 0
    for base in (2, 3):
        while n % base == 0:
            n //= base
    return n


def geom(x, y, n):
    return sum(x**i * y**(n-1-i) for i in range(n))


def cross(u, v, a, b):
    p, q, x = data(u)
    r, s, y = data(v)
    A, C = p**a - q**a, r**b - s**b
    D = (p**a)*(r**b) - (q**a)*(s**b)
    det = x*(r-s) - y*(p-q)
    B = data(u*a + v*b)[2]
    assert B == x*geom(p, q, a)*s**b + p**a*y*geom(r, s, b)
    assert (p-q)*(r-s)*B == det*s**b*A + y*(p-q)*D
    h = gcd(A, C)
    assert h == gcd(D, A)
    quotient = abs(D)//h
    if B % abs(D) == 0:
        assert core(abs(det)) % quotient == 0
    if p > q and r > s:
        assert quotient > max(p**a, r**b)
    return quotient, core(abs(det)), B % abs(D)


def check_cycle(world):
    # Test necessary conditions of a positive ordinary 3n+1 cycle on the
    # given bits. Recompute the bases even for a different multiplier.
    w = world["word"]
    p, q, _ = data(w)
    if p <= q:
        return True, f"positive slope fails, D={p-q}"
    for t in range(len(w)):
        z = w[t:] + w[:t]
        for i in range(1, len(w)):
            u, v = z[:i], z[i:]
            P, Q, x = data(u)
            R, S, y = data(v)
            if (P, Q) == (R, S) and abs(x-y) % (P+Q):
                return True, f"rotation {t}, Phi2={P+Q}, difference={abs(x-y)}"
            # Maximal repetition counts keep the determinant small.
            def primitive(s):
                for j in range(1, len(s)+1):
                    if s[:j]*(len(s)//j) == s:
                        return s[:j], len(s)//j
            u, a = primitive(u)
            v, b = primitive(v)
            if a+b > 2:
                d, c, _ = cross(u, v, a, b)
                if c % d:
                    return True, f"rotation {t}, quotient={d}, core={c}"
    return False, "no failed conditional test"


def check_ap():
    count = offset_count = 0
    # Include a negative slope, a Phi2 collision, and width 1477.
    for u, v in [("10", "01"), ("11110", "01111"),
                 ("101000", "000011"), ("11111000", "00011111")]:
        P, Q, x = data(u)
        R, S, y = data(v)
        assert (P, Q) == (R, S) and x != y
        for g in range(3, 16):
            D = abs(P**g - Q**g)
            G = geom(P, Q, g)
            assert abs(P-Q)*G == D
            for m in range(1, g):
                d = gcd(g, m)
                for k in range(1, g//d):
                    c = gcd(g//d, k)
                    H = geom(P**m, Q**m, k)
                    h = gcd(G, H)
                    E = abs(P**(d*c) - Q**(d*c))
                    M = (k-1)*m
                    F = geom(P**d, Q**d, c)
                    assert E % h == 0
                    assert sorted(j*(m//d) % c for j in range(c)) == list(range(c))
                    assert (Q**(d*(c-1))*H - Q**M*(k//c)*F) % E == 0
                    assert (k//c)*F % h == 0 and G//h > P*Q
                    count += 1
                    for t in range(g):
                        positions = {(t + j*m) % g for j in range(k)}
                        assert len(positions) == k
                        w = "".join(v if i in positions else u for i in range(g))
                        W = sum(P**i * Q**(g-1-i) for i in positions)
                        B = data(w)[2]
                        assert B == x*G + (y-x)*W
                        assert (Q**(t+M)*W - Q**(g-1)*P**t*H) % D == 0
                        assert gcd(G, W) == h and B % D
                        offset_count += 1
    print(f"AP parameters {count}, actual words with offsets {offset_count}")


def check_blocks():
    blocks = [w for n in range(1, 6) for w in words(n)]
    tested = hits = spikes = tails = 0
    for u, v in product(blocks, repeat=2):
        for a, b in product(range(1, 5), repeat=2):
            _, _, r = cross(u, v, a, b)
            tested += 1
            hits += r == 0
    for j, k, a, b in product(range(1, 9), range(1, 9), range(1, 7), range(1, 7)):
        if j != k:
            d, c, r = cross("1"+"0"*j, "1"+"0"*k, a, b)
            assert 0 < c < d and r
            spikes += 1
    for n in range(1, 9):
        for u in words(n):
            P, Q, B = data(u)
            if P > Q > 1:
                for a, b in product(range(2, 7), range(1, 9)):
                    d, c, r = cross(u, "0", a, b)
                    assert 0 < c <= B < P**a < d and r
                    tails += 1
    # a=1 can fail the size test even with the strictly positive slope.
    assert cross("10011", "0", 1, 1) == (37, 49, 12)
    assert cross("1", "100", 1, 1) == (7, 1, 5)
    assert cross("100", "0", 1, 4)[:2] == (25, 1)
    print(f"cross {tested}, divisibility hits {hits}, spikes {spikes}, tails {tails}")


def check_halves():
    tested = 0
    for n in range(0, 17, 2):
        p = n//2
        digits = {}
        for w in words(p):
            digits.setdefault(w.count("1"), []).append(data(w)[2])
        for q, xs in digits.items():
            assert len(xs) == len(set(xs))
            assert max(xs)-min(xs) == (2**(p-q)-1)*(3**q-2**q)
        for w in words(n):
            if w.count("1") % 2:
                continue
            P, Q, B = data(w)
            D = abs(P-Q)
            cyclic = not D or B % D == 0
            for t in range(p+1):
                z = w[t:] + w[:t]
                u, v = z[:p], z[p:]
                a, b, x = data(u)
                c, d, y = data(v)
                assert data(z)[2] == d*x + a*y
                if b == d:
                    assert a == c and a*c == P and b*d == Q
                    if cyclic:
                        assert (not D or data(z)[2] % D == 0) and (x-y) % (a+b) == 0
                    break
            else:
                raise AssertionError(w)
            tested += 1
    x, y = data("101000")[2], data("000011")[2]
    assert y-x == 73 and data("101000000011")[2] % 4015 == 1168
    assert (data("10")[2]-data("01")[2]) % 7
    print(f"even necklaces including empty {tested}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires enabled assertions")
    check_ap()
    check_blocks()
    check_halves()
    print("All exact checks passed.")
