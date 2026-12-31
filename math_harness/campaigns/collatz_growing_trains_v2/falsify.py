"""Independent exact replay. Uses endpoint congruences and reverse realization.
No imports from the search program or the repository.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd


def I(m):
    assert m >= 0
    return (1,)*m


def rW(w):
    r, m = 0, 1
    for e in reversed(w):
        assert type(e) is int and e > 0
        r, m = m + (r << e), 3*m
    return r


def D(w):
    val = (1 << sum(w)) + rW(w) - 3**len(w)
    assert val >= 0 and val % 2 == 0
    if w:
        assert val == sum((2**(e-1)-1)*2**(sum(w[:i])+1)*3**(len(w)-1-i)
                          for i, e in enumerate(w))
    return val


def odd(x):
    return type(x) is int and x > 0 and x % 2 == 1


def realize(x, w, z):
    assert odd(z) and 3**len(w)*x + rW(w) == z << sum(w)
    t = z
    for e in reversed(w):
        t, rem = divmod((t << e)-1, 3)
        assert not rem and odd(t)
    assert x == t and odd(x)


def run(x, w):
    assert odd(x)
    start, b, power = x, 0, 1
    for e in w:
        assert e > 0
        z, rem = divmod(3*x+1, 1 << e)
        assert not rem and odd(z)
        # Both shifted and unshifted score increments.
        assert ((z+1) << (b+e)) == 3*((x+1) << b) + ((2**e-2) << b)
        assert z << (b+e) == 3*(x << b) + (1 << b)
        assert x << b >= power
        assert 3*(x+1)*(1 << b) >= 3*power  # grid increment when M = x
        x, b, power = z, b+e, power*3
    assert x << b == power*start + rW(w)
    assert (x+1) << b == power*(start+1) + D(w)
    realize(start, w, x)
    return x


def host(w, d=1, seed=1):
    """Choose a terminal odd residue modulo d*3^length, then walk backwards."""
    assert odd(d) and seed > 0
    M, B = 3**len(w), 2**sum(w)
    z = (rW(w)-M)*pow(B, -1, d*M) % (d*M)
    z += (2*seed + 1-z%2)*d*M
    x, rem = divmod(B*z-rW(w), M)
    assert not rem and (x+1) % d == 0
    realize(x, w, z)
    return x


def lock(x, q):
    p, c = q.numerator, q.denominator
    twos = c & -c
    assert odd(x) and odd(p) and gcd(p, c) == 1
    assert gcd(c//twos, 2) == 1 and (x+1) % (c//twos) == 0
    assert (x+1) % (2*twos) == 0
    y = p*((x+1)//c)-1
    assert odd(y) and c*(y+1) == p*(x+1)
    return y


def E(a, p, d, k, n, j, v):
    ap, w = v[0], v[1:]
    assert a >= 2 and ap >= 2 and len(w) == k+n
    assert ap+sum(w) == a+n+j and all(e > 0 for e in w)
    assert odd(p) and odd(d) and gcd(p, d) == 1
    A = 2**(a-1)-1
    assert 3**n*(p*A+d*3**k) == d*2**(ap-1)*(2**sum(w)+rW(w))
    assert p*A >= d*3**k
    if a == 2:
        assert p >= d*2**k


def cert(h, v, f, g, reset=True):
    # Cross-multiply with completely separate durations and gap budgets.
    p, c, q, d = f.numerator, f.denominator, g.numerator, g.denominator
    assert odd(p) and odd(q) and gcd(p, c) == gcd(q, d) == 1
    M, N = 3**len(h), 3**len(v)
    assert p*d*N*2**sum(h) == q*c*M*2**sum(v)
    assert c*M*D(v) == p*N*D(h)
    if reset:
        odd_part = d//(d & -d)
        assert odd(odd_part) and M % odd_part == D(h) % odd_part == 0


def score(z, n, b):
    return F((z+1) << b, 3**n)


def replay(edges, seed=1, prefix=(), look=(), reset=True):
    """Check absolute clocks, cofinal growth on the sample, cuts and a finite grid."""
    f0 = edges[0][2]
    d = f0.denominator
    word = prefix + sum((h for h, _, _, _ in edges), ()) + look + (2,)
    base = host(word, 1 if prefix else d//(d & -d), seed)
    x = run(base, prefix)
    y = lock(x, f0)
    i, j, b, v = len(prefix), 0, sum(prefix), 0
    P, C = f0.numerator*3**i, f0.denominator*2**b
    prev = score(x, i, b), score(y, j, v)
    assert prev[1]*C == prev[0]*P
    for number, (h, u, f, g) in enumerate(edges, 1):
        assert lock(x, f) == y
        cert(h, u, f, g, reset=reset and not (h == u and f == g))
        x, y = run(x, h), run(y, u)
        assert lock(x, g) == y
        i, j, b, v = i+len(h), j+len(u), b+sum(h), v+sum(u)
        assert i >= number and j >= number
        assert C*2**v*3**i*g.numerator == P*2**b*3**j*g.denominator
        H, V = score(x, i, b), score(y, j, v)
        assert H >= prev[0] and V >= prev[1] and C*V == P*H
        assert (V < H) == (P < C)
        for s, t in [(V.numerator, V.denominator), (1, 1),
                     (V.numerator-1, V.denominator), (H.numerator, H.denominator)]:
            assert (s < t*V) == (s*C < t*P*H)
        prev = H, V
    if P < C:
        k = (P*H.numerator-1)//H.denominator
        assert k >= P and P*(k+1) <= k*C
        assert V <= F(k, P) < H
    run(x, look+(2,))
    return base.bit_length(), F(P, C)


# The two table rows are independent of the discovery implementation.
ROWS = (
    (7067, 2187, 4, 7, (9,)+I(8)+(9,)+I(6),
     (2,1,1,2,1,1,1,4), (6,1,1,1,1,2,4,1,1,1,1,1,1,1,2,1,1,1,2,2)),
    (31459, 6561, 5, 9, (8,)+I(7)+(8,)+I(3)+(8,)+I(8),
     (3,1,1,1,1,1,1,2,2,3), (5,1,5,1,1,2,2,2,1,1,1,2,2,1,1,1,2,1,1,1,1,1,2,1,1,2)),
)
MS = (0, 1, 2, 5, *range(10, 61))


def train_tests():
    total = peak = 0
    for name, (p, d, r, n, g, u, v) in zip(('299', '2888'), ROWS):
        A = F(p, d)
        E(2, p, d, 0, n, r, u)
        assert D(u) == 2*p*(3**n//d)
        assert D(v)*d == p*D(g)
        for offset in (0, r):
            B = A/(3**offset*2**(r-offset))
            assert A > 1 > B and A*B < 1
            a, b = (2,)+I(n+offset), I(r-offset)+g
            assert (len(a)-len(u), len(v)-len(b)) == (offset, offset)
            assert (sum(u)-sum(a), sum(b)-sum(v)) == (r-offset, r-offset)
            print('Computed', name, 'async' if offset else 'sync', 'locks', A, B, 'product', A*B, 'defects', D(a), D(u), D(b), D(v))
            for m in MS:
                # Start in each phase. The product is identical, but the scores differ.
                ab = [(a, u, A, B)]
                ba = [(b, v, B, A)]
                aa = [(I(m), I(m), A, A)] if m else []
                for phase, legs, look, want in [
                        ('A', aa+ab+ba, (), A), ('B', ba+aa+ab, I(r-offset), B)]:
                    bits, ratio = replay(legs*4, 1+m, look=look)
                    assert ratio == want
                    peak = max(peak, bits)
                    total += 1
                # Vary the common train length separately in every period.
                legs = sum((ba+[(I(k), I(k), A, A)]+ab for k in (m+1, 1, m+2)), [])
                replay(legs, 2, look=I(r-offset))
                total += 1
            # A delayed A can be globally cheap or expensive.
            for prefix in (I(10), (30,)+I(10)):
                _, price = replay(ab+ba, prefix=prefix)
                assert (price < 1) == (prefix[0] == 30)
                total += 1
        # With one fewer output one the unshifted visitor would be even.
        x = host((2,)+I(n+r-1)+(2,), d)
        z = run(x, (2,)+I(n))
        assert (z+1) % d == 0 and ((z+1) & -(z+1)) == 2**r
        assert (p*(z+1)//(d << r)-1) % 2 == 0
    print('Computed train replays', total, 'maximum initial bit length', peak)


def mixed_tests():
    groups = [
        (F(7,9), [((3,1), (2,2)), ((2,1,8,1,1), (4,4,1,2,2)), ((2,1,9,1,1), (4,4,1,4,1))]),
        (F(19,81), [((8,)+I(4), (2,2,3,1,4)), ((9,)+I(4), (2,2,3,3,3)),
                    ((4,8)+I(4), (2,3,4,1,2,4))]),
        (F(5,9), [((2,3,1,1), (2,1,1,3)), ((2,1,9,1,1), (2,4,3,2,3))]),
        (F(349,729), [((2,2)+I(6), (2,)+I(6)+(2,))]),
        (F(11,27), [((2,8,1,1,1), (2,3,3,3,2))]),
        (F(11,27), [((4,1,1,1,8,1,1,1), (4,2,1,3,1,1,2,4))]),
    ]
    count = 0
    for q, pairs in groups:
        for h, u in pairs:
            assert len(h) == len(u) and sum(h) == sum(u)
            cert(h, u, q, q)
            if h.count(1) == len(h)-1:
                E(h[0], q.numerator, q.denominator, 0, len(h)-1, 0, u)
        for seq in product(pairs, repeat=4):
            for m in (0, 1, 2, 5, 20, 40, 60):
                legs = [(I(m)+h, I(m)+u, q, q) for h, u in seq]
                replay(legs, seed=m+1)
                count += 1
    # Verify the frozen mixed transition too, at its original lag.
    for h, u in groups[1][1][:2]:
        E(h[0], 19, 3, 3, 1, 3, u)
        q = F(19, 24)
        # At lag 3 the reset is mod 3, with three further ones as supply.
        replay([(I(3)+(h[0],1),u,q,q)]*3, look=I(3))
    print('Computed mixed four-tile replays (including mixedSeven)', count)


def final_extra():
    count = 0
    for m in MS:
        for e in (2,3,4,8,9):
            for w in ((2,)+I(m), (3,8)+I(m)+(9,2,1), (4,)+I(m)):
                h, u = w+(e,1), w+(e-1,2)
                d, p = D(h)//2, D(u)//2
                assert odd(p) and odd(d) and 0 < p < d and gcd(p,d) == 1
                assert d-p == 2**(sum(w)+e-2) and D(h) % d == 0
                if w[0] == 2:
                    assert d == 3**(m+2)+3*2**(m+2)*(2**(e-1)-1)
                q = F(p,d)
                replay([(I(k)+h,I(k)+u,q,q) for k in (0,2,5)], reset=False)
                count += 1
    print('Computed finalExtra three-period replays', count)


def long_mixed():
    for p,d,tiles in [
        (7,9,[((3,1),(2,2)), ((2,1,8,1,1),(4,4,1,2,2)), ((2,1,9,1,1),(4,4,1,4,1))]),
        (19,81,[((8,)+I(4),(2,2,3,1,4)), ((9,)+I(4),(2,2,3,3,3)),
                ((4,8)+I(4),(2,3,4,1,2,4))])]:
        q = F(p,d)
        legs = []
        for i in range(128):
            h,u = tiles[(bin(i).count('1')+i//5)%len(tiles)]
            m = (i*37)%61
            legs.append((I(m)+h,I(m)+u,q,q))
        print('Computed 128 mixed tiles', q, 'start bits', replay(legs)[0])


def cuts_and_suffixes():
    # Test cut transfer across two successive visitor comparisons on shared ones.
    x = host(I(40)+(2,), 81)
    y = lock(x, F(7, 9))
    z = lock(y, F(7, 9))
    for n in range(41):
        H, V, W = (score(run(t, I(n)), n, n) for t in (x, y, z))
        assert 9*V == 7*H and 9*W == 7*V
        for a, b in ((0, 0), (1, 0), (0, 1), (W.numerator, W.denominator),
                     (W.numerator-1, W.denominator), (W.numerator+1, W.denominator)):
            assert (a < b*W) == (a*9 < b*7*V) == (a*81 < b*49*H)
    # Finite analogues of the cut order, grid, least-start induction and suffix law.
    # The infinite assertions are checked in Lean, no infinite orbit is inferred.
    values = {}
    for x in range(1, 100, 2):
        xs, bs = [x], [0]
        for i in range(60):
            u = 3*xs[-1]+1
            e = (u & -u).bit_length()-1
            xs.append(run(xs[-1], (e,)))
            bs.append(bs[-1]+e)
        vals = [score(t,i,bs[i]) for i,t in enumerate(xs)]
        assert vals == sorted(vals) and vals[0] == x+1
        values[x] = vals[-1]
        for i in (0,1,2,5,20,40,60):
            for j in range(i,61):
                s = score(xs[j],j-i,bs[j]-bs[i])
                assert s == vals[j]*F(3**i,2**bs[i])
                assert (s < vals[j]) == (2**bs[i] > 3**i)
        for M in (1,5,20):
            Q = 3*(M+1)
            levels = [Q*(z << bs[i])//3**i for i,z in enumerate(xs)]
            assert levels == sorted(levels)
            assert all(xs[i] > M or levels[i+1] >= levels[i]+1 for i in range(60))
    cursor = max(values, key=values.get)
    for n in range(101):
        assert all(k >= n for k in values if values[k] < values[cursor])
        if n in values and values[n] < values[cursor]:
            cursor = n
    assert values[cursor] == min(values.values())
    print('Computed prefix and finite cut tests', len(values), 'starts')


def check_cycle(w):
    if w['name'] in ('S20','N92'):
        x,z = {'S20':(13,9),'N92':(61,47)}[w['name']]
        return 3*x+1 != 4*z, 'override breaks the two-shortcut word equation'
    x = w['start']
    return w['mult']*x+w['d'] != 3*x+1, 'literal Syracuse numerator differs'


def check_planted5(_):
    return False, 'target label absent from every path identity'


def check_escape5n1(_):
    return 2*(3+1) != 5*(1+1), 'at 1 to 3 the unit shift fails'


def controls():
    assert 3*13+1 != 4*9 and 3*61+1 != 4*47
    assert 3*5-1 == 2*7 and 3*7-1 == 4*5
    assert 2*(7-1) == 3*(5-1) and 2*(7+1) != 3*(5+1)
    assert F(8,9) < 1 and 2*(3*3+1) == 5*(3*1+1)
    # Actual positive fixed orbit: strict endpoint ratio with both suprema infinite.
    assert run(1,(2,)*80) == 1
    assert score(1,80,160)/score(1,81,162) == F(3,4)
    print('Computed controls: literal modified steps BREAKS, planted-5 BLIND')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    controls()
    train_tests()
    mixed_tests()
    long_mixed()
    final_extra()
    cuts_and_suffixes()
    print('Computed: independent checks passed')
