"""Computed checks for the six structural targets. Integer arithmetic only.

Adapted from the reviewed Ret3 v2 verifier. Direct position sums give a
second implementation of the Lean recurrences. All tests are deterministic.
"""
from collections import Counter
from itertools import permutations, product
from math import gcd

WORLDS = (
    ('3n-1_5', 3, -1, 5, None), ('3n-1_17', 3, -1, 17, None),
    ('3n+5_19', 3, 5, 19, None), ('3n+5_23', 3, 5, 23, None),
    ('3n+7_5', 3, 7, 5, None), ('5n+1_13', 5, 1, 13, None),
    ('5n+1_17', 5, 1, 17, None), ('S20', 3, 1, 20, 9), ('N92', 3, 1, 92, 47),
)


def stats(w, r=3):
    """Direct sum at the one positions. Triples are (twos, threes, B)."""
    ones = [i for i, x in enumerate(w) if x == '1']
    return 1 << len(w), r**len(ones), sum(r**j << i for j, i in enumerate(reversed(ones)))


def cat(left, right):
    p, q, b = left
    t, u, z = right
    return p*t, q*u, b*u+p*z


def geom(p, q, n):
    return (p**n-q**n)//(p-q) if p != q else (n*p**(n-1) if n else 0)


def num(p, q, bs):
    value = 0
    for i, b in enumerate(bs):
        value = q*value+p**i*b
    return value


def rot(w, i):
    return w[i:] + w[:i]


def gaps(w):
    return tuple(map(len, rot(w, w.index('1')).split('1')[1:]))


def moments(w):
    w = rot(w, w.index('1'))
    gs = gaps(w)
    v = Counter()
    t = 0
    for j, g in enumerate(gs):
        v[g] += 3**(len(gs)-1-j) << t
        t += g+1
    p, q, b = stats(w)
    m = abs(p-q)
    first = sum(((1 << g)-1)*z for g, z in v.items())
    second = sum(((1 << g)-1)**2*z for g, z in v.items())
    assert sum(v.values()) == b and 2*first == b+p-q
    if len(v) == 3 and 0 in v:
        _, r, s = sorted(v)
        h, u = 2**r-1, 2**s-1
        assert second == h*first + u*(u-h)*v[s]
        if s == 2*r:
            assert second == h*first + h**2*2**r*(1+2**r)*v[s]
        if b % m == 0:
            assert gcd(m, second) == gcd(m, u*(u-h)*v[s])
    return v, first, second


def trace(world):
    name, r, d, start, override = world
    x, bits, seen = start, [], set()
    while x not in seen:
        assert len(bits) < 200
        seen.add(x)
        bits.append(str(x % 2))
        x = override if x == start and override is not None else (
            (r*x+d)//2 if x % 2 else x//2)
    assert x == start
    w = ''.join(bits)
    p, q, b = stats(w, r)
    delta = 0 if override is None else (2*override-start)*q
    assert (p-q)*start == d*b+delta, name
    return w


def macro_decomp(w):
    """Find a circular parse into contracting (110)^k C blocks."""
    for i in range(len(w)):
        v, blocks = rot(w, i), []
        while v:
            k = 0
            while v.startswith('110') and not v.startswith('1100'):
                v, k = v[3:], k+1
            end = next((s for s in ('1100', '100', '10') if v.startswith(s)), None)
            if end is None:
                break
            z = '110'*k + end
            p, q, _ = stats(z)
            if p <= q:
                break
            blocks.append(z)
            v = v[len(end):]
        else:
            if any(z != '10' for z in blocks):
                return blocks
    return None


def partitions(w):
    for n in range(2, gcd(len(w), w.count('1'))+1):
        if len(w) % n or w.count('1') % n:
            continue
        ell = len(w)//n
        for i in range(ell):
            v = rot(w, i)
            ws = [v[j:j+ell] for j in range(0, len(w), ell)]
            if len({z.count('1') for z in ws}) == 1:
                yield ws


def pair_possible(p, q, bs, full=False):
    """Positive outgoing t, incoming s. Full D additionally needs c_min divisible by d."""
    lo, hi = min(bs), max(bs)
    for x, y in product(set(bs), repeat=2):
        for t in range(1, (x-y-1)//p+1):
            c = x-p*t
            if (c-y) % q == 0 and (not full or c % (p-q) == 0):
                assert lo < c < hi and c > y
                return True
    return False


def control_row(w):
    p, q, b = stats(w)
    d, gs = p-q, gaps(w)
    m = abs(d)
    v, first, second = moments(w)
    # Raw tests have no sign guard. Test family membership independently.
    ones, length = len(gs), len(w)
    slope = 5*length >= 8*ones and length != 2*ones
    macro = macro_decomp(w) is not None
    narrow = coupled = phi = False
    for ws in partitions(w):
        pp, qq, _ = stats(ws[0])
        if pp <= qq:
            continue
        bs = [stats(z)[2] for z in ws]
        mixed = len(set(bs)) > 1
        narrow |= mixed and max(bs)-min(bs) < pp
        coupled |= mixed and not pair_possible(pp, qq, bs, True)
        phi |= len(bs) % 2 == 0 and (sum(bs[::2])-sum(bs[1::2])) % (pp+qq) != 0
    assert (first % m == 0) == (b % m == 0)
    positive = d > 0 and b % m == 0
    assert not positive or not any((slope, macro, coupled, phi))
    return dict(D=d, B=b, residue=b % m, raw=b % m == 0, positive=positive,
                slope=slope, macro=macro, narrow=narrow, coupled=coupled,
                phi=phi, H=second % m, nodes=tuple(sorted(v)))


def verify_controls(verbose=True):
    rows = {}
    for world in WORLDS:
        name = world[0]
        w = trace(world)
        z = rows[name] = control_row(w)
        if verbose:
            print('Computed', name, w, z)
        assert not z['positive']
        for i in range(len(w)):
            r = rot(w, i)
            p, q, b = stats(r)
            assert (b % abs(p-q) == 0) == z['raw']
            moments(r)
            if world[2] == -1:
                # Real signed solution, even when a positive exclusion grammar matches.
                x = b//(p-q)
                assert x < 0 and (p-q)*x == b
                assert x % 2 == int(r[0])
                assert stats(rot(r, 1))[2] == (p-q)*((3*x+1)//2 if x % 2 else x//2)
        if world[2] == -1:
            assert z['raw'] and z['D'] == -z['B']//world[3]
            assert not (z['coupled'] or z['phi'] or z['macro'] or z['slope'])
    assert sum(z['raw'] for z in rows.values()) == 2
    assert (rows['3n+7_5']['D'], rows['3n+7_5']['H']) == (7, 4)
    assert rows['S20']['slope'] and rows['N92']['coupled'] and rows['N92']['phi']
    assert rows['3n+7_5']['macro']
    assert moments('11110111000') == ({0: 2019, 1: 216, 3: 128}, 1112, 6488)
    assert rows['3n-1_17']['H'] == 94
    assert (rows['S20']['D'], rows['S20']['residue']) == (13, 5)
    assert (rows['N92']['D'], rows['N92']['residue']) == (1337216809815415, 76056846052237)
    assert control_row('10'*3)['positive']
    print('Computed controls: positive BREAKS 9/9, unsigned BLIND 2/9, signed -5 and -17 retained')
    return rows



def check_cycle(world):
    """Harness adapter. Recompute the target multiplier even for 5n+1."""
    row = control_row(world["word"])
    if world["name"] == "3n+7_5":
        assert row["H"] == 4
    return not row["positive"], "D={} B%|D|={} H%|D|={}".format(
        row["D"], row["residue"], row["H"])


def slope_grid():
    assert 100**5 < 2**8 * 33**5
    for start in range(33):
        x = start
        for _ in range(80):
            if x <= 2:
                break
            x = (3*x+1)//2 if x % 2 else x//2
        assert x <= 2
    count = hits = 0
    for n in range(1, 18):
        for bits in range(1, 1 << n):
            w = format(bits, f"0{n}b")
            p, q, b = stats(w)
            o = w.count("1")
            if p > q and b % (p-q) == 0:
                assert 5*n < 8*o or w in ("10"*o, "01"*o)
                hits += 1
            count += 1
    print("Computed slope", count, "words,", hits, "positive hits")


def digit_check(p, q, bs):
    n = len(bs)
    assert n and p > q > 0 and gcd(p,q) == 1
    g, z = geom(p,q,n), num(p,q,bs)
    full = z % (p**n-q**n) == 0
    mixed = len(set(bs)) > 1
    assert p*num(p,q,bs[1:]+bs[:1]) == q*z+(p**n-q**n)*bs[0]
    if z % g == 0 and mixed:
        cs = [num(p,q,bs[i:]+bs[:i])//g for i in range(n)]
        assert len(set(cs)) > 1 and min(bs) < min(cs) <= max(cs) < max(bs)
        assert all(p*cs[(i+1)%n] == q*cs[i]+(p-q)*b for i,b in enumerate(bs))
        assert all((c-cs[0]) % (p-q) == 0 for c in cs)
        assert pair_possible(p,q,bs) and max(bs)-min(bs) >= p+q
        if full:
            assert pair_possible(p,q,bs,True) and all(c % (p-q) == 0 for c in cs)
    for k in range(2,n+1):
        if n % k:
            continue
        folded = [sum(bs[j::k]) for j in range(k)]
        m = geom(p,q,k)
        assert g % m == 0 and gcd(q,m) == 1
        assert (z-q**(n-k)*num(p,q,folded)) % m == 0
        assert gcd(m, z) == gcd(m, num(p, q, folded))
        if k == 2:
            assert gcd(m,z) == gcd(p+q,folded[0]-folded[1])
    return z % g == 0 and mixed, full and mixed


def digit_grid():
    count = geom_hits = full_hits = 0
    for p in range(2,13):
        for q in range(1,p):
            if gcd(p,q) != 1:
                continue
            # Empty lists, longer folds, and composite divisors.
            for k in (2, 3, 4, 6):
                assert geom(p, q, 0) == num(p, q, ()) == num(p, q, (0,)*k) == 0
            for n in (6, 12, 24):
                digit_check(p, q, tuple((i*i + q*i + p) % 37 for i in range(n)))
            for n in range(2,6):
                choices = sorted({0,1,q,p,p+q,p+2*q,2*p+q})
                for bs in product(choices,repeat=n):
                    a,b = digit_check(p,q,bs)
                    count += 1
                    geom_hits += a
                    full_hits += b
            u = (-q) % (p-q)
            assert digit_check(p,q,(u+p+q,u)) == (True, True)
    wide = {w: stats(w)[2] for w in (format(i,'08b') for i in range(256) if bin(i).count('1')==5)}
    assert len(wide) == 56 and max(wide.values())-min(wide.values()) == 1477
    assert not pair_possible(256,243,list(wide.values()),True)
    assert not any(b % 13 == 0 for b in wide.values())
    triples = 0
    for bs in product(wide.values(),repeat=3):
        assert num(256,243,bs) % (256**3-243**3)
        triples += 1
    print('Computed digit grid',count,'mixed geom hits',geom_hits,'mixed full hits',full_hits,
          'wide length-eight triples',triples)


def periodic_moment_grid():
    counts = Counter()
    for r,s in ((1,2),(1,3),(2,4),(2,5)):
        h,u = 2**r-1,2**s-1
        for size in range(3,9):
            for prefix in (0,1):
                # One top gap at a common position. Middle gaps move in the tail.
                choices = set(permutations([0]*(size-2-prefix)+[r]))
                tiles = ['1'*prefix+'1'+'0'*s+
                         ''.join('1'+'0'*g for g in gs) for gs in sorted(choices)]
                p,q,_ = stats(tiles[0])
                top = (1 << prefix)*3**(size-1-prefix)
                for idx in product(range(len(tiles)),repeat=3):
                    w = ''.join(tiles[i] for i in idx)
                    a,b,z = stats(w)
                    v,_,H = moments(w)
                    G = geom(p,q,3)
                    assert (a,b,v[s]) == (p**3,q**3,top*G)
                    assert gcd(abs(a-b), 2*H-h*z) == G*gcd(abs(p-q),u*(u-h))
                    assert (H % G == 0) == (h*z % G == 0)
                    if z % abs(a-b) == 0:
                        assert gcd(abs(a-b), H) == G*gcd(abs(p-q),u*(u-h))
                    counts['triples'] += 1
    for n in range(1,81):
        w = '11110111000'*n
        p,q,b = stats(w)
        v,_,H = moments(w)
        G = geom(2048,2187,n)
        assert b == (q-p)*17 and v[3] == 128*G
        assert gcd(q-p,H) == G and H % (q-p) == 94*G
        assert gcd(q-p, 2*H-b) == G*gcd(139, 42)
        counts['-17 powers'] += 1
    print('Computed periodic H',dict(counts))


def macro_grid():
    tiles = []
    for end,cap in (('10',2), ('100',8), ('1100',4)):
        ep,eq,eb = stats(end)
        fixed_rhs = 5*(ep-eq)+eb
        assert 5*eq-eb > ep
        if end != '10':
            assert 7*ep*8**(cap-1) > 8*eq*9**(cap-1)
        for k in range(61):
            w = '110'*k+end
            p,q,b = stats(w)
            assert (p,q,b) == (8**k*ep, 9**k*eq, 5*(9**k-8**k)*eq+8**k*eb)
            assert (p>q) == (k <= cap)
            if p>q:
                assert b < 4*p
                if k:
                    assert (b + 5*(p-q)) == 8**k*fixed_rhs
                    assert fixed_rhs % (p-q)
                    if end != '10':
                        assert fixed_rhs < p-q
                tiles.append((w,p,q,b))
                for x in range(1,4096,2):
                    if (q*x+b) % p:
                        continue
                    y = (q*x+b)//p
                    if y % 2 == 0:
                        continue
                    if y >= x and k == 0:
                        assert w == '10' and x == y == 1
                    if y > x:
                        assert k and x % 8 == 3 and y == x+2
                        assert y % 8 == 5 and (3*y+1)//8 < x
    assert len(tiles) == 17
    count = 0
    for n in range(1,5):
        for blocks in product(tiles,repeat=n):
            A = (1,1,0)
            for _,p,q,z in blocks:
                A = cat(A,(p,q,z))
            p,q,b = A
            assert p > q and (b % (p-q) == 0) == all(t[0]=='10' for t in blocks)
            if n <= 3:
                assert stats(''.join(t[0] for t in blocks)) == A
            count += 1
    print('Computed unequal-block lists',count)



if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    verify_controls(verbose=False)
    slope_grid()
    digit_grid()
    macro_grid()
    periodic_moment_grid()
