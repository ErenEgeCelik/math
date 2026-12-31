"""Independent exact arithmetic checks for the entropy and Zero-Arc campaign."""
from fractions import Fraction
from itertools import combinations
from math import gcd
import random

C30 = 2**14 * 3**9 * 5**5
BASE, RHO, SADDLE = 3830305667, 575000, 3240000000


def polynomial(seed, factors):
    """Coefficients in ascending powers after multiplication by linear factors."""
    p = [seed]
    for a, b in factors:
        p = [a*x + b*y for x, y in zip(p+[0], [0]+p)]
    return p


def certificates():
    assert C30 == 1007769600000
    floors = [i + i//30 - i//2 - i//3 - i//5 for i in range(30)]
    assert min(floors) == 0 and floors[1:6] == [1]*5
    hi = polynomial(C30, [(i, d) for d in (15, 10, 6) for i in range(1, d+1)])
    lo = polynomial(1, [(1, 1)] + [(i, 30) for i in range(1, 31)])
    assert len(hi) == len(lo) == 32 and hi[-1] == lo[-1]
    assert all(x > y for x, y in zip(hi[:-1], lo[:-1]))
    d = 1
    for i in range(1, 21601):
        d = d // gcd(d, i) * i
        if i % 100 == 0:
            assert d <= C30**(4*(i//100))
    end = Fraction(2)
    for l, r, h in ((16, 19, 8), (19, 24, 8), (300, 367, 100), (367, 400, 100)):
        assert end == Fraction(l, h) and l < r and not l < 3*h < r
        end = Fraction(r, h)
        hi = polynomial(h**10, [(l, r)]*7 + [(1, 1)]*10)
        lo = polynomial(RHO, [(l-2*h, r-2*h)]*6 + [(abs(l-3*h), abs(r-3*h))]*7
                        + [(4*h-l, 4*h-r)]*4)
        assert len(hi) == len(lo) == 18 and all(x > y for x, y in zip(hi, lo))
    assert end == 4
    assert 4**6 * 5**7 * 6**4 == SADDLE * 2**7
    assert BASE == RHO**10 // C30**4
    assert BASE**1495 < 2**47600 < BASE**1496
    bk = C30**4 * SADDLE**10
    assert 5*bk <= 4*2**476 and 4*501 <= 5*401
    assert all(240*(100*q+1)*bk**q <= 2**(476*q+16) for q in range(6))
    # Check both signed Laurent expansions directly at two even degrees.
    for n in (10, 20):
        p = polynomial(1, [(3, 1)] + [(2, 1)]*(6*n) + [(3, 1)]*(7*n) + [(4, 1)]*(4*n))
        for shift, factor, coeff in ((7*n, 1, 5), (7*n+1, 12, 30)):
            assert 0 < factor*p[shift] <= coeff*SADDLE**n
            assert all(factor*p[shift-i] % 12**i == 0 for i in range(1, shift+1))
    print("Computed Chebyshev degree 30, 216 bases, 72 positive coefficients, saddle and signed budgets")


def k_min(q):
    target = 2**(476*q+18)*BASE**q
    lo, hi = 0, 322*q+20
    while lo+1 < hi:
        mid = (lo+hi)//2
        if 3**(mid+1) >= target:
            hi = mid
        else:
            lo = mid
    assert 3**hi < target <= 3**(hi+1)
    return hi


def overlap(q, k):
    capacity = BASE**q // (12*(100*q+1))
    assert k <= capacity and 48*1069**k <= capacity*1000**k, (q, k)


def cutoff():
    assert 2*1000**12 < 1069**12
    assert k_min(54) == 17313
    assert (48*1069**17313 // 1000**17313).bit_length() == 1673
    for q in range(54, 234):
        overlap(q, k_min(q+1))
    # Tail after base 215 wraps to 36*6. Also check the actual nonminimal
    # scales used by Lean, including the last step into the sixfold lift.
    chain = list(range(54, 216)) + list(range(216, 325, 6))
    assert len(chain) == 181 and chain[-1] == 6*chain[0]
    for i, (q, nxt) in enumerate(zip(chain, chain[1:])):
        k = 17313+321*i if i < 162 else 69264+1923*(i-162)
        step = 321 if i < 162 else 1923
        assert 2**16*(BASE*2**476)**q <= 3**k
        assert k+step >= k_min(nxt)
        overlap(q, k+step)
    assert k+step == 6*17313
    print("Computed unfloored overlaps 54..233 and all 180 chain steps, k(54)=17313, cutoff 1673 bits")


def numerators(w):
    d = 2**sum(w) - 3**len(w)
    b = 0
    power = 1
    for e in reversed(w):
        b = power + (b << e)
        power *= 3
    bs = []
    for e in w:
        bs.append(b)
        b, rem = divmod(3*b+d, 1 << e)
        assert rem == 0
    assert b == bs[0]
    return d, bs


def exponents(word):
    i = word.index("1")
    return [len(z)+1 for z in (word[i+1:]+word[:i]).split("1")]


def check_cycle(world):
    """Use the parity word only. No divisibility test on the cycle numerator."""
    d, bs = numerators(exponents(world["word"]))
    if d <= 0:
        return True, f"nonpositive signed gap {d}"
    for x, y in combinations(bs, 2):
        u = abs(x-y)
        if not u:
            continue
        for p in (2, 3):
            while u % p == 0:
                u //= p
        if u < d:
            return True, f"stripped difference {u} < {d}"
    return False, "no sign or weight-two obstruction"


def check_planted5(_):
    return False, "cycle closure gives no open-trajectory label test"


def check_escape5n1(_):
    return False, "a finite growing prefix has no cyclic closure hypothesis"


def controls():
    # (multiplier, offset, start, single surgery if present)
    cases = [(3, -1, 5, {}), (3, -1, 17, {}), (3, 5, 19, {}), (3, 5, 23, {}),
             (3, 7, 5, {}), (5, 1, 13, {}), (5, 1, 17, {}),
             (3, 1, 20, {20: 9}), (3, 1, 92, {92: 47})]
    for a, d, start, patch in cases:
        x, word = start, ""
        for _ in range(200):
            word += str(x % 2)
            x = patch.get(x, (a*x+d)//2 if x % 2 else x//2)
            if x == start:
                break
        assert x == start and check_cycle({"word": word})[0]
        if (a, d, start) == (3, -1, 17):
            witness(exponents(word))
    assert not check_cycle({"word": "10"})[0]
    assert not check_planted5({})[0] and not check_escape5n1({})[0]
    print("Computed 9/9 cycle BREAKS by sign or weight two, planted-5 and 5n+1-escape BLIND")


def witness(w):
    d, bs = numerators(w)
    g = gcd(abs(d), bs[0])
    c = [1, 0, -1, 0, -1, 1, 0]
    assert g == 139 and sum(x*y for x, y in zip(c, bs)) == 0
    v = [0]*len(w)
    for i, x in enumerate(c):
        power = 0
        for r in range(len(w)):
            j = (i+r) % len(w)
            v[j] += g*x*(3**(len(w)-1-r) << power)
            power += w[j]
    assert all(x % d == 0 for x in v)
    v = [x//d for x in v]
    assert sum(v) == 0 and all(v)
    for j, x in enumerate(c):
        assert (v[j-1] << w[j-1])-3*v[j] == g*x


# Reproduce the seeded Round-3 cohort with the same random-bit consumption.
def debruijn_seq(k: int) -> list[int]:
    a = [0] * (2 * k)
    seq: list[int] = []

    def db(t: int, p: int) -> None:
        if t > k:
            if k % p == 0:
                seq.extend(a[1 : p + 1])
        else:
            a[t] = a[t - p]
            db(t + 1, p)
            for j in range(a[t - p] + 1, 2):
                a[t] = j
                db(t + 1, t)

    db(1, 1)
    return [x + 1 for x in seq]


def make_debruijn_word(L: int, O: int, rng: random.Random) -> list[int]:
    k = 1
    while (1 << k) < O:
        k += 1
    db = debruijn_seq(k)

    def half() -> bool:
        first = rng.getrandbits(32)
        rng.getrandbits(32)
        return first < (1 << 31)

    if half():
        db = db[::-1]
    if half():
        db = [3 - x for x in db]
    start = rng.randrange(len(db))
    w = (db[start:] + db[:start])[:O]
    diff = sum(w) - L
    if diff > 0:
        idxs = [i for i, x in enumerate(w) if x == 2]
        rng.shuffle(idxs)
        for i in idxs[:diff]:
            w[i] = 1
    elif diff < 0:
        idxs = [i for i, x in enumerate(w) if x == 1]
        rng.shuffle(idxs)
        for i in idxs[:-diff]:
            w[i] = 2
    assert len(w) == O and sum(w) == L
    return w



def ensemble():
    count = general = balanced = 0
    for db in (False, True):
        for length, n in [(65, 41), (84, 53), (149, 94), (485, 306), (1054, 665)]:
            if n == 665 and not db:
                continue
            rng = random.Random((314159 if db else 2026000) + n)
            powers = [3**i for i in reversed(range(n))]
            for _ in range(5 if n == 665 else 20):
                if db:
                    w = make_debruijn_word(length, n, rng)
                else:
                    w = [1]*(2*n-length) + [2]*(length-n)
                    rng.shuffle(w)
                d, bs = numerators(w)
                assert d == (1 << length) - 3**n
                g = gcd(abs(d), bs[0])
                assert g == gcd(*bs)
                top = 0
                for i in range(n):
                    e = 0
                    for p, letter in zip(powers, w[i:]+w[:i]):
                        top = max(top, p << e)
                        e += letter
                threshold = abs(d)*3**((n-1)//4)
                count += 1
                general += 4*g*top < threshold
                balanced += 2*g*top < threshold
    assert (count, general, balanced) == (165, 164, 165)
    print("Computed Zero-Arc weight-four certificates 164/165 general and 165/165 balanced")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    certificates()
    cutoff()
    controls()
    ensemble()
