"""Exact integer cross-checks for SingleRunLaurent. No file or network access."""
from itertools import product
from math import comb, lcm


def stats(word):
    """Read the affine recurrence forwards, independently of Lean's tail recursion."""
    p, q, b = 1, 1, 0
    for bit in word:
        if bit == "1":
            b, q = 3*b+p, 3*q
        else:
            assert bit == "0"
        p *= 2
    return p, q, b


def check_cycle(world):
    p, q, b = stats(world["word"])
    d = p-q
    return d <= 0 or b % d != 0, f"3n+1 D={d}, B%|D|={b % abs(d)}"


def powers():
    for p, q, u, cap, a in ((19, 12, 74, 32, 7), (1054, 665, 20000, 4999, 14)):
        assert (u-1)*3**q <= u*2**p < u*3**q
        assert 2*(u-cap)*(2**a-q) > u*2**a
    q = 1
    count = 0
    for o in range(1, 50001):
        q *= 3
        # Least L with positive D. At any larger L the gap exceeds P/2.
        ell = q.bit_length()
        p = 1 << ell
        a = 2*o-ell
        if 5*ell < 8*o:
            assert o >= 17 and a >= 1 and p <= (p-q) << a
            count += 1
        if o >= 5000:
            n = 36
            while 2*o*(10*n+1) > 1 << n:
                n *= 6
            assert 52*n+5 <= a and p <= (p-q) << (52*n+5)
    for n in (36, 216, 1296, 7776):
        last = (1 << n)//(2*(10*n+1))
        assert 2*last*(10*n+1) <= 1 << n < 2*(last+1)*(10*n+1)
        assert 2*(last+1) > 5*(52*6*n+5)
    print(f"Computed critical L for O=1..50000, {count} in the slope range")


def poly(scalar, *factors):
    coeff = [scalar]
    for a, b, n in factors:
        for _ in range(n):
            coeff = [a*u+b*v for u, v in zip(coeff+[0], [0]+coeff)]
    return coeff


def certificates():
    minima = []
    for l, r, d in ((10, 12, 5), (12, 15, 5), (9, 11, 3), (11, 12, 3)):
        left = poly(d**10, (l, r, 7), (1, 1, 10))
        right = poly(2**19, (l-2*d, r-2*d, 6), (abs(l-3*d), abs(r-3*d), 7),
                     (4*d-l, 4*d-r, 4))
        diff = [x-y for x, y in zip(left, right)]
        assert len(left) == len(right) == 18 and all(c > 0 for c in diff)
        minima.append(min(diff))
    assert minima == [49341008756736]*2 + [102121960379]*2
    common = [1]
    for i in range(1, 2401):
        common.append(lcm(common[-1], i))
    for m in range(1, 401):
        b = comb(6*m, 3*m)*comb(3*m, 2*m)
        assert b <= 432**m and common[m]*b % common[6*m] == 0
    assert 36**3 * 20**4 < 2**33 and 432**2 < 2**18
    for n in (*range(1, 21), 36, 72, 216):
        # Ordinary numerator coefficients with signs, independent of the sparse basis.
        f = poly(1, (-2, 1, 6*n), (-3, 1, 7*n), (-4, 1, 4*n), (3, -1, 1))
        assert 0 < f[7*n] <= sum(map(abs, f)) <= 4*2**(33*n)
        assert all(f[7*n-i] % 12**i == 0 for i in range(1, 7*n+1))
        scale = (10*n+1)*common[10*n]
        if n in (1, 6, 36, 216):
            assert scale <= (10*n+1)*432**(2*n)
        for j, c in enumerate(f, -7*n):
            if j:
                for v in (2, 3, 4):
                    assert scale*c % (abs(j)*v**max(0, -j)) == 0
    print("Computed 72 positive Möbius coefficients, minima", minima,
          "and 400 multinomial checks")


def mesh():
    for n, s in product((2, 4, 6), (1, 2, 5, 11, 32)):
        coeff = poly(1, (-2, 1, 6*n), (-3, 1, 7*n), (-4, 1, 4*n), (3, -1, 1))
        m = lcm(*range(1, 10*n+2))
        den = m*lcm(*range(1, 4*s+1))**(17*n+2)
        for v in (2, 4):
            sign = v-3
            jtotal = harmonic = endpoint = 0
            for k in range(min(v, 3)*s, max(v, 3)*s):
                num = (3*s-k)*((k-2*s)**6*(k-3*s)**7*(k-4*s)**4)**n
                bot = s**(10*n+1)*k**(7*n+1)
                assert den % bot == 0
                jtotal += sign*num*(den//bot)
                harmonic += sign*(den//k)
            for j, c in enumerate(coeff, -7*n):
                if j > 0:
                    endpoint += m*c*(v**j-3**j)//j
                if j < 0:
                    endpoint += m*c//(j*v**(-j)) - m*c//(j*3**(-j))
            assert -den <= jtotal*2**(19*n) <= 0
            error = jtotal-coeff[7*n]*harmonic-endpoint*(den//m)
            assert abs(error)*s <= den*4**(10*n)*sum(map(abs, coeff))
    print("Computed oriented quadrature on 30 rational meshes")


def slope():
    # Independently recover the finite correction by propagation of upper bounds.
    score = [33*x for x in range(512)]
    score[1] = score[2] = 0
    while True:
        old = score[:]
        for x in range(1, 256):
            y = (3*x+1)//2 if x % 2 else x//2
            bound = 50*score[x]//33 if x % 2 else score[x]//2
            score[y] = min(score[y], bound)
        if old == score:
            break
    assert all(0 < score[x] <= 33*x for x in range(3, len(score)))
    assert all(score[x] == 33*x for x in range(81, len(score)))
    assert 100**5 < 2**8*33**5


def single(word, all_cuts=False):
    p, q, b = stats(word)
    d = p-q
    assert b > 0 and (d < 0 or b % d != 0), word
    if all_cuts:
        for i, bit in enumerate(word):
            assert stats(word[i:]+word[:i]) == (p, q, b)
            assert b > 0 and (d < 0 or b % d)
            num = 3*b+d if bit == "1" else b
            assert num % 2 == 0
            b = num//2
    return d


def words():
    assert stats("110") == (8, 9, 5)
    assert (8-9)*(-5) == 5 and check_cycle({"word": "110"})[0]
    assert stats("10") == (4, 3, 1) and not check_cycle({"word": "10"})[0]
    count = 0
    for m in range(1, 6):
        for gaps in product(range(1, 5), repeat=m):
            suffix = "".join("1"+"0"*g for g in gaps)
            t, u, z = stats(suffix)
            assert 0 < z <= t-u and (t-u+z) % 2 == 0
            for a in range(1, 10):
                word = "1"*a+suffix
                p, q, b = stats(word)
                assert b+p-q == (t-u+z) << a
                single(word, True)
                count += 1
    ordered = 0
    for a, b, c in product(range(1, 49), range(49), range(49)):
        if b+c == 0:
            continue
        special = (a, b, c) == (43, 13, 14)
        for suffix in ("100"*c+"10"*b, "10"*b+"100"*c):
            d = single("1"*a+suffix, special)
            assert d == 2**(a+2*b+3*c)-3**(a+b+c)
            if special:
                assert d == 92992924274172212949676178524199
            ordered += 1
    print(f"Computed {count} single-run words at every cut and {ordered} ordered words",
          "including (43,13,14) and signed 110")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization so all assertions are active")
    powers()
    certificates()
    mesh()
    slope()
    words()
