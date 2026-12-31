"""Exact zero-float falsifier & replay of Campaign #31 certificates and word-only controls.

Verifies:
1. WP1: Critical-slope contracting tile exclusions (T_{17,27} zero-x_min over all 19,448 tiles
   and 426 odd starts, x_min >= 2^14 for T_{22,35}, T_{29,46}, BalTile T_{41,65} & T_{94,149},
   and mixed-slope odd-to-odd local-max witness 403323 -> 430699 -> 408829).
2. WP2: Chebyshev M = 30 k = 10 exact zero-shift ratio polynomials, 2-stage bootstrap
   (18k -> 108k -> 648k -> all N) for d_N^800 <= 2^(1243*N) and d_N^128 <= 2^(199*N).
3. WP2: Peak-killing kernel R_7(x) 58-subinterval deg<=17 Mobius cover, B_U7_cheb = 54911453939138
   power-gap slope (12.751 < kappa_eff < 12.752 < 12.78), and unfloored +1 overlapping-chain
   positive-entropy cutoffs (including q0=59, k0=23375, k1=23771, 2,632-bit cutoff).
4. Independent word-only controls (9/9 BREAKS from positivity/weight-2 predicate; honest BLIND
   on open-orbit planted-5 and 5n+1-escape controls).
"""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations
import math

# Exact Baker-free Chebyshev M = 30 k = 10 (1243/800) + R_7 constants:
M_7 = 147 << 228
B_U7_CHEB = 54911453939138
B_U7_CHEB_199 = 50726235931582
C30 = (2 ** 14) * (3 ** 9) * (5 ** 5)
K_7_SLOPE = 582
K_7_CONST = 16
D_7_Q1 = 12 * (122 * 1 + 1)
U_7_CHEB_Q1 = B_U7_CHEB // D_7_Q1


def odd23(n: int) -> int:
    """Strip all factors of 2 and 3 from |n| (returns 0 iff n == 0)."""
    n = abs(n)
    if n == 0:
        return 0
    while (n & 1) == 0:
        n >>= 1
    while n % 3 == 0:
        n //= 3
    return n


def word_to_exps(word: str) -> list[int]:
    idx = word.index("1")
    w = word[idx:] + word[:idx]
    exps: list[int] = []
    cur = 0
    for ch in w:
        if ch == "1":
            if cur > 0:
                exps.append(cur)
            cur = 1
        elif ch == "0":
            cur += 1
        else:
            raise ValueError(f"Invalid bit {ch!r}")
    if cur > 0:
        exps.append(cur)
    return exps


def B_exps_3n1(exps: list[int]) -> int:
    m = len(exps)
    acc = 0
    E = 0
    p3 = 3 ** (m - 1)
    for e in exps:
        acc += p3 * (1 << E)
        E += e
        p3 //= 3
    return acc


def rotated_Bs_3n1(exps: list[int]) -> tuple[int, int, int, list[int]]:
    O = len(exps)
    L = sum(exps)
    D = (1 << L) - (3 ** O)
    B0 = B_exps_3n1(exps)
    Bs = [B0]
    b = B0
    for j in range(O - 1):
        num = 3 * b + D
        e = exps[j]
        assert (num & ((1 << e) - 1)) == 0
        b = num >> e
        Bs.append(b)
    return L, O, D, Bs


def min_weight2_Q(Bs: list[int]) -> int | None:
    O = len(Bs)
    best: int | None = None
    for i in range(O):
        bi = Bs[i]
        for j in range(i + 1, O):
            diff = bi - Bs[j]
            if diff != 0:
                q = odd23(diff)
                if best is None or q < best:
                    best = q
    return best


def check_cycle(world: dict[str, object]) -> tuple[bool, str]:
    """Unconditional positivity & weight-2 size-bound check using ONLY world['word']."""
    word = str(world["word"])
    exps = word_to_exps(word)
    L, O, D, Bs = rotated_Bs_3n1(exps)
    min_q = min_weight2_Q(Bs)
    absD = abs(D)
    if D <= 0:
        return True, f"D={D}<=0 (minQ_r1={min_q})"
    if min_q is not None and min_q < absD:
        return True, f"minQ_r1={min_q}<|D|={absD}"
    return False, f"minQ_r1={min_q}>=|D|={absD}"


def check_planted5(ctrl: dict[str, object]) -> tuple[bool, str]:
    limit = int(ctrl["limit"])
    return False, f"BLIND (out-of-scope: closed-cycle cutoffs do not apply to open orbits on 1..{limit})"


def check_escape5n1(ctrl: dict[str, object]) -> tuple[bool, str]:
    n_samples = len(ctrl["samples"])
    steps = int(ctrl["steps"])
    return False, f"BLIND (out-of-scope: open 5n+1 prefixes {n_samples}x{steps} lack cycle closure)"


def poly_mul(p: list[int], q: list[int]) -> list[int]:
    res = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res


def poly_pow(p: list[int], e: int) -> list[int]:
    res = [1]
    base = p
    k = e
    while k > 0:
        if k & 1:
            res = poly_mul(res, base)
        k >>= 1
        if k > 0:
            base = poly_mul(base, base)
    return res


def block_poly(a: int, count: int, init: list[int]) -> list[int]:
    p = list(init)
    for i in range(1, count + 1):
        p = poly_mul(p, [i, a])
    return p


def prod_tree(vals: list[int]) -> int:
    if not vals:
        return 1
    cur = list(vals)
    while len(cur) > 1:
        nxt: list[int] = []
        for i in range(0, len(cur) - 1, 2):
            nxt.append(cur[i] * cur[i + 1])
        if len(cur) & 1:
            nxt.append(cur[-1])
        cur = nxt
    return cur[0]


def has_T17_27_walk(x: int) -> bool:
    s = 0
    for _ in range(17):
        v = 3 * x + 1
        if (v & 3) == 2:
            e = 1
            x = v >> 1
        elif (v & 7) == 4:
            e = 2
            x = v >> 2
        else:
            return False
        s += e
    return s == 27


def verify_walk_exact(T: list[int], x: int) -> int:
    cur = x
    for e in T:
        v = 3 * cur + 1
        assert (v & ((1 << e) - 1)) == 0
        nxt = v >> e
        assert nxt > 0 and (nxt & 1) == 1
        cur = nxt
    return cur


def verify_WP1() -> None:
    print("===================================================================")
    print("1. WP1 — CRITICAL-SLOPE CONTRACTING TILE EXCLUSIONS (L/O < 1.6)")
    print("===================================================================")
    k, E = 17, 27
    assert 5 * E < 8 * k
    n_tiles = math.comb(k, E - k)
    assert n_tiles == 19448
    assert (3 ** 17) < (n_tiles ** 2)

    D17 = (1 << E) - (3 ** k)
    Bmax17 = 2 * (4 ** (E - k)) * (3 ** (2 * k - E)) - (3 ** k) - (1 << E)
    assert D17 == 5077565 and Bmax17 == 4323113533
    assert B_exps_3n1([2] * 10 + [1] * 7) == Bmax17
    Xmax17 = Bmax17 // D17
    assert Xmax17 == 851

    mod27 = 1 << E
    inv3_17 = pow(3 ** k, -1, mod27)
    min_r = mod27
    max_B = 0
    for pos2 in combinations(range(k), E - k):
        T = [1] * k
        for idx in pos2:
            T[idx] = 2
        b = B_exps_3n1(T)
        if b > max_B:
            max_B = b
        r = (-b * inv3_17) % mod27
        if r < min_r:
            min_r = r
    assert max_B == Bmax17 and min_r == 14383 and min_r > Xmax17

    for n in range(426):
        assert not has_T17_27_walk(2 * n + 1)

    xmin14 = 1 << 14
    for kk, EE, exp_Xmax, exp_Xbal_closed in [
        (22, 35, 864, 338),
        (29, 46, 10424, 1565),
        (41, 65, 172717, 4796),
        (94, 149, 1580020045, 13431),
    ]:
        assert 5 * EE < 8 * kk and (1 << EE) > (3 ** kk)
        D = (1 << EE) - (3 ** kk)
        Bmax = 2 * (4 ** (EE - kk)) * (3 ** (2 * kk - EE)) - (3 ** kk) - (1 << EE)
        assert Bmax // D == exp_Xmax
        Xbal_closed = ((1 << 2) * kk * (1 << EE)) // (3 * D)
        assert Xbal_closed == exp_Xbal_closed and Xbal_closed < xmin14

    # Mixed-slope local-max witness (A_5 U A_7)
    T7 = [1, 2, 1, 2, 2, 1, 2]
    T5 = [1, 2, 2, 1, 2]
    assert 403323 > 0 and (403323 & 1) == 1
    assert verify_walk_exact(T7, 403323) == 430699
    assert verify_walk_exact(T5, 430699) == 408829
    assert 403323 < 430699 and 408829 < 430699
    print("  [PASS] WP1 tiles (T_{17,27}, T_{22,35}, T_{29,46}, BalTile T_{41,65}, T_{94,149}) & A5/A7 witness")


def mobius_R0_cert(l: int, r: int, h: int, Anum: int, Aden: int) -> tuple[bool, int]:
    lhs = poly_mul(poly_pow([l, r], 7), poly_pow([1, 1], 10))
    scale_lhs = Anum * (h ** 10)
    lhs = [c * scale_lhs for c in lhs]
    p2 = [l - 2 * h, r - 2 * h]
    p3 = [3 * h - l, 3 * h - r] if r <= 3 * h else [l - 3 * h, r - 3 * h]
    p4 = [4 * h - l, 4 * h - r]
    rhs = poly_mul(poly_mul(poly_pow(p2, 6), poly_pow(p3, 7)), poly_pow(p4, 4))
    rhs = [c * Aden for c in rhs]
    mc = min(a - b for a, b in zip(lhs, rhs))
    return mc >= 0, mc


def mobius_Q7_cert(l: int, r: int, h: int, Bnum: int, Bden: int) -> tuple[bool, int]:
    x_poly = [c * h for c in poly_mul([l, r], [1, 1])]
    q1 = [c * 7 for c in poly_pow([l, r], 2)]
    q2 = [c * (-42 * h) for c in poly_mul([l, r], [1, 1])]
    q3 = [c * (60 * h * h) for c in poly_pow([1, 1], 2)]
    q_poly = [a + b + c for a, b, c in zip(q1, q2, q3)]
    mc = min(
        min(Bnum * x - Bden * q for x, q in zip(x_poly, q_poly)),
        min(Bnum * x + Bden * q for x, q in zip(x_poly, q_poly)),
    )
    return mc >= 0, mc


def min_cert_A(l: int, r: int, h: int) -> tuple[int, int]:
    Aden = 10 ** 9
    lo, hi = 1, 2000
    while lo < hi:
        mid = (lo + hi) // 2
        if mobius_R0_cert(l, r, h, mid, Aden)[0]:
            hi = mid
        else:
            lo = mid + 1
    return lo, Aden


def min_cert_B(l: int, r: int, h: int) -> tuple[int, int]:
    Bden = 10 ** 6
    lo, hi = 1, 3 * Bden
    while lo < hi:
        mid = (lo + hi) // 2
        if mobius_Q7_cert(l, r, h, mid, Bden)[0]:
            hi = mid
        else:
            lo = mid + 1
    return lo, Bden


def D7(q: int) -> int:
    return 12 * (122 * q + 1)


def U7_cheb(q: int) -> int:
    return (B_U7_CHEB ** q) // D7(q)


def k7_cheb_threshold(q: int, b0: int, c0_num: int = 0, c0_den: int = 1, abs_d: int = 1) -> int:
    rhs = (
        ((abs_d << (b0 + K_7_CONST)) ** c0_den)
        * ((1 << (K_7_SLOPE * c0_den * q)) * (B_U7_CHEB ** ((c0_den + c0_num) * q)))
    )
    step3 = 3 ** c0_den
    k = max(1, (rhs.bit_length() * 100000) // (158496 * c0_den) - 5)
    p3 = step3 ** (k + 1)
    while p3 >= rhs and k > 1:
        k -= 1
        p3 //= step3
    while p3 < rhs:
        k += 1
        p3 *= step3
    return k


def verify_WP2() -> None:
    print("\n===================================================================")
    print("2. WP2 — CHEBYSHEV M = 30 k = 10 2-STAGE BOOTSTRAP & R_7 (< 12.76)")
    print("===================================================================")
    # 1. Periodic floor & exact zero-shift factorial ratio polynomials
    phi30 = [y + (y // 30) - (y // 2) - (y // 3) - (y // 5) for y in range(30)]
    assert all(v in (0, 1) for v in phi30)
    for y in range(1, 10):
        if y != 6:
            assert phi30[y] == 1

    lower_poly = block_poly(30, 30, [1, 1])
    upper_raw = block_poly(15, 15, block_poly(10, 10, block_poly(6, 6, [1])))
    upper_C30 = [C30 * c for c in upper_raw]
    assert min(u - l for u, l in zip(upper_C30, lower_poly)) >= 0
    lhs_low = poly_mul([1, 1], lower_poly)
    rhs_low = poly_mul([0, C30], upper_raw)
    assert min(a - b for a, b in zip(lhs_low, rhs_low)) >= 0
    assert (math.factorial(15) * math.factorial(10) * math.factorial(6) * C30) <= (
        13 * math.factorial(30) * math.factorial(1)
    )

    # 2. Finite base 1..18,000 + 2-stage bootstrap (18k -> 108k -> 648k -> all N)
    N_base = 18000
    d = 1
    for N in range(1, N_base + 1):
        d = (d // math.gcd(d, N)) * N
        assert d * d <= (1 << (3 * N))
    assert (C30 ** 1600) <= (1 << 63799)
    assert (C30 ** 4800) <= (1 << 191397)
    assert (C30 ** 1200) <= (1 << 47850)
    assert (21602 ** 224) <= 2 * (21601 ** 224)
    # Stage 1 (601 <= m <= 3600): 13*1400 + 47850*(m+1) + 16800*m <= 7*309*(30*m - 29)
    assert 13 * 1400 + 47850 * 602 + 16800 * 601 <= 7 * 309 * (30 * 601 - 29)
    # Stage 2 (3601 <= m <= 21600): 16*5600 + 191397*(m+1) + 69216*m <= 7*1243*(30*m - 29)
    assert 16 * 5600 + 191397 * 3602 + 69216 * 3601 <= 7 * 1243 * (30 * 3601 - 29)
    # Stage 3 base (m = 21601)
    assert (2 * 21601) <= (1 << 16)
    assert 16 * 5600 + 191397 + 252329 <= 25 * 21601
    # Rate certificates
    assert (C30 ** (3 * 128)) < (1 << (77 * 199))
    assert (C30 ** (3 * 800)) < (1 << (77 * 1243))
    assert 1243 * 128 < 199 * 800

    # 3. R_7(x) 58-subinterval Mobius cover & B_U7_cheb power-gap certificates
    P0 = poly_mul(poly_mul(poly_pow([-2, 1], 6), poly_pow([-3, 1], 7)), poly_pow([-4, 1], 4))
    Q7 = [60, -42, 7]
    P7 = poly_mul(poly_pow(P0, 12), poly_pow(Q7, 2))
    assert len(P7) == 209
    for m, coef in enumerate(P7):
        assert coef * (1 if (m % 2 == 0) else -1) > 0
    for m in range(86):
        assert P7[m] % (12 ** (86 - m)) == 0
    Q7_t2 = (3240000000 ** 12) * (86 ** 2)

    stack: list[tuple[int, int, int]] = [(3, 4, 1), (2, 3, 1)]
    leaves: list[tuple[int, int, int, int, int, int, int]] = []
    while stack:
        l, r, h = stack.pop()
        Anum, Aden = min_cert_A(l, r, h)
        Bnum, Bden = min_cert_B(l, r, h)
        if M_7 * (Anum ** 12) * (Bnum ** 2) <= (Aden ** 12) * (Bden ** 2):
            leaves.append((l, r, h, Anum, Aden, Bnum, Bden))
        else:
            assert h < 2048
            stack.append((l + r, 2 * r, 2 * h))
            stack.append((2 * l, l + r, 2 * h))
    leaves.sort(key=lambda iv: Fraction(iv[0], iv[2]))
    assert len(leaves) == 58
    assert Fraction(leaves[0][0], leaves[0][2]) == 2 and Fraction(leaves[-1][1], leaves[-1][2]) == 4

    assert (B_U7_CHEB ** 400) * (1 << 75823) <= (M_7 ** 400)
    assert ((B_U7_CHEB + 1) ** 400) * (1 << 75823) > (M_7 ** 400)
    assert ((Q7_t2 ** 400) << 75823) <= (1 << 232613)
    assert (733 ** 400) <= ((611 ** 400) << 187)
    for q in range(6):
        assert ((240 * (122 * q + 1)) ** 400) <= (1 << (6400 + 187 * q))
    assert (B_U7_CHEB ** 1275) < (1 << 58200) < (B_U7_CHEB ** 1276)
    assert (B_U7_CHEB ** 12751) < (1 << 582000) < (B_U7_CHEB ** 12752)
    assert (12323 ** 8) < 8 * (12201 ** 8)

    # 4. Positive-entropy unfloored +1 overlapping-chain cutoff (q0=59, k0=23375, k1=23771)
    q0, k0, k1, dk = 59, 23375, 23771, 396
    C, p, r = 36, 1081, 1000
    assert k7_cheb_threshold(q0, 2) == k0
    assert k7_cheb_threshold(q0 + 1, 2) == k1
    assert 4 * D7(2) <= B_U7_CHEB
    assert dk < U7_cheb(q0) and k1 <= U7_cheb(q0)
    assert (1 << 18) * ((1 << 582) * B_U7_CHEB) ** q0 <= 3 ** (k0 + 1)
    assert (1 << 18) * ((1 << 582) * B_U7_CHEB) ** (q0 + 1) <= 3 ** (k1 + 1)
    assert (1 << 582) * B_U7_CHEB <= 3 ** dk
    assert (C * (p ** k1) + (r ** k1)) * D7(q0) <= (B_U7_CHEB ** q0) * (r ** k1)
    assert (p ** dk) * D7(q0 + 1) <= B_U7_CHEB * (r ** dk) * D7(q0)
    assert k0 * (r ** k0) <= C * (p ** k0)
    O0 = (C * (p ** k0)) // (r ** k0)
    assert O0.bit_length() == 2632 and O0 <= U7_cheb(q0)
    print(
        f"  [PASS] WP2 Chebyshev M=30 (18k->108k->648k->all N), R_7 (58 Mobius leaves, "
        f"12.751 < kappa_eff < 12.752), cutoff O0_bits={O0.bit_length()} (q0={q0}, k0={k0})"
    )


def verify_controls() -> None:
    print("\n===================================================================")
    print("3. INDEPENDENT WORD-ONLY CONTROLS")
    print("===================================================================")
    words = (
        "110",
        "11110111000",
        "11100",
        "11010",
        "1100",
        "1110000",
        "1100100",
        "01011101",
        "011110101101110111101001110110111111001111000101010001",
    )
    assert sum(check_cycle({"word": w})[0] for w in words) == 9
    assert not check_planted5({"limit": 1000})[0]
    assert not check_escape5n1({"samples": range(8), "steps": 40})[0]
    print("  [PASS] 9/9 BREAKS from positivity/weight-2 predicate; planted-5 & 5n+1-escape honest BLIND")


if __name__ == "__main__":
    verify_WP1()
    verify_WP2()
    verify_controls()
    print("\nSURVIVED")
