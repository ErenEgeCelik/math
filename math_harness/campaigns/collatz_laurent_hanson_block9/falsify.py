"""Exact replay of Round 5 certificates and independent word-only controls."""
from __future__ import annotations

import math
from fractions import Fraction

# Exact Baker-free Hanson M=1806 + R_7 constants:
# R_7(x) = [(x-2)^6(x-3)^7(x-4)^4]^12 * (7x^2 - 42x + 60)^2 / x^86
# M_7 = 147 * 2^228, d_N^16 <= 2^(25*N) => B_U7 = floor((M_7^8 / 2^1525)^(1/8))
M_7 = 147 << 228
B_U7 = 26200731868212
D_7_Q1 = 12 * (122 * 1 + 1)
U_7_Q1 = B_U7 // D_7_Q1  # 17,751,173,352 (covers all O <= 17,751,173,352 at q=1)
K_7_SLOPE = 583
K_7_CONST = 16
K_7_Q1 = K_7_SLOPE * 1 + K_7_CONST  # 599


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
    """Convert a cyclic shortcut binary parity word to its odd-exponent word (e_0, ..., e_{O-1})."""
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
    """Exact integer numerator B(e_0, ..., e_{m-1}) = sum_{r=0}^{m-1} 3^{m-1-r} 2^{E_r}."""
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
    """Compute (L, O, D, [B_0, ..., B_{O-1}]) strictly under 3n+1 from the exponent word."""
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
    """Minimum of odd_{2,3}(|B_i - B_j|) over all distinct pairs i < j with B_i != B_j."""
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


def circular_factor_complexity(exps: list[int]) -> list[int]:
    """Exact circular exponent-factor complexity p_w(k) for k = 1 .. O."""
    O = len(exps)
    doubled = exps + exps
    res: list[int] = []
    for k in range(1, O + 1):
        factors = {tuple(doubled[j : j + k]) for j in range(O)}
        res.append(len(factors))
    return res


def min_balance_allowance(exps: list[int]) -> int:
    """Exact minimal integer B_0 >= 0 such that O * E_r(rot_j w) <= L * r + O * B_0 for all j, r."""
    O = len(exps)
    L = sum(exps)
    max_excess = 0
    for j in range(O):
        E = 0
        for r in range(O):
            ex = O * E - L * r
            if ex > max_excess:
                max_excess = ex
            E += exps[(j + r) % O]
    return (max_excess + O - 1) // O


def k7_threshold(q: int, b0: int, c0_num: int = 0, c0_den: int = 1, abs_d: int = 1) -> int:
    """Smallest k >= 1 with 3^(c0_den*(k+1)) >= (|d|*2^(b0+16))^c0_den * (2^(583*c0_den)*B_U7^(c0_den+c0_num))^q."""
    rhs = (
        ((abs_d << (b0 + K_7_CONST)) ** c0_den)
        * ((1 << (K_7_SLOPE * c0_den * q)) * (B_U7 ** ((c0_den + c0_num) * q)))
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


def check_cycle(world: dict[str, object]) -> tuple[bool, str]:
    """Unconditional positivity & weight-2 size-bound check using ONLY world['word'] under 3n+1."""
    word = str(world["word"])
    exps = word_to_exps(word)
    L, O, D, Bs = rotated_Bs_3n1(exps)
    min_q = min_weight2_Q(Bs)
    absD = abs(D)

    # Pure word-combinatorial & R_7/M=1806 diagnostics (NEVER used in BREAKS)
    pw = circular_factor_complexity(exps)
    B0 = min_balance_allowance(exps)
    p_head = ",".join(str(x) for x in pw[: min(5, O)])
    k1 = k7_threshold(1, B0)
    in_q1_box = O <= U_7_Q1
    block9_ratio = Fraction(max(pw), 36)

    if D <= 0:
        reason = f"D={D}<=0 (minQ_r1={min_q})"
        breaks = True
    elif min_q is not None and min_q < absD:
        reason = f"minQ_r1={min_q}<|D|={absD}"
        breaks = True
    else:
        reason = f"minQ_r1={min_q}>=|D|={absD}"
        breaks = False

    detail = (
        f"{reason} | R7/M1806: O={O} L={L} B0={B0} p_w(1..{min(5, O)})=[{p_head}] "
        f"max_p/36={block9_ratio} k_7(1)={k1} O<=U_7(1):{in_q1_box}"
    )
    return breaks, detail


def check_planted5(ctrl: dict[str, object]) -> tuple[bool, str]:
    """Honest BLIND: cycle-word R_7 / block-9 cutoffs do not apply to open trajectory labels."""
    limit = int(ctrl["limit"])
    return (
        False,
        f"BLIND (out-of-scope: Hanson M=1806 / R_7 positive-entropy cutoffs apply to closed periodic "
        f"words, not open 3n+1 trajectory labels on 1..{limit})",
    )


def check_escape5n1(ctrl: dict[str, object]) -> tuple[bool, str]:
    """Honest BLIND: cycle-word R_7 / block-9 cutoffs do not apply to open 5n+1 prefixes."""
    n_samples = len(ctrl["samples"])
    steps = int(ctrl["steps"])
    return (
        False,
        f"BLIND (out-of-scope: finite open 5n+1 prefixes ({n_samples} seeds x {steps} steps) lack "
        f"cycle closure, and every finite exponent prefix is 2-adically realized by genuine 3n+1 orbits)",
    )


def lcm(a: int, b: int) -> int:
    return a // math.gcd(a, b) * b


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


# ---------------------------------------------------------------------------
# WP1A: Hanson / Sylvester M = 1806 Multinomial lcm Bound (Chain & All-N)
# ---------------------------------------------------------------------------

C1806 = (2 ** 903) * (3 ** 602) * (7 ** 258) * (43 ** 42) * 1806


def verify_WP1A() -> None:
    print("===================================================================")
    print("1A. WP1A — HANSON / SYLVESTER M = 1806 MULTINOMIAL LCM BOUND")
    print("===================================================================")
    # 1. Exact unit-fraction identity
    unit_sum = Fraction(1, 2) + Fraction(1, 3) + Fraction(1, 7) + Fraction(1, 43) + Fraction(1, 1806)
    assert unit_sum == 1
    assert 903 + 602 + 258 + 42 + 1 == 1806

    # 2. Periodic floor function phi(y) on 0..1805
    phis = [y - (y // 2) - (y // 3) - (y // 7) - (y // 43) - (y // 1806) for y in range(1806)]
    assert phis[0] == 0
    assert min(phis[1:]) == 1 and max(phis[1:]) == 4
    print(f"  [PASS] 1/2+1/3+1/7+1/43+1/1806 = 1; phi(0)=0, min(phi[1..1805])=1, max=4 => d_{{1806h}} | d_h F_{{1806}}(h)")

    # 3. Direct check of F_1806(1) <= C1806 and d_1806 | F_1806(1)
    F1 = math.factorial(1806) // (
        math.factorial(903)
        * math.factorial(602)
        * math.factorial(258)
        * math.factorial(42)
        * math.factorial(1)
    )
    assert F1 <= C1806
    d1806 = 1
    for N in range(1, 1807):
        d1806 = lcm(d1806, N)
        assert d1806 * d1806 <= (1 << (3 * N)), f"d_{N}^2 > 2^(3N)"
    assert F1 % d1806 == 0
    # Base certificate 2^(3*1805) < C1806^2 => d_N^1805 <= C1806^N for all N in 1..1806
    assert (1 << (3 * 1805)) < (C1806 ** 2)
    assert (C1806 ** 16) < (1 << (25 * 1805))
    bits = (C1806 ** 2000).bit_length() - 1
    assert 1562419 * 1805 * 2000 < bits * 10**6
    assert (bits + 1) * 10**6 < 1562420 * 1805 * 2000
    print("  [PASS] 1.562419 < log2(C1806)/1805 < 1.562420 < 25/16")
    # 4. Universal All-N Theorem: d_N^16 <= 2^(25*N) for EVERY integer N >= 1
    #    (a) Exact gap: C1806^160 * 2^23 <= 2^(250*1805)
    C160 = C1806 ** 160
    target_exp = 250 * 1805
    gap_bits = 23
    assert (C160 << gap_bits) <= (1 << target_exp)
    den = 160 * 1806  # 288960
    #    (b) Step monotonicity for N >= N_0 = 1,020,000:
    #        step = 12,564 satisfies 23 * 12564 = 288972 > 288960 = den,
    #        (N_0 + step)^4 <= 2^(floor(23 * N_0 / den)), and (N_0 + step)^4 < 2 * N_0^4.
    #        Hence for all N >= N_0, N^4 <= 2^(floor(23 * N / 288960)), proving
    #        H(N) <= N^4 * C1806^(N/1806) <= 2^((25*1805)/(16*1806) * N),
    #        which closes strong induction d_N^16 <= 2^(25*N) for all N > N_0!
    N0 = 1020000
    step_exp = (den + gap_bits - 1) // gap_bits  # 12564
    assert gap_bits * step_exp > den
    assert (N0 + step_exp) ** 4 <= (1 << ((gap_bits * N0) // den))
    assert (N0 + step_exp) ** 4 < 2 * (N0 ** 4)

    #    (c) Finite base d_N^2 <= 2^(3*N) for ALL N in 1..N0 (exact prime-power check on
    #        1..2000, geometric product-tree blocks on 2001..N0: d_{nxt}^2 <= 2^(3*(cur+1))).
    is_prime = bytearray(b"\x01") * (N0 + 1)
    is_prime[0] = is_prime[1] = 0
    for i in range(2, math.isqrt(N0) + 1):
        if is_prime[i]:
            is_prime[i * i : N0 + 1 : i] = b"\x00" * ((N0 - i * i) // i + 1)
    pp: dict[int, int] = {}
    for p in range(2, N0 + 1):
        if is_prime[p]:
            pk = p
            while pk <= N0:
                pp[pk] = p
                pk *= p

    d = 1
    for N in range(1, 2001):
        if N in pp:
            d *= pp[N]
            if 2 * d.bit_length() > 3 * N:
                assert d * d <= (1 << (3 * N)), f"Fail at N={N}"

    cur = 2000
    blocks = 0
    while cur < N0:
        step = max(1, cur // 40)
        nxt = min(N0, cur + step)
        block_primes = [pp[k] for k in range(cur + 1, nxt + 1) if k in pp]
        d *= prod_tree(block_primes)
        assert 2 * d.bit_length() <= 3 * (cur + 1), f"Block [{cur+1},{nxt}] failed!"
        cur = nxt
        blocks += 1

    print(
        f"  [PASS] Universal All-N Hanson Bound d_N^16 <= 2^(25*N) certified for ALL N >= 1:\n"
        f"         base d_N^2 <= 2^(3*N) verified on 1..{N0} ({blocks} geometric blocks,"
        f" d_{N0}.bit_length()={d.bit_length()});\n"
        f"         strong induction closes for all N > {N0} via C1806^160*2^23 <= 2^(250*1805)"
        f" and step={step_exp}."
    )


# ---------------------------------------------------------------------------
# WP1B: Peak-Killing Kernel R_7(x) & Certified kappa_eff < 13.08 < Rhin 13.3
# ---------------------------------------------------------------------------

def mobius_R0_cert(l: int, r: int, h: int, Anum: int, Aden: int) -> tuple[bool, int]:
    """Degree-17 Mobius positivity certificate for |R_0(x)| <= Anum/Aden on [l/h, r/h]."""
    lhs = poly_mul(poly_pow([l, r], 7), poly_pow([1, 1], 10))
    scale_lhs = Anum * (h ** 10)
    lhs = [c * scale_lhs for c in lhs]
    p2 = [l - 2 * h, r - 2 * h]
    p3 = [3 * h - l, 3 * h - r] if r <= 3 * h else [l - 3 * h, r - 3 * h]
    p4 = [4 * h - l, 4 * h - r]
    rhs = poly_mul(poly_mul(poly_pow(p2, 6), poly_pow(p3, 7)), poly_pow(p4, 4))
    rhs = [c * Aden for c in rhs]
    assert len(lhs) == 18 and len(rhs) == 18
    diff = [a - b for a, b in zip(lhs, rhs)]
    mc = min(diff)
    return mc >= 0, mc


def mobius_Q7_cert(l: int, r: int, h: int, Bnum: int, Bden: int) -> tuple[bool, int]:
    """Two degree-2 Mobius positivity certificates for |Q_7(x)/x| <= Bnum/Bden on [l/h, r/h]."""
    x_poly = [c * h for c in poly_mul([l, r], [1, 1])]
    q1 = [c * 7 for c in poly_pow([l, r], 2)]
    q2 = [c * (-42 * h) for c in poly_mul([l, r], [1, 1])]
    q3 = [c * (60 * h * h) for c in poly_pow([1, 1], 2)]
    q_poly = [a + b + c for a, b, c in zip(q1, q2, q3)]
    assert len(x_poly) == 3 and len(q_poly) == 3
    d_pos = [Bnum * x - Bden * q for x, q in zip(x_poly, q_poly)]
    d_neg = [Bnum * x + Bden * q for x, q in zip(x_poly, q_poly)]
    mc = min(min(d_pos), min(d_neg))
    return mc >= 0, mc


def min_cert_A(l: int, r: int, h: int) -> tuple[int, int]:
    Aden = 10 ** 9
    lo, hi = 1, 2000
    while lo < hi:
        mid = (lo + hi) // 2
        ok, _ = mobius_R0_cert(l, r, h, mid, Aden)
        if ok:
            hi = mid
        else:
            lo = mid + 1
    return lo, Aden


def min_cert_B(l: int, r: int, h: int) -> tuple[int, int]:
    Bden = 10 ** 6
    lo, hi = 1, 3 * Bden
    while lo < hi:
        mid = (lo + hi) // 2
        ok, _ = mobius_Q7_cert(l, r, h, mid, Bden)
        if ok:
            hi = mid
        else:
            lo = mid + 1
    return lo, Bden


def verify_WP1B() -> None:
    print("\n===================================================================")
    print("1B. WP1B — PEAK-KILLING KERNEL R_7(x) & CERTIFIED kappa_eff < 13.08")
    print("===================================================================")
    # 1. Exact expansion of P_0(x) and P_7(x) = P_0(x)^12 * Q_7(x)^2 (degree 208)
    P0 = poly_mul(poly_mul(poly_pow([-2, 1], 6), poly_pow([-3, 1], 7)), poly_pow([-4, 1], 4))
    assert len(P0) == 18
    # Verify R_0(x) = P_0(x) / x^7 in Z[x, 12/x]
    for m in range(7):
        assert P0[m] % (12 ** (7 - m)) == 0
    Q7 = [60, -42, 7]
    assert Q7[0] % 12 == 0 and Q7[1] % 6 == 0  # Q_7(x)/x in Z[x, 12/x]
    P7 = poly_mul(poly_pow(P0, 12), poly_pow(Q7, 2))
    assert len(P7) == 209  # degree 208

    # Strict sign alternation: (-1)^m * P7[m] > 0 for ALL m = 0..208
    for m, coef in enumerate(P7):
        expected_sign = 1 if (m % 2 == 0) else -1
        assert coef * expected_sign > 0, f"Sign alternation failed at m={m}"
    # Direct 12^k | c_{-k} check on P_7(x) / x^86 for all k = 1..86
    for m in range(86):
        k = 86 - m
        assert P7[m] % (12 ** k) == 0, f"12^{k} divisibility failed at m={m}"

    # Verify (3-x) P_7(x) constant-term signs and Cauchy t=2 bound at q=1
    F7 = poly_mul([3, -1], P7)
    c0_pos = F7[86]        # D > 0: [x^0](3-x)R_7(x)
    c0_neg = 12 * F7[87]   # D < 0: [x^0] 12(3-x)R_7(x)/x
    assert c0_pos > 0 and c0_neg < 0
    Q7_t2 = (3240000000 ** 12) * (86 ** 2)
    assert abs(c0_pos) <= 5 * Q7_t2
    assert abs(c0_neg) <= 30 * Q7_t2
    print(
        f"  [PASS] P_7(x) (deg 208): strict sign alternation on all 209 coeffs, 12^k | c_{{-k}} for"
        f" all k=1..86,\n         c_0(D>0) > 0, c_0(D<0) < 0, Cauchy t=2 verified at q=1 (Q_{{7,2}} bitlen={Q7_t2.bit_length()})"
    )

    # 2. Factored low-degree (deg <= 17!) Mobius positivity cover of [2, 4] for |R_7(x)| <= 1 / M_7
    stack: list[tuple[int, int, int]] = [(3, 4, 1), (2, 3, 1)]
    leaves: list[tuple[int, int, int, int, int, int, int]] = []
    while stack:
        l, r, h = stack.pop()
        Anum, Aden = min_cert_A(l, r, h)
        Bnum, Bden = min_cert_B(l, r, h)
        if M_7 * (Anum ** 12) * (Bnum ** 2) <= (Aden ** 12) * (Bden ** 2):
            leaves.append((l, r, h, Anum, Aden, Bnum, Bden))
        else:
            assert h < 2048, f"Mobius refinement exceeded h=2048 on [{l}/{h}, {r}/{h}]"
            stack.append((l + r, 2 * r, 2 * h))
            stack.append((2 * l, l + r, 2 * h))

    # Independently verify exact contiguous coverage of [2, 4] and every polynomial certificate
    leaves.sort(key=lambda iv: Fraction(iv[0], iv[2]))
    assert Fraction(leaves[0][0], leaves[0][2]) == 2
    assert Fraction(leaves[-1][1], leaves[-1][2]) == 4
    assert len(leaves) == 58
    max_h = 0
    for idx, (l, r, h, Anum, Aden, Bnum, Bden) in enumerate(leaves):
        if idx > 0:
            prev = leaves[idx - 1]
            assert Fraction(prev[1], prev[2]) == Fraction(l, h), "Gap/overlap in Mobius cover!"
        assert (r <= 3 * h) or (l >= 3 * h), "Interval straddles x=3!"
        okA, mcA = mobius_R0_cert(l, r, h, Anum, Aden)
        okB, mcB = mobius_Q7_cert(l, r, h, Bnum, Bden)
        assert okA and mcA >= 0
        assert okB and mcB >= 0
        assert M_7 * (Anum ** 12) * (Bnum ** 2) <= (Aden ** 12) * (Bden ** 2)
        if h > max_h:
            max_h = h
    print(
        f"  [PASS] Factored Mobius positivity cover for |R_7(x)| <= 1 / (147*2^228) on [2, 4]:\n"
        f"         {len(leaves)} contiguous subintervals (max denom h={max_h}), EVERY cert degree <= 17"
        f" (deg-17 for R_0, deg-2 for Q_7/x)"
    )

    # 3. Exact power-gap constants & zero-float slope certificate kappa_eff < 13.08 < 13.10 < Rhin 13.3
    assert (B_U7 ** 8) * (1 << 1525) <= (M_7 ** 8)
    assert ((B_U7 + 1) ** 8) * (1 << 1525) > (M_7 ** 8)
    BK8 = (Q7_t2 ** 8) << 1525
    assert BK8 < (1 << 4661)  # so BK8 * 8 < 2^(8 * 583) = 2^4664
    # Verify 240*(122q+1) * 2^(-3q/8) <= 2^16 for all q >= 1:
    # Consecutive denominator ratios decrease, since the increment is 122.
    assert D7(101) * 12201 == D7(100) * 12323
    assert 12323 ** 8 < 8 * 12201 ** 8
    for q in range(1, 101):
        assert ((240 * (122 * q + 1)) ** 8) <= (1 << (8 * K_7_CONST + 3 * q))
    # Exact zero-float slope certificate: 13.079 < kappa_eff = 583 / log2(B_U7) < 13.080
    assert (B_U7 ** 1308) > (1 << (K_7_SLOPE * 100)) > (B_U7 ** 1307)
    assert (B_U7 ** 13080) > (1 << (K_7_SLOPE * 1000)) > (B_U7 ** 13079)
    print(
        f"  [PASS] Power-gap certificate (ALL q >= 1): B_U7 = {B_U7}, K_7(q) = {K_7_SLOPE}*q + {K_7_CONST};\n"
        f"         B_U7^13079 < 2^583000 < B_U7^13080 => 13.079 < kappa_eff < 13.080 (homogeneous two-log form)"
    )


# ---------------------------------------------------------------------------
# WP2: Block-9 Positive-Entropy Language {(122)^3, (212)^3}* & Unfloored Cutoffs
# ---------------------------------------------------------------------------

def D7(q: int) -> int:
    return 12 * (122 * q + 1)


def U7(q: int) -> int:
    return (B_U7 ** q) // D7(q)


def is_primitive(exps: list[int]) -> bool:
    O = len(exps)
    doubled = exps + exps
    for shift in range(1, O):
        if doubled[shift : shift + O] == exps:
            return False
    return True


def verify_WP2() -> None:
    print("\n===================================================================")
    print("2. WP2 — BLOCK-9 {(122)^3, (212)^3}* & UNFLOORED +1 OVERLAP CUTOFFS")
    print("===================================================================")
    # 1. Exact entropy inequalities for block-9 (and Dirichlet Wall)
    assert (1080 ** 9) < 2 * (1000 ** 9) < (1081 ** 9)
    assert (10800 ** 9) < 2 * (10000 ** 9) < (10801 ** 9)
    # Block-12 check from Campaign #13
    assert 2 * (1000 ** 12) < (1069 ** 12)
    # Slope-restricted entropy counterexample. No universal wall is inferred.
    assert math.comb(20, 12) > 2**16 and 2**8 > 3**5
    assert 2**32 > 3**20
    # 2. Exhaustive combinatorial check on ALL primitive words in {(122)^3, (212)^3}* for m = 1..6 blocks
    A_blk = [1, 2, 2] * 3
    B_blk = [2, 1, 2] * 3
    prim_checked = 0
    max_b0_seen = 0
    for m in range(1, 7):
        for mask in range(1 << m):
            w: list[int] = []
            for bit in range(m):
                w.extend(B_blk if ((mask >> bit) & 1) else A_blk)
            if not is_primitive(w):
                continue
            prim_checked += 1
            b0 = min_balance_allowance(w)
            assert b0 <= 1, f"Balanced w 1 failed on m={m}, mask={mask}: b0={b0}"
            if b0 > max_b0_seen:
                max_b0_seen = b0
            pw = circular_factor_complexity(w)
            for k in range(1, len(w)):
                # Verify BOTH p_w(k) <= 36 * 2^(k//9) AND p_w(k)*1000^k <= 36*1081^k
                assert pw[k - 1] <= 36 * (1 << (k // 9))
                assert pw[k - 1] * (1000 ** k) <= 36 * (1081 ** k)
    print(
        f"  [PASS] Exhaustive combinatorial check on all {prim_checked} primitive words in"
        f" {{(122)^3,(212)^3}}* (m=1..6, O=9..54):\n"
        f"         max B_0 = {max_b0_seen} <= 2 (Balanced w 2) and p_w(k) <= 36*2^(k//9) <= 36*(1081/1000)^k!"
    )

    # 3. Unfloored +1 overlapping-chain cutoff certification (exact locked q0 values, zero floor bugs!)
    #    For each row (C, lam=p/r, b0, c0=alpha/beta, |d|, q0, dk):
    #      (a) A1 = 2^(583*beta) * B_U7^(beta + alpha) <= 3^(beta * dk)  => k(q+1) <= k(q) + dk for ALL q >= 1
    #      (b) p^dk * D7(q0 + 1) <= B_U7 * r^dk * D7(q0)                => step ratio holds for ALL q >= q0
    #      (c) (C * p^k1 + r^k1) * D7(q0) <= B_U7^q0 * r^k1             => C*lam^k(q+1) <= B_U7^q/D7(q) - 1 < U7(q) ALL q >= q0
    #      (d) k1 <= U7(q0) and U7(1) > dk and 2*U7(q) <= U7(q+1)       => k(q+1) <= U7(q) for ALL q >= q0
    assert B_U7 >= 4 * D7(2)  # guarantees U7(q+1) >= 2 * U7(q) for all q >= 1 (since D7(q+1)/D7(q) <= 245/123 < 2)
    rows = [
        ("Block-9 {(122)^3,(212)^3}* (C=36, lam=1081/1000, b0=2, c0=0, |d|=1)", Fraction(1081, 1000), 36, 2, 0, 1, 1, 862, 396),
        ("Block-9 sharper rational (C=36, lam=10801/10000, b0=2, c0=0, |d|=1)", Fraction(10801, 10000), 36, 2, 0, 1, 1, 122, 396),
        ("Block-12 {(122)^4,(212)^4}* (C=48, lam=1069/1000, b0=2, c0=0, |d|=1)", Fraction(1069, 1000), 48, 2, 0, 1, 1, 10, 396),
        ("Log-disc c0=1 (C=36, lam=105/100, b0=2, c0=1, |d|=1)", Fraction(105, 100), 36, 2, 1, 1, 1, 4, 425),
        ("Log-disc c0=1 (C=48, lam=1069/1000, b0=2, c0=1, |d|=1)", Fraction(1069, 1000), 48, 2, 1, 1, 1, 17, 425),
        ("Log-disc c0=2 (C=36, lam=105/100, b0=2, c0=2, |d|=1)", Fraction(105, 100), 36, 2, 2, 1, 1, 4, 453),
        ("Generalized 3n+5 (C=36, lam=1081/1000, b0=2, c0=0, |d|=5)", Fraction(1081, 1000), 36, 2, 0, 1, 5, 865, 396),
    ]
    print("  Certified unfloored +1 overlapping-chain Baker-free cutoffs:")
    for label, lam, C, b0, c0n, c0d, hd, q0, dk in rows:
        p, r = lam.numerator, lam.denominator
        A1 = (1 << (K_7_SLOPE * c0d)) * (B_U7 ** (c0d + c0n))
        assert A1 <= (3 ** (c0d * dk))
        assert (p ** dk) * D7(q0 + 1) <= B_U7 * (r ** dk) * D7(q0)
        k0 = k7_threshold(q0, b0, c0n, c0d, hd)
        k1 = k7_threshold(q0 + 1, b0, c0n, c0d, hd)
        for q,k in ((q0,k0), (q0+1,k1)):
            threshold = (hd << (b0 + K_7_CONST))**c0d * A1**q
            assert 3**(c0d*k) < threshold <= 3**(c0d*(k+1))
        assert k1 <= k0 + dk
        assert k1 <= U7(q0) and U7(1) > dk
        # Unfloored base overlap: (C * p^k1 + r^k1) * D7(q0) <= B_U7^q0 * r^k1
        pk1 = p ** k1
        rk1 = r ** k1
        assert (C * pk1 + rk1) * D7(q0) <= (B_U7 ** q0) * rk1
        # Verify k0 <= floor(C * lam^k0) so O0 is dominated by the exponential term
        pk0 = p ** k0
        rk0 = r ** k0
        assert k0 * rk0 <= C * pk0
        O0 = (C * pk0) // rk0
        assert O0 <= U7(q0)
        print(
            f"    [PASS] {label}:\n"
            f"           dk={dk}, q0={q0}, k(q0)={k0}, k(q0+1)={k1}, O0_bits={O0.bit_length()} <= U_7(q0)_bits={U7(q0).bit_length()}"
        )


# ---------------------------------------------------------------------------
def verify_tiles_and_controls():
    # For a closed chain of tiles the maximum X satisfies 5X <= 29.
    for tile, expected, residue in (([1, 2, 2], 23, 11), ([2, 1, 2], 29, 25)):
        b = B_exps_3n1(tile)
        assert b == expected and sum(tile) == 5 and len(tile) == 3
        assert [x for x in range(32) if (27*x + b) % 32 == 0] == [residue]
        assert 29 // (32 - 27) < residue
    print("[PASS] Both tile transitions strictly decrease positive boundary values")
    # Frozen parity witnesses from the controls suite, independent of metadata.
    words = ("110", "11110111000", "11100", "11010", "1100", "1110000",
             "1100100", "01011101", "011110101101110111101001110110111111001111000101010001")
    assert sum(check_cycle({"word": w})[0] for w in words) == 9
    assert not check_planted5({"limit": 1000})[0]
    assert not check_escape5n1({"samples": range(8), "steps": 40})[0]
    print("[PASS] 9/9 BREAKS from sign or stripped differences. planted-5 and 5n+1-escape BLIND")


if __name__ == "__main__":
    verify_WP1A()
    verify_WP1B()
    verify_WP2()
    verify_tiles_and_controls()
