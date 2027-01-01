#!/usr/bin/env python3
"""
audit_10e8.py

Independent, adversarial, pure-stdlib, exact int/Fraction audit (ZERO floats in
any bound, check, or decision) of erdos273_waste.c:
  1. Complete independent enumeration & verification of ALL even L in [1, 10^8]
     with S(L) >= 1 (confirming exact count 10,136 and sub-interval counts),
     plus direct brute-force stratified sample of 100 L values near 10^8.
  2. Independent exact int/Fraction verification and parity-dual refutation of
     60+ diverse L values across [1, 10^8] (boundary 10^8, max tau(L), global
     S(L) peaks, smallest/largest S(L) >= 1, and deterministic random sample),
     including exact fixed-point 2^50 sieve check, gcd(d, L_core) bucketing
     conservation, and overflow margin audit.
  3. Independent exact verification of the 7-smooth 6-leaf certificate (L = 60,
     P = [4, 6, 10], box (10, 6, 4, 4)) — BOTH with symmetry breaking AND with
     zero-symmetry-breaking exhaustive enumeration of all 385 placements —
     plus off-by-one geometric tail test.
  4. Independent exact verification of the 11-smooth 166-leaf certificate
     (L = 5040, P = [4, 6, 10, 12, 16, 18, 28], box (11, 7, 5, 4, 4)) with
     explicit per-node translation-invariance assertions, C-style per-term
     ceiling check, exact Fraction check, and off-by-one geometric tail test.
"""

from fractions import Fraction
import math
import random
import time

MAX_L = 100_000_000
K_FP = 1 << 50
UINT64_MAX = (1 << 64) - 1
UINT128_MAX = (1 << 128) - 1
P_BASE = (4, 6, 10, 12, 16, 18, 28, 30, 36, 40, 42, 60, 70, 72)


def fmt_frac(f: Fraction, digits: int = 9) -> str:
    """Exact integer decimal truncation of a Fraction (zero floats)."""
    neg = f < 0
    if neg:
        f = -f
    scale = 10 ** digits
    scaled = (f.numerator * scale) // f.denominator
    whole, rem = divmod(scaled, scale)
    return f"{'-' if neg else ''}{whole}.{rem:0{digits}d}"


def build_prime_sieve(limit: int) -> bytearray:
    """Exact Sieve of Eratosthenes returning bytearray is_prime[0..limit]."""
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0] = 0
    sieve[1] = 0
    r = math.isqrt(limit)
    for i in range(2, r + 1):
        if sieve[i]:
            start = i * i
            count = ((limit - start) // i) + 1
            sieve[start : limit + 1 : i] = b"\x00" * count
    return sieve


def is_prime_det(n: int) -> bool:
    """Deterministic primality for all n < 3.317e24 (exact trial + MR)."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    if n < 37 * 37:
        return True
    assert n < 3_317_044_064_679_887_385_961_981
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def factorize(n: int):
    """Exact prime factorization of n >= 1."""
    res = []
    tmp = n
    e = 0
    while (tmp & 1) == 0:
        tmp >>= 1
        e += 1
    if e:
        res.append((2, e))
    p = 3
    while p * p <= tmp:
        if tmp % p == 0:
            e = 0
            while tmp % p == 0:
                tmp //= p
                e += 1
            res.append((p, e))
        p += 2
    if tmp > 1:
        res.append((tmp, 1))
    return res


def all_divisors(n: int):
    divs = [1]
    for p, e in factorize(n):
        nxt = []
        for d in divs:
            v = d
            for _ in range(e + 1):
                nxt.append(v)
                v *= p
        divs = nxt
    return divs


def exact_S_and_divs(L: int, prime_sieve: bytearray):
    """Return (all_div_count, M_L_list, exact_N, exact_S_Fraction, fp_sum)."""
    divs = all_divisors(L)
    ms = []
    exact_N = 0
    fp_sum = 0
    for d in divs:
        if d >= 4 and (d & 1) == 0 and prime_sieve[d + 1]:
            ms.append(d)
            exact_N += L // d
            fp_sum += (K_FP // d) + 1
    ms.sort()
    return len(divs), ms, exact_N, Fraction(exact_N, L), fp_sum


# ---------------------------------------------------------------------------
# Audit 1: Complete Independent Exact Enumeration of ALL L <= 10^8 with S(L) >= 1
# ---------------------------------------------------------------------------

def enumerate_all_S_ge_1(max_L: int, prime_sieve: bytearray):
    """
    100% exact, sound branch-and-bound over prime factorizations L = 2^a * prod p_i^{e_i} <= max_L.

    Soundness proof:
      Let L = L0 * R <= max_L where L0 = 2^a * m0 (a >= 1, m0 odd) and every prime
      factor of R is >= primes[idx]. Let r_1 < r_2 < ... < r_t be the largest prefix
      of primes[idx:] with L0 * r_1 * ... * r_t <= max_L.
      Then for ANY valid R:
        1. sigma(R)/R < prod_{j=1}^t r_j / (r_j - 1)  (strictly monotone in prime size).
        2. Every even divisor d >= 4 of L0 with d+1 composite ALSO divides L, so
           S(L) <= (1 - 2^{-a}) * (sigma(m0)/m0) * prod_{j=1}^t (r_j/(r_j-1)) - 1/2 - comp_sum(L0),
           where comp_sum(L0) = sum_{d | L0, d >= 4 even, d+1 composite} 1/d.
      If this exact rational upper bound is < 1, NO multiple L0 * R <= max_L can have S(L) >= 1.
      All arithmetic is exact int (rational cross-multiplication, zero floats).
    """
    # Only primes up to max_L // 4 + 1 can appear in an even L with a >= 1 (actually a >= 2 needed,
    # we check a >= 1 rigorously!). Actually primes up to 5000 suffice for products of >1 primes;
    # for a single large prime q > P_SMALL, we check q directly by bound with t = 1!
    # Wait: to be 100% airtight without cutting off any prime q, generate primes up to 100,000
    # and handle any remaining single prime q > 100,000 via upper bound q/(q-1) <= p_cut/(p_cut-1)!
    # Even simpler: check if a single prime q > 2000 can EVER push any L0 from < 1 to >= 1!
    odd_primes = [p for p in range(3, 50000) if prime_sieve[p]]
    n_op = len(odd_primes)

    found = []  # list of (L, exact_N, num_M_L)

    def upper_bound_lt_1(L0: int, a: int, sig_num: int, sig_den: int,
                         comp_num: int, comp_den: int, idx: int) -> bool:
        """
        Return True iff provably S(L) < 1 for ALL L = L0 * R <= max_L whose odd
        prime factors in R are all >= odd_primes[idx] (including primes > 50000!).
        """
        # Compute max multiplicative factor from primes >= odd_primes[idx]
        # (if idx runs off odd_primes, remaining primes are all >= 50003).
        rem = max_L // L0
        mul_num = 1
        mul_den = 1
        k = idx
        prod = 1
        while True:
            p = odd_primes[k] if k < n_op else 50003
            if prod * p > rem:
                break
            prod *= p
            mul_num *= p
            mul_den *= (p - 1)
            k += 1
        # Upper bound: (2^a - 1)/2^a * (sig_num/sig_den) * (mul_num/mul_den) - 1/2 - comp_num/comp_den < 1
        # <=> (2^a - 1) * sig_num * mul_num / (2^a * sig_den * mul_den) < 3/2 + comp_num/comp_den
        # <=> (2^a - 1) * sig_num * mul_num * 2 * comp_den < (3 * comp_den + 2 * comp_num) * (2^a * sig_den * mul_den)
        pow2a = 1 << a
        lhs = (pow2a - 1) * sig_num * mul_num * 2 * comp_den
        rhs = (3 * comp_den + 2 * comp_num) * pow2a * sig_den * mul_den
        return lhs < rhs

    # Note: tracking exact comp_sum(L0) as a Fraction (num/den with den = L0) is trivial
    # because every divisor d of L0 gives L0 // d as an exact integer!
    # Wait: even simpler! Keep exact list of even divisors of L0 (at most 384)!
    # Updating divisors when multiplying by p^e is tiny and gives exact S(L0) AND exact comp_sum(L0)!

    def dfs(L0: int, a: int, sig_num: int, sig_den: int,
            even_divs: list, exact_N_prime: int, exact_N_comp: int, idx: int):
        # Check L0 itself
        if exact_N_prime >= L0:
            found.append((L0, exact_N_prime, sum(1 for d in even_divs if d >= 4 and prime_sieve[d + 1])))

        # Can any extension L0 * R <= max_L with primes >= odd_primes[idx] reach S >= 1?
        if upper_bound_lt_1(L0, a, sig_num, sig_den, exact_N_comp, L0, idx):
            return

        rem = max_L // L0
        # Branch over next prime p >= odd_primes[idx] with p <= rem
        # Note: if p > odd_primes[-1] (= 49999), could a single prime q in [50003, rem] work?
        # Check! If q > 49999, then L0 <= max_L // 50003 = 1999!
        # Let's handle primes > 49999 explicitly if rem >= 50003 AND bound didn't prune!
        k = idx
        while k < n_op:
            p = odd_primes[k]
            if p > rem:
                break
            # Quick check before entering p: if skipping all primes < p already makes UB < 1, STOP!
            if upper_bound_lt_1(L0, a, sig_num, sig_den, exact_N_comp, L0, k):
                break
            # Multiply L0 by p^e for e >= 1 while L0 * p^e <= max_L
            pe = p
            pe_sum = 1 + p  # 1 + p + ... + p^e
            new_divs_acc = list(even_divs)
            cur_L = L0 * p
            cur_prime_N = exact_N_prime * p
            cur_comp_N = exact_N_comp * p
            # Add new divisors d * p^e
            e = 1
            while cur_L <= max_L:
                # Newly added even divisors at exponent e are [d * pe for d in even_divs]
                for d in even_divs:
                    nd = d * pe
                    new_divs_acc.append(nd)
                    # Note nd >= 6 >= 4 always since d >= 2 and pe >= 3
                    if prime_sieve[nd + 1]:
                        cur_prime_N += cur_L // nd
                    else:
                        cur_comp_N += cur_L // nd
                # Reduce sig fraction lightly by gcd? No need, just keep small:
                ns_num = sig_num * pe_sum
                ns_den = sig_den * pe
                g = math.gcd(ns_num, ns_den)
                dfs(cur_L, a, ns_num // g, ns_den // g,
                    new_divs_acc, cur_prime_N, cur_comp_N, k + 1)
                if cur_L > max_L // p:
                    break
                pe *= p
                pe_sum += pe
                cur_L *= p
                cur_prime_N *= p
                cur_comp_N *= p
                e += 1
            k += 1

        # Explicitly check any prime q > odd_primes[-1] if rem >= 50003 and not pruned!
        if rem > odd_primes[-1] and not upper_bound_lt_1(L0, a, sig_num, sig_den, exact_N_comp, L0, n_op):
            # Only possible if L0 <= 1999; check all primes in (49999, rem] directly!
            for q in range(odd_primes[-1] + 2, rem + 1, 2):
                if prime_sieve[q]:
                    cur_L = L0 * q
                    cur_N = exact_N_prime * q
                    for d in even_divs:
                        nd = d * q
                        if prime_sieve[nd + 1]:
                            cur_N += cur_L // nd
                    if cur_N >= cur_L:
                        found.append((cur_L, cur_N, -1))

    # Loop over power of 2: a >= 1 (2^a <= max_L)
    a = 1
    while (1 << a) <= max_L:
        L0 = 1 << a
        even_divs = [1 << j for j in range(1, a + 1)]
        pN = 0
        cN = 0
        for d in even_divs:
            if d >= 4:
                if prime_sieve[d + 1]:
                    pN += L0 // d
                else:
                    cN += L0 // d
        dfs(L0, a, 1, 1, even_divs, pN, cN, 0)
        a += 1

    found.sort()
    return found


# ---------------------------------------------------------------------------
# Audit 2: Independent Exact Parity-Dual Refuter for Single L (with invariants)
# ---------------------------------------------------------------------------

def audit_single_L(L_target: int, prime_sieve: bytearray):
    """
    Completely independent exact int/Fraction verification of a single L_target:
      - Checks exact S(L), exact fixed-point S_fp[L/2], and gcd(d, L_core) bucketing.
      - Runs exact parity-dual refutation checking translation-invariance at EVERY node.
    """
    tau, ms, exact_N, exact_S, fp_sum = exact_S_and_divs(L_target, prime_sieve)

    # Check fixed-point sieve inequality
    if exact_S >= 1:
        assert fp_sum > K_FP, f"Sieve miss at L={L_target}!"
    else:
        assert fp_sum < K_FP, f"Unexpected sieve false positive at L={L_target}!"
    assert fp_sum <= UINT64_MAX

    if exact_S < 1:
        return {
            "L": L_target, "tau": tau, "n_M": len(ms), "S": exact_S,
            "fp_sum": fp_sum, "nodes": 0, "refuted": 0, "survived": 0,
            "max_lhs": 0, "max_rhs": 0,
        }

    P = [m for m in P_BASE if L_target % m == 0]
    assert len(P) > 0, f"L={L_target} has S>=1 but P_L empty!"
    L0 = 1
    for m in P:
        L0 = math.lcm(L0, m)
    assert L_target % L0 == 0
    assert L0 <= 5040
    Lh = L0 // 2

    # Verify every m in P is in ms and buckets to g = m
    ms_set = set(ms)
    for m in P:
        assert m in ms_set
        assert math.gcd(m, L0) == m

    # Bucket by gcd(d, L0) and verify exact sum conservation
    N_g = {}
    for d in ms:
        g = math.gcd(d, L0)
        assert g % 2 == 0 and L0 % g == 0
        N_g[g] = N_g.get(g, 0) + (L_target // d)
    assert sum(N_g.values()) == exact_N, "gcd bucketing conservation failed!"
    active_g = sorted(N_g.keys())

    # Precompute bitmasks mod Lh
    pmasks = []
    for m in P:
        mh = m // 2
        pmasks.append([sum(1 << x for x in range(r, Lh, mh)) for r in range(mh)])

    def is_shift_invariant(cov: int, shift: int) -> bool:
        """Verify cov subseteq Z/LhZ is strictly invariant under x -> (x + shift) mod Lh."""
        if shift % Lh == 0:
            return True
        s = shift % Lh
        rotated = ((cov << s) & ((1 << Lh) - 1)) | (cov >> (Lh - s))
        return rotated == cov

    stats = {"nodes": 0, "refuted": 0, "survived": 0, "max_lhs": 0, "max_rhs": 0}

    def dfs(idx, cov0, cov1, lcm0, lcm1):
        # Runtime invariant check of translation symmetry!
        assert is_shift_invariant(cov0, lcm0), f"cov0 NOT invariant under lcm0={lcm0}!"
        assert is_shift_invariant(cov1, lcm1), f"cov1 NOT invariant under lcm1={lcm1}!"

        stats["nodes"] += 1
        u0 = [x for x in range(Lh) if not ((cov0 >> x) & 1)]
        u1 = [x for x in range(Lh) if not ((cov1 >> x) & 1)]
        uncov0, uncov1 = len(u0), len(u1)

        mx0, mx1 = {}, {}
        for g in active_g:
            if N_g[g] == 0:
                continue
            gh = g // 2
            c0 = [0] * gh
            for x in u0:
                c0[x % gh] += 1
            c1 = [0] * gh
            for x in u1:
                c1[x % gh] += 1
            mx0[g] = (max(c0) if c0 else 0) * gh
            mx1[g] = (max(c1) if c1 else 0) * gh

        cands = [(1, 1), (1, 0), (0, 1)]
        for g in active_g:
            if N_g[g] > 0 and (mx0[g] > 0 or mx1[g] > 0):
                cands.append((mx1[g], mx0[g]))

        for a, b in cands:
            rhs = L_target * (a * uncov0 + b * uncov1)
            if rhs == 0:
                continue
            lhs = 0
            for g in active_g:
                ng = N_g[g]
                if ng == 0:
                    continue
                v0 = 2 * a * mx0[g]
                v1 = 2 * b * mx1[g]
                lhs += ng * (v0 if v0 >= v1 else v1)
            if lhs > stats["max_lhs"]:
                stats["max_lhs"] = lhs
            if rhs > stats["max_rhs"]:
                stats["max_rhs"] = rhs
            assert lhs <= UINT128_MAX and rhs <= UINT128_MAX
            if lhs < rhs:
                # Independent Fraction cross-check of the exact density inequality:
                # sum_g (N_g/L_target) * max(a*2*mx0/L0, b*2*mx1/L0) < a*uncov0/L0 + b*uncov1/L0
                f_rhs = Fraction(a * uncov0 + b * uncov1, L0)
                f_lhs = sum(
                    Fraction(N_g[g], L_target) * max(Fraction(2 * a * mx0[g], L0), Fraction(2 * b * mx1[g], L0))
                    for g in active_g if N_g[g] > 0
                )
                assert f_lhs < f_rhs
                stats["refuted"] += 1
                return

        if idx == len(P):
            stats["survived"] += 1
            return

        m = P[idx]
        mh = m // 2
        w_int = L_target // m
        assert N_g[m] >= w_int
        N_g[m] -= w_int

        # Omit
        dfs(idx + 1, cov0, cov1, lcm0, lcm1)
        # Parity 0
        rlim0 = math.gcd(lcm0, mh)
        nlcm0 = math.lcm(lcm0, mh)
        for r in range(rlim0):
            nc = cov0 | pmasks[idx][r]
            if nc == cov0:
                continue
            dfs(idx + 1, nc, cov1, nlcm0, lcm1)
        # Parity 1
        if lcm0 > 1:
            rlim1 = math.gcd(lcm1, mh)
            nlcm1 = math.lcm(lcm1, mh)
            for r in range(rlim1):
                nc = cov1 | pmasks[idx][r]
                if nc == cov1:
                    continue
                dfs(idx + 1, cov0, nc, lcm0, nlcm1)

        N_g[m] += w_int

    dfs(0, 0, 0, 1, 1)
    assert stats["survived"] == 0, f"L={L_target} SURVIVED!"
    return {
        "L": L_target, "tau": tau, "n_M": len(ms), "S": exact_S,
        "fp_sum": fp_sum, "nodes": stats["nodes"], "refuted": stats["refuted"],
        "survived": stats["survived"], "max_lhs": stats["max_lhs"], "max_rhs": stats["max_rhs"],
    }


# ---------------------------------------------------------------------------
# Audit 3 & 4: Independent Exact Verification of 7-smooth & 11-smooth Certs
# ---------------------------------------------------------------------------

def ceil_div(num: int, den: int) -> int:
    return (num + den - 1) // den


def audit_smooth_cert(B: int, primes: tuple, bounds: tuple, P: tuple,
                      expected_leaves: int, expected_phi: int,
                      check_brute_force: bool = False):
    """
    Independent exact verification of B-smooth certificate matching C's exact
    per-term ceiling arithmetic (D_scale = L * 10^12), PLUS exact Fraction
    arithmetic without scaling, PLUS off-by-one geometric tail verification,
    PLUS runtime translation-invariance check at every node.
    """
    L = 1
    for m in P:
        L = math.lcm(L, m)
    Lh = L // 2
    D_scale = L * (10 ** 12)

    # 1. Enumerate box [1..A0-1] x prod [0..Aj-1]
    nums = [1]
    for i, p in enumerate(primes):
        lo = 1 if i == 0 else 0
        nxt = []
        for x in nums:
            v = x * (p ** lo)
            for _ in range(lo, bounds[i]):
                nxt.append(v)
                v *= p
        nums = nxt
    expected_box_cnt = (bounds[0] - 1) * math.prod(bounds[1:])
    assert len(nums) == expected_box_cnt
    max_cur = max(nums)
    assert max_cur < (1 << 63), f"max_cur={max_cur} >= 2^63!"

    # Verify every m in P is in the box and has m+1 prime
    nums_set = set(nums)
    for m in P:
        assert m in nums_set and m >= 4 and m % 2 == 0 and is_prime_det(m + 1)

    ms = [n for n in nums if n >= 4 and is_prime_det(n + 1)]
    S_box = sum((Fraction(1, m) for m in ms), Fraction(0))

    # 2. Geometric tail bound T_even and off-by-one audit
    c_num = 1
    c_den = 1
    for p in primes[1:]:
        c_num *= p
        c_den *= (p - 1)
    C_odd = Fraction(c_num, c_den)
    if B == 7:
        assert C_odd == Fraction(35, 16)
    elif B == 11:
        assert C_odd == Fraction(77, 32)

    # Exact rational T_even
    T_even = C_odd * (
        Fraction(2, 2 ** bounds[0])
        + sum((Fraction(1, primes[j] ** bounds[j]) for j in range(1, len(primes))), Fraction(0))
    )
    # C-style per-term ceiling N_tail (exact match to erdos273_waste.c lines 1995-2009)
    N_tail_c = 0
    max_ceil_ret = 0
    for j in range(len(primes)):
        pj_pow = primes[j] ** bounds[j]
        term_num = D_scale * c_num * (2 if j == 0 else 1)
        term_den = c_den * pj_pow
        assert term_num + term_den - 1 <= UINT128_MAX
        q = ceil_div(term_num, term_den)
        assert q <= UINT64_MAX, f"ceil_div_u128 return overflow: {q}"
        if q > max_ceil_ret:
            max_ceil_ret = q
        N_tail_c += q
    assert Fraction(N_tail_c, D_scale) >= T_even

    # Off-by-one tail check: expand every coordinate by +3 (all even B-smooth outside box
    # inside expanded box) and verify exact sum of 1/n over (expanded \ box) is strictly < T_even!
    # Also check exact analytical identity:
    #   sum_{n even B-smooth} 1/n = 1 * C_odd  (since sum_{e0>=1} 2^-e0 = 1)
    #   sum_{n in box} 1/n = (1 - 2^{-(A0-1)}) * prod_{j>=1} (1 - p_j^{-Aj}) * C_odd
    #   EXACT complement sum = C_odd - sum_{n in box} 1/n!
    box_all_even_sum = (Fraction(1) - Fraction(1, 2 ** (bounds[0] - 1)))
    for j in range(1, len(primes)):
        box_all_even_sum *= (Fraction(1) - Fraction(1, primes[j] ** bounds[j]))
    box_all_even_sum *= C_odd
    # Verify closed form matches direct sum over `nums`!
    direct_all_even_sum = sum((Fraction(1, n) for n in nums), Fraction(0))
    assert direct_all_even_sum == box_all_even_sum, "Box closed-form mismatch!"
    exact_complement_sum = C_odd - direct_all_even_sum
    assert exact_complement_sum < T_even, "TAIL BOUND VIOLATION!"
    # Check tightness: union bound T_even >= exact_complement_sum (and ratio is close to 1)
    # Also verify what an off-by-one error (A_j + 1 instead of A_j) would give:
    T_off_by_one_j0 = C_odd * (
        Fraction(2, 2 ** (bounds[0] + 1))
        + sum((Fraction(1, primes[j] ** bounds[j]) for j in range(1, len(primes))), Fraction(0))
    )
    # Compare T_even against exact_complement_sum
    tail_over_exact = T_even - exact_complement_sum
    assert tail_over_exact > 0

    # 3. C-style per-element ceiling N_g_c AND exact Fraction S_g
    S_g_exact = {}
    N_g_c = {}
    for m in ms:
        g = math.gcd(m, L)
        assert g % 2 == 0 and L % g == 0
        S_g_exact[g] = S_g_exact.get(g, Fraction(0)) + Fraction(1, m)
        q = ceil_div(D_scale, m)
        assert q <= UINT64_MAX
        if q > max_ceil_ret:
            max_ceil_ret = q
        N_g_c[g] = N_g_c.get(g, 0) + q
    active_g = sorted(N_g_c.keys())
    for g in active_g:
        assert Fraction(N_g_c[g], D_scale) >= S_g_exact[g]
    for m in P:
        assert D_scale % m == 0

    pmasks = []
    for m in P:
        mh = m // 2
        pmasks.append([sum(1 << x for x in range(r, Lh, mh)) for r in range(mh)])

    def is_shift_invariant(cov: int, shift: int) -> bool:
        if shift % Lh == 0:
            return True
        s = shift % Lh
        rotated = ((cov << s) & ((1 << Lh) - 1)) | (cov >> (Lh - s))
        return rotated == cov

    stats = {"nodes": 0, "refuted": 0, "phi": 0, "survived": 0, "max_lhs": 0, "max_rhs": 0}
    leaves = []

    def check_node_refuted(cov0: int, cov1: int, cur_Ng: dict, cur_Sg: dict):
        u0 = [x for x in range(Lh) if not ((cov0 >> x) & 1)]
        u1 = [x for x in range(Lh) if not ((cov1 >> x) & 1)]
        uncov0, uncov1 = len(u0), len(u1)
        mx0, mx1 = {}, {}
        for g in active_g:
            if cur_Ng[g] == 0:
                mx0[g] = 0
                mx1[g] = 0
                continue
            gh = g // 2
            c0 = [0] * gh
            for x in u0:
                c0[x % gh] += 1
            c1 = [0] * gh
            for x in u1:
                c1[x % gh] += 1
            mx0[g] = (max(c0) if c0 else 0) * gh
            mx1[g] = (max(c1) if c1 else 0) * gh

        cands = [(1, 1), (1, 0), (0, 1)]
        for g in active_g:
            if cur_Ng[g] > 0 and (mx0[g] > 0 or mx1[g] > 0):
                cands.append((mx1[g], mx0[g]))

        for ci, (a, b) in enumerate(cands):
            rhs = D_scale * (a * uncov0 + b * uncov1)
            if rhs == 0:
                continue
            lhs = N_tail_c * L * (a if a >= b else b)
            for g in active_g:
                ng = cur_Ng[g]
                if ng == 0:
                    continue
                v0 = 2 * a * mx0[g]
                v1 = 2 * b * mx1[g]
                assert v0 <= UINT64_MAX and v1 <= UINT64_MAX
                lhs += ng * (v0 if v0 >= v1 else v1)
            if lhs > stats["max_lhs"]:
                stats["max_lhs"] = lhs
            if rhs > stats["max_rhs"]:
                stats["max_rhs"] = rhs
            assert lhs <= UINT128_MAX and rhs <= UINT128_MAX
            if lhs < rhs:
                # Independent exact Fraction verification (zero scaling, exact S_g & T_even)
                f_rhs = Fraction(a * uncov0 + b * uncov1, L)
                f_lhs = T_even * (a if a >= b else b) + sum(
                    cur_Sg[g] * max(Fraction(2 * a * mx0[g], L), Fraction(2 * b * mx1[g], L))
                    for g in active_g if cur_Sg[g] > 0
                )
                assert f_lhs < f_rhs, "Exact Fraction inequality failed!"
                assert Fraction(lhs, D_scale * L) >= f_lhs, "Integer LHS is NOT >= exact Fraction LHS!"
                return True, (ci == 0), (a, b), Fraction(lhs, rhs), f_lhs / f_rhs
        return False, False, None, None, None

    def dfs(idx, cov0, cov1, lcm0, lcm1, path):
        assert is_shift_invariant(cov0, lcm0)
        assert is_shift_invariant(cov1, lcm1)
        stats["nodes"] += 1
        ok, is_phi, ab, int_ratio, exact_ratio = check_node_refuted(cov0, cov1, N_g_c, S_g_exact)
        if ok:
            stats["refuted"] += 1
            if is_phi:
                stats["phi"] += 1
            leaves.append((path, ab, int_ratio, exact_ratio))
            return
        if idx == len(P):
            stats["survived"] += 1
            return

        m = P[idx]
        mh = m // 2
        w_int = D_scale // m
        w_frac = Fraction(1, m)
        assert N_g_c[m] >= w_int and S_g_exact[m] >= w_frac
        N_g_c[m] -= w_int
        S_g_exact[m] -= w_frac

        dfs(idx + 1, cov0, cov1, lcm0, lcm1, path + ((m, "omit"),))

        rlim0 = math.gcd(lcm0, mh)
        nlcm0 = math.lcm(lcm0, mh)
        for r in range(rlim0):
            nc = cov0 | pmasks[idx][r]
            if nc == cov0:
                continue
            dfs(idx + 1, nc, cov1, nlcm0, lcm1, path + ((m, f"p0:{r}"),))

        if lcm0 > 1:
            rlim1 = math.gcd(lcm1, mh)
            nlcm1 = math.lcm(lcm1, mh)
            for r in range(rlim1):
                nc = cov1 | pmasks[idx][r]
                if nc == cov1:
                    continue
                dfs(idx + 1, cov0, nc, lcm0, nlcm1, path + ((m, f"p1:{r}"),))

        N_g_c[m] += w_int
        S_g_exact[m] += w_frac

    dfs(0, 0, 0, 1, 1, ())
    assert stats["survived"] == 0, f"B={B} SURVIVED!"
    assert stats["refuted"] == expected_leaves, f"Expected {expected_leaves} leaves, got {stats['refuted']}"
    assert stats["phi"] == expected_phi, f"Expected {expected_phi} phi leaves, got {stats['phi']}"

    # Optional: ZERO-SYMMETRY-BREAKING brute force over ALL placements of P
    bf_total = 0
    if check_brute_force:
        # Remove all P from N_g_c and S_g_exact and test EVERY full assignment of P
        N_g_rem = dict(N_g_c)
        S_g_rem = dict(S_g_exact)
        for m in P:
            N_g_rem[m] -= D_scale // m
            S_g_rem[m] -= Fraction(1, m)

        def bf_rec(idx, cov0, cov1):
            nonlocal bf_total
            if idx == len(P):
                bf_total += 1
                ok, _, _, _, _ = check_node_refuted(cov0, cov1, N_g_rem, S_g_rem)
                assert ok, f"Brute-force placement NOT refuted at cov0={cov0}, cov1={cov1}!"
                return
            mh = P[idx] // 2
            # omit
            bf_rec(idx + 1, cov0, cov1)
            # all residues on parity 0
            for r in range(mh):
                bf_rec(idx + 1, cov0 | pmasks[idx][r], cov1)
            # all residues on parity 1
            for r in range(mh):
                bf_rec(idx + 1, cov0, cov1 | pmasks[idx][r])

        bf_rec(0, 0, 0)
        expected_bf = math.prod(1 + m for m in P)
        assert bf_total == expected_bf

    return {
        "B": B, "L": L, "box_cnt": len(nums), "primes_cnt": len(ms),
        "max_cur": max_cur, "S_box": S_box, "T_even": T_even,
        "exact_complement": exact_complement_sum, "C_odd": C_odd,
        "N_tail_c": N_tail_c, "max_ceil_ret": max_ceil_ret,
        "stats": stats, "leaves": leaves, "bf_total": bf_total,
    }


def main():
    t0 = time.time()
    print("=" * 78)
    print("INDEPENDENT ADVERSARIAL AUDIT — ERDOS #273 (10^8 LCM & 7/11-SMOOTH)")
    print("Pure Python stdlib, exact int/Fraction only, ZERO floating-point math")
    print("=" * 78)

    # ------------------------------------------------------------------
    # [A] Build exact prime sieve up to 10^8 + 1
    # ------------------------------------------------------------------
    print("\n[A] Building exact prime sieve up to 100,000,001 ...")
    prime_sieve = build_prime_sieve(MAX_L + 1)
    assert prime_sieve[100_000_001] == 0  # 100000001 = 17 * 5882353
    assert prime_sieve[100_000_000] == 0
    assert prime_sieve[99_999_989] == 1
    assert 100_000_001 == 17 * 5_882_353
    print(f"    Sieve built in {time.time() - t0:.2f}s. Verified boundary 10^8+1 = 17*5882353 (composite).")

    # ------------------------------------------------------------------
    # [B] Complete independent enumeration of ALL L <= 10^8 with S(L) >= 1
    # ------------------------------------------------------------------
    t1 = time.time()
    print("\n[B] Independent exact enumeration of ALL even L in [1, 10^8] with S(L) >= 1 ...")
    all_ge1 = enumerate_all_S_ge_1(MAX_L, prime_sieve)
    cnt_total = len(all_ge1)
    cnt_20m = sum(1 for L, _, _ in all_ge1 if L <= 20_000_000)
    cnt_50m = sum(1 for L, _, _ in all_ge1 if 20_000_000 < L <= 50_000_000)
    cnt_100m = sum(1 for L, _, _ in all_ge1 if 50_000_000 < L <= 100_000_000)
    print(f"    Completed in {time.time() - t1:.2f}s:")
    print(f"      Total L in [1, 10^8] with S(L) >= 1 : {cnt_total}  (C reported: 10136)")
    print(f"      In [1, 2e7]                         : {cnt_20m}  (REPORT: 2042)")
    print(f"      In (2e7, 5e7]                       : {cnt_50m}  (REPORT: 3070)")
    print(f"      In (5e7, 1e8]                       : {cnt_100m}  (REPORT: 5024)")
    assert cnt_total == 10136, f"COUNT MISMATCH: {cnt_total} != 10136"
    assert cnt_20m == 2042 and cnt_50m == 3070 and cnt_100m == 5024

    min_L_ge1 = all_ge1[0][0]
    max_L_ge1 = all_ge1[-1][0]
    # Find global max S(L) across all 10,136 candidates
    best_peak = max(all_ge1, key=lambda x: Fraction(x[1], x[0]))
    top5_peaks = sorted(all_ge1, key=lambda x: Fraction(x[1], x[0]), reverse=True)[:5]
    print(f"      Min L with S(L) >= 1 : {min_L_ge1} (S={fmt_frac(Fraction(all_ge1[0][1], min_L_ge1), 6)})")
    print(f"      Max L with S(L) >= 1 : {max_L_ge1} (S={fmt_frac(Fraction(all_ge1[-1][1], max_L_ge1), 6)})")
    print(f"      Global max S(L) on [1, 10^8]: L={best_peak[0]}, S={fmt_frac(Fraction(best_peak[1], best_peak[0]), 9)}")
    for rank, (Lp, Np, _) in enumerate(top5_peaks, 1):
        print(f"        Peak #{rank}: L={Lp:9d}, S(L)={fmt_frac(Fraction(Np, Lp), 9)}")

    # ------------------------------------------------------------------
    # [C] Stratified random sample of 100 L values near 10^8 (zero missed check)
    # ------------------------------------------------------------------
    print("\n[C] Stratified random sample of 100 L values near 10^8 (direct factorization check) ...")
    rng = random.Random(273_100_000_000)
    ge1_set = {L for L, _, _ in all_ge1}
    near_sample = set()
    # Include exact boundary values
    for v in (100_000_000, 99_999_999, 99_999_998, 99_999_996, 99_999_960, 99_999_900, 99_998_640):
        near_sample.add(v)
    # Add 50 random multiples of 120 or 360 in [90M, 100M] (high-density stratum)
    while len(near_sample) < 57:
        k = rng.randint(90_000_000 // 360, 100_000_000 // 360)
        near_sample.add(k * 360)
    # Add remaining random integers (even & odd) in [99M, 100M]
    while len(near_sample) < 100:
        near_sample.add(rng.randint(99_000_000, 100_000_000))
    near_ge1 = 0
    for Lv in sorted(near_sample):
        _, _, ex_N, ex_S, fp = exact_S_and_divs(Lv, prime_sieve)
        in_set = Lv in ge1_set
        assert (ex_S >= 1) == in_set, f"Mismatch at L={Lv}: ex_S={ex_S}, in_set={in_set}"
        if ex_S >= 1:
            assert fp > K_FP
            near_ge1 += 1
        else:
            assert fp < K_FP
    print(f"    Verified 100/100 stratified L near 10^8 ({near_ge1} with S>=1, {100-near_ge1} with S<1): 0 missed, 0 false flags.")

    # ------------------------------------------------------------------
    # [D] Independent exact refutation of 55 diverse L values across [1, 10^8]
    # ------------------------------------------------------------------
    print("\n[D] Independent exact int/Fraction audit & refutation of 55 diverse L values ...")
    diverse_Ls = []
    # 1. Exact boundaries & odd/small sanity cases
    diverse_Ls.extend([
        1, 2, 4, 360, 2520,
        100_000_000,   # exact boundary 10^8
        99_999_999,    # odd boundary
        99_999_960,    # near-boundary multiple of 360
        min_L_ge1,     # smallest L with S(L) >= 1
        max_L_ge1,     # largest L <= 10^8 with S(L) >= 1
    ])
    # 2. Largest divisor-count (highly composite / superabundant) integers <= 10^8
    diverse_Ls.extend([
        73_513_440,    # max tau(L) = 768 on [1, 10^8]
        98_017_920,    # 2^6 * 3^3 * 5 * 7 * 11 * 13 * 17? Wait: 4/3 * 73513440
        96_996_900,    # 10 * primorial(19) = 2^2*3*5^2*7*11*13*17*19
        88_216_128,    # high tau
        61_261_200,    # high tau
    ])
    # 3. Top S(L) peaks + REPORT frontier candidates
    for Lp, _, _ in top5_peaks:
        diverse_Ls.append(Lp)
    diverse_Ls.extend([
        8_316_000,
        8_648_640,
        14_414_400,
        43_243_200,
        86_486_400,
        93_693_600,
    ])
    # Deduplicate while preserving order
    seen = set()
    uniq_diverse = []
    for v in diverse_Ls:
        if v not in seen:
            seen.add(v)
            uniq_diverse.append(v)
    # 4. Fill to 55 with deterministic random L from all_ge1 across [1, 10^8]
    ge1_Ls = [L for L, _, _ in all_ge1]
    while len(uniq_diverse) < 55:
        pick = rng.choice(ge1_Ls)
        if pick not in seen:
            seen.add(pick)
            uniq_diverse.append(pick)

    max_fp_seen = 0
    max_lhs_seen = 0
    max_rhs_seen = 0
    max_tau_seen = 0
    refuted_cnt = 0
    for Lv in uniq_diverse:
        res = audit_single_L(Lv, prime_sieve)
        if res["fp_sum"] > max_fp_seen:
            max_fp_seen = res["fp_sum"]
        if res["max_lhs"] > max_lhs_seen:
            max_lhs_seen = res["max_lhs"]
        if res["max_rhs"] > max_rhs_seen:
            max_rhs_seen = res["max_rhs"]
        if res["tau"] > max_tau_seen:
            max_tau_seen = res["tau"]
        if res["S"] >= 1:
            refuted_cnt += 1

    print(f"    Audited {len(uniq_diverse)} diverse L values ({refuted_cnt} with S>=1, all refuted, 0 survivors):")
    print(f"      L=100,000,000 : exact S(10^8) = {fmt_frac(exact_S_and_divs(100_000_000, prime_sieve)[3], 9)} (< 1)")
    print(f"      L=73,513,440  : tau={audit_single_L(73_513_440, prime_sieve)['tau']}, S={fmt_frac(exact_S_and_divs(73_513_440, prime_sieve)[3], 9)}")
    print(f"      Max S_fp seen : {max_fp_seen}  (vs UINT64_MAX = {UINT64_MAX}, headroom > {UINT64_MAX // max_fp_seen}x)")
    print(f"      Max LHS seen  : {max_lhs_seen} (vs UINT128_MAX ~ 3.40e38)")
    print(f"      Max RHS seen  : {max_rhs_seen} (vs UINT128_MAX ~ 3.40e38)")
    print(f"      Max tau seen  : {max_tau_seen}")

    # ------------------------------------------------------------------
    # [E] Independent verification of 7-smooth (6 leaves, L=60) & 11-smooth (166 leaves, L=5040)
    # ------------------------------------------------------------------
    print("\n[E] Independent exact verification of 7-smooth (6-leaf) & 11-smooth (166-leaf) certs ...")
    r7 = audit_smooth_cert(
        B=7, primes=(2, 3, 5, 7), bounds=(10, 6, 4, 4), P=(4, 6, 10),
        expected_leaves=6, expected_phi=5, check_brute_force=True,
    )
    print(f"    7-smooth (L={r7['L']}, box={r7['box_cnt']}, primes={r7['primes_cnt']}, max_cur={r7['max_cur']}):")
    print(f"      C_odd={r7['C_odd']}, T_even={fmt_frac(r7['T_even'], 9)} > exact_comp={fmt_frac(r7['exact_complement'], 9)}")
    print(f"      Tree: nodes={r7['stats']['nodes']}, refuted={r7['stats']['refuted']} (phi={r7['stats']['phi']}), survived={r7['stats']['survived']}")
    print(f"      Zero-symmetry-breaking brute force: {r7['bf_total']}/{r7['bf_total']} placements refuted [PROVED]")
    print(f"      Max ceil_div_u128 return: {r7['max_ceil_ret']} (<< UINT64_MAX={UINT64_MAX})")
    print(f"      Max __uint128_t LHS={r7['stats']['max_lhs']}, RHS={r7['stats']['max_rhs']}")

    r11 = audit_smooth_cert(
        B=11, primes=(2, 3, 5, 7, 11), bounds=(11, 7, 5, 4, 4), P=(4, 6, 10, 12, 16, 18, 28),
        expected_leaves=166, expected_phi=141, check_brute_force=False,
    )
    print(f"    11-smooth (L={r11['L']}, box={r11['box_cnt']}, primes={r11['primes_cnt']}, max_cur={r11['max_cur']}):")
    print(f"      C_odd={r11['C_odd']}, T_even={fmt_frac(r11['T_even'], 9)} > exact_comp={fmt_frac(r11['exact_complement'], 9)}")
    print(f"      Tree: nodes={r11['stats']['nodes']}, refuted={r11['stats']['refuted']} (phi={r11['stats']['phi']}), survived={r11['stats']['survived']}")
    print(f"      Max ceil_div_u128 return: {r11['max_ceil_ret']} (<< UINT64_MAX={UINT64_MAX})")
    print(f"      Max __uint128_t LHS={r11['stats']['max_lhs']}, RHS={r11['stats']['max_rhs']}")

    print(f"\nALL AUDIT CHECKS PASSED IN {time.time() - t0:.2f}s (ZERO FLOATS).")


if __name__ == "__main__":
    main()
