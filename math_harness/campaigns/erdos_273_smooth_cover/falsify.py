#!/usr/bin/env python3
"""
Exact zero-float falsifier and independent cross-checker for Campaign #38
(`erdos_273_smooth_cover`).

Uses pure Python stdlib with exact `int` / `Fraction` arithmetic only.
Verifies:
  1. `erdos273_modulus_even` + sharpness guard (m = 1 gives prime 2, odd).
  2. `covering_reciprocal_sum_ge_one` + sharpness guard.
  3. `selfridge_p3_covering_exists` (exact L = 360, 12-congruence 5-smooth witness).
  4. `seven_smooth_box_tail_bound` (exact geometric tail inequality on large finite shells).
  5. `parity_dual_covering_ineq` (exact Nat inequality on even-modulus covering systems).
  6. `no_7smooth_erdos273_covering` (864-point box, 585 composite witnesses, 278 primes,
     exact D = 10^6 bucket sums, and all 6 canonical leaves on L = 60).
  7. Independent exact cross-check of the unconditional 11-smooth 166-leaf certificate
     (L = 5040, P = [4, 6, 10, 12, 16, 18, 28], box (11, 7, 5, 4, 4), 0 survivors).
"""

from fractions import Fraction
import math


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    assert n < 3317044064679887385961981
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


def smallest_factor(n: int) -> int:
    if n < 2:
        return 0
    d = 2
    while d * d <= n:
        if n % d == 0:
            return d
        d += 1
    return 0


def is_smooth(n: int, primes) -> bool:
    if n <= 0:
        return False
    x = n
    for p in primes:
        while x % p == 0:
            x //= p
    return x == 1


def is_covering_system(S) -> bool:
    mods = [m for _, m in S]
    if any(m <= 0 for m in mods) or len(mods) != len(set(mods)):
        return False
    L = 1
    for m in mods:
        L = math.lcm(L, m)
    for n in range(L):
        if not any(n % m == r % m for r, m in S):
            return False
    return True


def ceil_mul(f: Fraction, scale: int) -> int:
    num = f.numerator * scale
    den = f.denominator
    return (num + den - 1) // den


def check_theorem_1_modulus_even():
    for m in range(4, 10001):
        if is_prime(m + 1):
            assert m % 2 == 0, f"Odd Erdos273 modulus {m}"
    # Sharpness: dropping 4 <= m allows m = 1 (1 + 1 = 2 prime, odd)
    assert is_prime(1 + 1) and (1 % 2 == 1)
    print("[OK] T1 erdos273_modulus_even + sharpness (m=1 odd)")


def check_theorem_2_and_3_selfridge():
    selfridge = [
        (0, 2), (3, 4), (5, 6), (9, 10), (9, 12), (13, 18),
        (25, 30), (25, 36), (37, 40), (13, 60), (1, 72), (1, 180),
    ]
    assert len(selfridge) == 12
    assert is_covering_system(selfridge)
    mods = [m for _, m in selfridge]
    assert math.lcm(*mods) == 360
    for m in mods:
        assert m >= 2 and is_prime(m + 1) and is_smooth(m, (2, 3, 5, 7))
    # T2 check on Selfridge (M = 360) and sharpness
    M = 360
    rec_sum = sum(M // m for m in mods)
    assert rec_sum >= M
    # Sharpness for T2: reciprocal sum < 1 cannot cover
    non_cover = [(0, 4), (1, 6), (2, 10)]
    assert not is_covering_system(non_cover)
    assert sum(Fraction(1, m) for _, m in non_cover) < 1
    print(f"[OK] T2 covering_reciprocal_sum_ge_one & T3 selfridge_p3_covering_exists (L=360, sum={rec_sum}/{M})")


def check_theorem_4_tail_bound():
    den = 16 * (2 ** 10) * (3 ** 6) * (5 ** 4) * (7 ** 4)
    num = 35 * (
        2 * (3 ** 6) * (5 ** 4) * (7 ** 4)
        + (2 ** 10) * (5 ** 4) * (7 ** 4)
        + (2 ** 10) * (3 ** 6) * (7 ** 4)
        + (2 ** 10) * (3 ** 6) * (5 ** 4)
    )
    tail_frac = Fraction(num, den)
    # Check finite shell strictly outside (10, 6, 4, 4) inside (14, 9, 6, 5)
    T = []
    for a in range(1, 14):
        for b in range(9):
            for c in range(6):
                for d in range(5):
                    if a < 10 and b < 6 and c < 4 and d < 4:
                        continue
                    T.append((2 ** a) * (3 ** b) * (5 ** c) * (7 ** d))
    assert len(T) == len(set(T))
    shell_sum = sum((Fraction(1, n) for n in T), Fraction(0))
    assert shell_sum < tail_frac, "Tail bound violated on finite shell!"
    # Check Lean scaled integer ceiling 11685 / 10^6
    D = 10 ** 6
    assert D * num <= 11685 * den
    assert D * num > 11684 * den
    print(f"[OK] T4 seven_smooth_box_tail_bound (shell |T|={len(T)}, ceil(10^6*T)=11685)")


def check_theorem_5_parity_dual():
    # Test exact Nat inequality from parity_dual_covering_ineq on Selfridge S (all even moduli)
    S = [
        (0, 2), (3, 4), (5, 6), (9, 10), (9, 12), (13, 18),
        (25, 30), (25, 36), (37, 40), (13, 60), (1, 72), (1, 180),
    ]
    Lh = 30
    L = 2 * Lh
    M = 360
    Core = [p for p in S if p[1] in (4, 6, 10)]
    Rest = [p for p in S if p[1] not in (4, 6, 10)]
    BoxRest = Rest[:5]
    TailRest = Rest[5:]

    def covered_by(core, n):
        return any(n % m == r % m for r, m in core)

    E0 = [x for x in range(Lh) if not covered_by(Core, 2 * x)]
    E1 = [x for x in range(Lh) if not covered_by(Core, 2 * x + 1)]

    def mx_val(E, g):
        gh = g // 2
        best = max(sum(1 for x in E if x % gh == c) for c in range(gh))
        return gh * best

    for a, b in [(1, 1), (4, 5), (7, 3), (1, 0), (0, 1), (0, 0)]:
        lhs = M * (a * len(E0) + b * len(E1))
        rhs_box = sum(
            (M // p[1]) * max(2 * a * mx_val(E0, math.gcd(p[1], L)),
                              2 * b * mx_val(E1, math.gcd(p[1], L)))
            for p in BoxRest
        )
        rhs_tail = L * max(a, b) * sum(M // p[1] for p in TailRest)
        assert lhs <= rhs_box + rhs_tail, f"Dual failed for ({a},{b})"
    print("[OK] T5 parity_dual_covering_ineq verified on 6 weight vectors")


def check_theorem_6_7smooth_cert():
    D = 10 ** 6
    N_tail = 11685
    valid = []
    comp_count = 0
    lt4_count = 0
    for i in range(9):
        for b in range(6):
            for c in range(4):
                for d in range(4):
                    n = (2 ** (i + 1)) * (3 ** b) * (5 ** c) * (7 ** d)
                    if n < 4:
                        lt4_count += 1
                    else:
                        f = smallest_factor(n + 1)
                        if f == 0:
                            assert is_prime(n + 1)
                            valid.append(n)
                        else:
                            assert 1 < f < n + 1 and (n + 1) % f == 0
                            comp_count += 1
    assert lt4_count == 1 and comp_count == 585 and len(valid) == 278
    assert lt4_count + comp_count + len(valid) == 864

    buckets = {g: 0 for g in (2, 4, 6, 10, 12, 20, 30, 60)}
    for m in valid:
        g = math.gcd(m, 60)
        buckets[g] += (D + m - 1) // m
    expected_buckets = {
        2: 0, 4: 369435, 6: 266413, 10: 120421,
        12: 167090, 20: 46100, 30: 55309, 60: 39218,
    }
    assert buckets == expected_buckets, f"Bucket mismatch: {buckets}"

    def covered_by(core, n):
        return any(n % m == r % m for r, m in core)

    def mx_val(E, g):
        gh = g // 2
        best = max(sum(1 for x in E if x % gh == c) for c in range(gh))
        return gh * best

    leaves = [
        ("4:omit", [], [4], 1, 1),
        ("4:0, 6:omit", [(0, 4)], [4, 6], 1, 1),
        ("4:0, 6:0", [(0, 4), (0, 6)], [4, 6], 1, 1),
        ("4:0, 6:1, 10:omit", [(0, 4), (1, 6)], [4, 6, 10], 1, 1),
        ("4:0, 6:1, 10:0", [(0, 4), (1, 6), (0, 10)], [4, 6, 10], 1, 1),
        ("4:0, 6:1, 10:1", [(0, 4), (1, 6), (1, 10)], [4, 6, 10], 4, 5),
    ]
    for label, core, excl, a, b in leaves:
        E0 = [x for x in range(30) if not covered_by(core, 2 * x)]
        E1 = [x for x in range(30) if not covered_by(core, 2 * x + 1)]
        w = {g: max(2 * a * mx_val(E0, g), 2 * b * mx_val(E1, g)) for g in expected_buckets}
        box_tot = sum(expected_buckets[g] * w[g] for g in expected_buckets)
        excl_tot = sum(((D + m - 1) // m) * w[math.gcd(m, 60)] for m in excl)
        lhs = box_tot + 60 * max(a, b) * N_tail
        rhs = D * (a * len(E0) + b * len(E1)) + excl_tot
        assert lhs < rhs, f"Leaf {label} failed: {lhs} >= {rhs}"
    print("[OK] T6 no_7smooth_erdos273_covering (864 box, 278 primes, 6/6 leaves closed)")


def check_11smooth_166leaf_cert():
    primes = (2, 3, 5, 7, 11)
    bounds = (11, 7, 5, 4, 4)
    P = [4, 6, 10, 12, 16, 18, 28]
    L = 1
    for m in P:
        L = math.lcm(L, m)
    assert L == 5040
    Lh = L // 2

    nums = [1]
    for i, p in enumerate(primes):
        nxt = []
        lo = 1 if i == 0 else 0
        for x in nums:
            v = x * (p ** lo)
            for _ in range(lo, bounds[i]):
                nxt.append(v)
                v *= p
        nums = nxt
    assert len(nums) == 5600
    ms = [n for n in nums if n >= 4 and is_prime(n + 1)]
    assert len(ms) == 1397

    c_odd = Fraction(1)
    for p in primes[1:]:
        c_odd *= Fraction(p, p - 1)
    assert c_odd == Fraction(77, 32)
    tail = c_odd * (
        Fraction(2, 2 ** bounds[0])
        + sum((Fraction(1, primes[j] ** bounds[j]) for j in range(1, len(primes))), Fraction(0))
    )

    S_g = {d: Fraction(0) for d in range(2, L + 1, 2) if L % d == 0}
    for m in ms:
        S_g[math.gcd(m, L)] += Fraction(1, m)
    D = L * (10 ** 12)
    active_g = [g for g in sorted(S_g.keys()) if S_g[g] > 0]
    N_g = {g: ceil_mul(S_g[g], D) for g in active_g}
    N_tail = ceil_mul(tail, D)

    pmasks = []
    for m in P:
        mh = m // 2
        m_list = []
        for r in range(mh):
            mask = 0
            for x in range(r, Lh, mh):
                mask |= (1 << x)
            m_list.append(mask)
        pmasks.append(m_list)

    stats = {"nodes": 0, "refuted": 0, "survived": 0}

    def dfs(idx, cov0, cov1, lcm0, lcm1):
        stats["nodes"] += 1
        u0_pts = [x for x in range(Lh) if not ((cov0 >> x) & 1)]
        u1_pts = [x for x in range(Lh) if not ((cov1 >> x) & 1)]
        uncov0 = len(u0_pts)
        uncov1 = len(u1_pts)
        mx0 = {}
        mx1 = {}
        for g in active_g:
            if N_g[g] == 0:
                continue
            gh = g // 2
            b0 = [0] * gh
            for x in u0_pts:
                b0[x % gh] += 1
            b1 = [0] * gh
            for x in u1_pts:
                b1[x % gh] += 1
            mx0[g] = (max(b0) if b0 else 0) * gh
            mx1[g] = (max(b1) if b1 else 0) * gh

        cands = [(1, 1), (1, 0), (0, 1)]
        for g in active_g:
            if N_g[g] == 0:
                continue
            if mx0[g] > 0 or mx1[g] > 0:
                cands.append((mx1[g], mx0[g]))
        for a, b in cands:
            rhs = D * (a * uncov0 + b * uncov1)
            if rhs == 0:
                continue
            lhs = N_tail * L * (a if a >= b else b)
            for g in active_g:
                ng = N_g[g]
                if ng == 0:
                    continue
                v0 = 2 * a * mx0[g]
                v1 = 2 * b * mx1[g]
                lhs += ng * (v0 if v0 >= v1 else v1)
                if lhs >= rhs:
                    break
            if lhs < rhs:
                stats["refuted"] += 1
                return

        if idx == len(P):
            stats["survived"] += 1
            return

        m = P[idx]
        mh = m // 2
        w_int = D // m
        N_g[m] -= w_int

        dfs(idx + 1, cov0, cov1, lcm0, lcm1)
        rlim0 = math.gcd(lcm0, mh)
        nlcm0 = math.lcm(lcm0, mh)
        for r in range(rlim0):
            nc = cov0 | pmasks[idx][r]
            if nc == cov0:
                continue
            dfs(idx + 1, nc, cov1, nlcm0, lcm1)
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
    assert stats["survived"] == 0 and stats["refuted"] == 166 and stats["nodes"] == 226
    print(f"[OK] 11-smooth cross-check (L=5040, box=5600/1397, nodes={stats['nodes']}, leaves={stats['refuted']}, survived=0)")


def main():
    check_theorem_1_modulus_even()
    check_theorem_2_and_3_selfridge()
    check_theorem_4_tail_bound()
    check_theorem_5_parity_dual()
    check_theorem_6_7smooth_cert()
    check_11smooth_166leaf_cert()
    print("ALL ZERO-FLOAT CHECKS PASSED.")


if __name__ == "__main__":
    main()
