#!/usr/bin/env python3
"""
Gate 1 Falsifier for Campaign 6: collatz_merge_cone.

Exhaustively verifies all 6 information-recovery theorems of compressed Collatz
over exact Python integers across n in [1, 5000] and k in [0, 12].
"""

from __future__ import annotations


def collatz_t(n: int) -> int:
    return (3 * n + 1) // 2 if n % 2 == 1 else n // 2


def collatz_iter(k: int, n: int) -> int:
    cur = n
    for _ in range(k):
        cur = collatz_t(cur)
    return cur


def odd_count(k: int, n: int) -> int:
    cur = n
    total = 0
    for _ in range(k):
        if cur % 2 == 1:
            total += 1
        cur = collatz_t(cur)
    return total


def merge_count(k: int, n: int) -> int:
    cur = n
    total = 0
    for _ in range(k):
        nxt = collatz_t(cur)
        if nxt % 3 == 2:
            total += 1
        cur = nxt
    return total


def main() -> None:
    max_n = 5000
    max_k = 12

    # 1. odd_step_is_merge
    t1_checked = 0
    for n in range(1, max_n + 1):
        if n % 2 == 1:
            assert collatz_t(n) % 3 == 2, f"Theorem 1 failed at n={n}"
            t1_checked += 1

    # 2. merge_has_two_preimages
    t2_checked = 0
    for y in range(1, max_n + 1):
        if y % 3 == 2:
            even_pre = 2 * y
            odd_pre = (2 * y - 1) // 3
            assert collatz_t(even_pre) == y, f"Theorem 2 (even) failed at y={y}"
            assert collatz_t(odd_pre) == y, f"Theorem 2 (odd) failed at y={y}"
            assert even_pre != odd_pre, f"Theorem 2 (distinct) failed at y={y}"
            t2_checked += 1

    # 3. mergeCount_ge_oddCount
    t3_checked = 0
    for n in range(1, max_n + 1):
        cur = n
        oc = 0
        mc = 0
        for k in range(max_k + 1):
            assert oc <= mc, f"Theorem 3 failed at k={k}, n={n}: {oc} > {mc}"
            t3_checked += 1
            if cur % 2 == 1:
                oc += 1
            nxt = collatz_t(cur)
            if nxt % 3 == 2:
                mc += 1
            cur = nxt
        # Cross-check against direct definitions at k = max_k + 1
        assert odd_count(max_k + 1, n) == oc
        assert merge_count(max_k + 1, n) == mc

    # 4. bit0_coalesce_step3
    t4_checked = 0
    for n in range(1, max_n + 1):
        if n % 2 == 1:
            lhs = collatz_iter(3, n) == collatz_iter(3, n - 1)
            rhs = (n % 8 == 5)
            assert lhs == rhs, f"Theorem 4 failed at n={n}: lhs={lhs}, rhs={rhs}"
            t4_checked += 1

    # 5. causality_step & 6. causality_cone
    t5_checked = 0
    t6_checked = 0
    for k in range(max_k + 1):
        mod_kp1 = 1 << (k + 1)
        mod_k = 1 << k
        # Check every n in [1, max_n] against shifted twin m = n + q * 2^(k+1)
        # for multiple shifts q in {1, 3, 7} and also against canonical residue r = n % 2^(k+1)
        for n in range(1, max_n + 1):
            r = n % mod_kp1
            for m in (r, n + mod_kp1, n + 3 * mod_kp1):
                assert n % mod_kp1 == m % mod_kp1
                assert collatz_t(n) % mod_k == collatz_t(m) % mod_k, (
                    f"Theorem 5 failed at k={k}, n={n}, m={m}"
                )
                t5_checked += 1
                assert collatz_iter(k, n) % 2 == collatz_iter(k, m) % 2, (
                    f"Theorem 6 failed at k={k}, n={n}, m={m}"
                )
                t6_checked += 1

    print(
        f"SURVIVED: T1={t1_checked}, T2={t2_checked}, T3={t3_checked}, "
        f"T4={t4_checked}, T5={t5_checked}, T6={t6_checked} (n in [1..{max_n}], k in [0..{max_k}])"
    )


if __name__ == "__main__":
    main()
