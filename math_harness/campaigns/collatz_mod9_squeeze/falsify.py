#!/usr/bin/env python3
"""
Exact falsification & exhaustive verification for Campaign 2: collatz_mod9_squeeze.

Verifies all 5 deterministic mod-9 Collatz theorems across all
n in [1, 10000] with 3 ∤ n and k in [1, 50], plus the exact rational
frequency gap 6309/10000 > 38/63.
"""

from fractions import Fraction


def collatz_T(n: int) -> int:
    return (3 * n + 1) // 2 if (n % 2 == 1) else (n // 2)


def main() -> int:
    n_max = 10000
    k_max = 50

    tested_n = 0
    tested_odd_n = 0
    tested_pairs = 0
    survival_floor_hits = 0

    for n in range(1, n_max + 1):
        if n % 3 == 0:
            continue
        tested_n += 1

        # Theorem 1: odd_step_mod9
        if n % 2 == 1:
            tested_odd_n += 1
            nxt = collatz_T(n)
            assert nxt % 9 in (2, 8), f"odd_step_mod9 failed for n={n}: T(n)={nxt}, mod9={nxt % 9}"

        # Theorem 2: not_dvd3_preserved
        nxt0 = collatz_T(n)
        assert nxt0 % 3 != 0, f"not_dvd3_preserved failed for n={n}: T(n)={nxt0}"

        # Theorems 3, 4, 5 along trajectory k = 1..50
        cur = n
        odd_cnt = 0
        mod9_cnt = 0
        for k in range(1, k_max + 1):
            tested_pairs += 1
            if cur % 2 == 1:
                odd_cnt += 1
            nxt = collatz_T(cur)
            if nxt % 9 in (2, 8):
                mod9_cnt += 1
            cur = nxt

            # Theorem 3: iter_not_dvd3
            assert cur % 3 != 0, f"iter_not_dvd3 failed at n={n}, k={k}: cur={cur}"

            # Theorem 4: mod9_ge_oddCount
            assert odd_cnt <= mod9_cnt, (
                f"mod9_ge_oddCount failed at n={n}, k={k}: odd={odd_cnt}, mod9={mod9_cnt}"
            )

            # Theorem 5: mod9_even_cycle_bound
            if 6309 * k <= 10000 * odd_cnt:
                survival_floor_hits += 1
                assert 6309 * k <= 10000 * mod9_cnt, (
                    f"mod9_even_cycle_bound failed at n={n}, k={k}: odd={odd_cnt}, mod9={mod9_cnt}"
                )

    # Exact rational comparison: 6309/10000 > 38/63
    lhs = Fraction(6309, 10000)
    rhs = Fraction(38, 63)
    assert lhs > rhs, f"Expected {lhs} > {rhs}"
    assert 6309 * 63 == 397467
    assert 38 * 10000 == 380000
    assert 6309 * 63 > 38 * 10000
    gap = lhs - rhs
    assert gap == Fraction(17467, 630000)

    print(
        f"SURVIVED: tested_n={tested_n}, tested_odd_n={tested_odd_n}, "
        f"tested_pairs={tested_pairs}, survival_floor_hits={survival_floor_hits}, "
        f"gap={lhs} - {rhs} = {gap} (397467 > 380000)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
