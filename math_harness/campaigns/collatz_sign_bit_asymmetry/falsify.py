#!/usr/bin/env python3
"""
Falsifier-First exact verification for Campaign 9 (`collatz_sign_bit_asymmetry`).

Exhaustively tests all 6 formalized theorems of `namespace CollatzSignBit`
over exact Python integers for all n < 4096 and r in 0..12, plus Track 38's
r = 2 bifurcation ({5, 7, 10} birth and runaway seed witness 65).
"""

from __future__ import annotations


def carry_save_step(s: int, c: int) -> tuple[int, int]:
    return (s ^ c, (s & c) << 1)


def carry_save_iter(r: int, s: int, c: int) -> tuple[int, int]:
    for _ in range(r):
        s, c = carry_save_step(s, c)
    return s, c


def init_s_plus(n: int) -> int:
    return (2 * n) ^ n ^ 1


def init_c_plus(n: int) -> int:
    return (((2 * n) & n) | ((2 * n) & 1) | (n & 1)) << 1


def tr_plus(r: int, n: int) -> int:
    if n % 2 == 1:
        return carry_save_iter(r, init_s_plus(n), init_c_plus(n))[0] // 2
    return n // 2


def init_s_minus(n: int) -> int:
    return (2 * n) ^ (n - 1)


def init_c_minus(n: int) -> int:
    return ((2 * n) & (n - 1)) << 1


def tr_minus(r: int, n: int) -> int:
    if n % 2 == 1:
        return carry_save_iter(r, init_s_minus(n), init_c_minus(n))[0] // 2
    return n // 2


def cr_minus(r: int, n: int) -> int:
    return carry_save_iter(r, init_s_minus(n), init_c_minus(n))[1]


def main() -> None:
    N_MAX = 4096
    R_MAX = 12
    checks = 0

    # Theorems 1 & 2: Exact single-bit carry identity for all odd n < 4096
    for n in range(1, N_MAX, 2):
        assert init_s_plus(n) == init_s_minus(n), f"initS mismatch at n={n}"
        assert init_c_plus(n) == (init_c_minus(n) | 2), f"initC mismatch at n={n}"
        checks += 2

    # Theorem 3: T_0^+ == T_0^- on ALL n < 4096 (even and odd, including 0)
    for n in range(N_MAX):
        assert tr_plus(0, n) == tr_minus(0, n), f"Tr_0 mismatch at n={n}"
        checks += 1

    # Theorems 4 & 5: Conservation law (odd n) & 2^(r+1) | cr_minus (all n)
    for r in range(R_MAX + 1):
        mod = 1 << (r + 1)
        for n in range(N_MAX):
            c_val = cr_minus(r, n)
            assert c_val % mod == 0, f"Divisibility failed at r={r}, n={n}"
            if n % 2 == 1:
                t_val = tr_minus(r, n)
                assert 3 * n - 1 == 2 * t_val + c_val, f"Conservation failed at r={r}, n={n}"
        checks += 1

    # Theorem 6: Cycle {5, 7, 10} born at r = 2 (and not yet closed at r = 0, 1)
    assert tr_minus(2, 5) == 7
    assert tr_minus(2, 7) == 10
    assert tr_minus(2, 10) == 5
    assert tr_minus(0, 5) == 7 and tr_minus(0, 7) != 10
    assert tr_minus(1, 7) != 10
    checks += 5

    # Cross-check Track 38 runaway witness seed 65 under T_2^-
    x = 65
    for _ in range(60):
        x = tr_minus(2, x)
    assert x > 65, "Expected runaway growth for seed 65 under T_2^-"
    checks += 1

    print(
        f"SURVIVED: all 6 theorems verified with 0 counterexamples on n < {N_MAX}, "
        f"r <= {R_MAX} ({checks} assertion groups)."
    )


if __name__ == "__main__":
    main()
