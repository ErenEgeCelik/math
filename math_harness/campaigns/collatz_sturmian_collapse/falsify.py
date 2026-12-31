#!/usr/bin/env python3
"""
Falsifier-First exact-integer verification for Campaign 7 (`collatz_sturmian_collapse`).

Verifies all 5 target theorems in `CollatzSturmian`:
  1. wordD_concat
  2. crossDet_base
  3. crossDet_step_left
  4. crossDet_step_right
  5. collapse_1swap

Checks:
  - Exhaustive sweep over L1, O1, L2, O2 in [0, 8] (6,561 tuples) with boundary
    and large random signed integers B1, B2, delta.
  - Full Stern-Brocot Christoffel/Sturmian word tree up to depth 8 (511 nodes),
    confirming exact agreement between direct binary-word evaluation and
    concatenation laws, S-unit determinant invariant (2^a * 3^b), and 1-swap
    collapsing identity (including both 3n+1 (D > 0) and 3n-1 (D < 0) regimes).
"""

from __future__ import annotations

import random


def wordD(L: int, O: int) -> int:
    return (2 ** L) - (3 ** O)


def concatL(L1: int, L2: int) -> int:
    return L1 + L2


def concatO(O1: int, O2: int) -> int:
    return O1 + O2


def concatB(L1: int, O2: int, B1: int, B2: int) -> int:
    return (3 ** O2) * B1 + (2 ** L1) * B2


def crossDet(L1: int, O1: int, L2: int, O2: int, B1: int, B2: int) -> int:
    return wordD(L1, O1) * B2 - wordD(L2, O2) * B1


def eval_word(w: str) -> tuple[int, int, int]:
    """Direct evaluation of (L, O, B) for a binary parity word w over {'0', '1'}."""
    L = 0
    O = 0
    B = 0
    for ch in w:
        if ch == "0":
            L += 1
        elif ch == "1":
            B = 3 * B + (2 ** L)
            L += 1
            O += 1
        else:
            raise ValueError(f"Invalid symbol: {ch}")
    return L, O, B


def check_all_5(L1: int, O1: int, L2: int, O2: int, B1: int, B2: int, delta: int) -> None:
    # 1. wordD_concat
    lhs1 = wordD(L1 + L2, O1 + O2)
    rhs1 = (3 ** O2) * wordD(L1, O1) + (2 ** L1) * wordD(L2, O2)
    assert lhs1 == rhs1, f"wordD_concat failed: {(L1, O1, L2, O2)}"

    # 3. crossDet_step_left
    cb = concatB(L1, O2, B1, B2)
    lhs3 = crossDet(L1, O1, L1 + L2, O1 + O2, B1, cb)
    rhs3 = (2 ** L1) * crossDet(L1, O1, L2, O2, B1, B2)
    assert lhs3 == rhs3, f"crossDet_step_left failed: {(L1, O1, L2, O2, B1, B2)}"

    # 4. crossDet_step_right
    lhs4 = crossDet(L1 + L2, O1 + O2, L2, O2, cb, B2)
    rhs4 = (3 ** O2) * crossDet(L1, O1, L2, O2, B1, B2)
    assert lhs4 == rhs4, f"crossDet_step_right failed: {(L1, O1, L2, O2, B1, B2)}"

    # 5. collapse_1swap
    lhs5 = wordD(L1, O1) * (cb + delta)
    rhs5 = (
        wordD(L1 + L2, O1 + O2) * B1
        + (2 ** L1) * crossDet(L1, O1, L2, O2, B1, B2)
        + wordD(L1, O1) * delta
    )
    assert lhs5 == rhs5, f"collapse_1swap failed: {(L1, O1, L2, O2, B1, B2, delta)}"


def main() -> None:
    # Theorem 2: crossDet_base
    assert crossDet(1, 0, 1, 1, 0, 1) == 1, "crossDet_base failed"

    # Exhaustive sweep over L1, O1, L2, O2 in [0, 8]
    rng = random.Random(20261220)
    exhaustive_count = 0
    for L1 in range(9):
        for O1 in range(9):
            for L2 in range(9):
                for O2 in range(9):
                    B1 = rng.randint(-(10**25), 10**25)
                    B2 = rng.randint(-(10**25), 10**25)
                    delta = rng.randint(-(10**25), 10**25)
                    check_all_5(L1, O1, L2, O2, B1, B2, delta)
                    exhaustive_count += 1

    # Additional boundary tests (zero, +-1, large exponents)
    boundary_vals = [0, 1, -1, 2, -2, 3, -3, 10**30, -(10**30)]
    for _ in range(500):
        L1 = rng.randint(0, 60)
        O1 = rng.randint(0, 40)
        L2 = rng.randint(0, 60)
        O2 = rng.randint(0, 40)
        B1 = rng.choice(boundary_vals)
        B2 = rng.choice(boundary_vals)
        delta = rng.choice(boundary_vals)
        check_all_5(L1, O1, L2, O2, B1, B2, delta)

    # Stern-Brocot tree verification up to depth 8
    # Node: (u_word, v_word, pow2_exp, pow3_exp, depth)
    # Invariant: crossDet(u, v) == 2^pow2_exp * 3^pow3_exp
    stack = [("0", "1", 0, 0, 0)]
    sb_nodes = 0
    pos_D_seen = False
    neg_D_seen = False

    while stack:
        u, v, e2, e3, depth = stack.pop()
        sb_nodes += 1
        L1, O1, B1 = eval_word(u)
        L2, O2, B2 = eval_word(v)
        det = crossDet(L1, O1, L2, O2, B1, B2)
        assert det == (2 ** e2) * (3 ** e3), (
            f"Stern-Brocot S-unit invariant failed at ({u}, {v}): {det} != 2^{e2} * 3^{e3}"
        )

        uv = u + v
        Luv, Ouv, Buv = eval_word(uv)
        assert Luv == concatL(L1, L2)
        assert Ouv == concatO(O1, O2)
        assert Buv == concatB(L1, O2, B1, B2)

        Duv = wordD(Luv, Ouv)
        if Duv > 0:
            pos_D_seen = True
        elif Duv < 0:
            neg_D_seen = True

        # Check all 5 identities on this Stern-Brocot pair, including concrete 1-swap delta
        delta = rng.randint(-(10**15), 10**15)
        check_all_5(L1, O1, L2, O2, B1, B2, delta)

        # Concrete 1-swap check if uv has an adjacent "01" or "10"
        for idx in range(len(uv) - 1):
            if uv[idx] != uv[idx + 1]:
                swapped = uv[:idx] + uv[idx + 1] + uv[idx] + uv[idx + 2 :]
                _, _, Bswap = eval_word(swapped)
                check_all_5(L1, O1, L2, O2, B1, B2, Bswap - Buv)
                break

        if depth < 8:
            stack.append((u, uv, e2 + L1, e3, depth + 1))
            stack.append((uv, v, e2, e3 + O2, depth + 1))

    assert pos_D_seen and neg_D_seen, "Expected both D > 0 (3n+1) and D < 0 (3n-1) regimes"
    # Verify known concrete cycles: "10" (3n+1: n=1) and "110" (3n-1: n=-5)
    L10, O10, B10 = eval_word("10")
    assert B10 == 1 and wordD(L10, O10) == 1
    L110, O110, B110 = eval_word("110")
    assert B110 == 5 and wordD(L110, O110) == -1

    print(
        f"SURVIVED: exhaustive={exhaustive_count} tuples, "
        f"stern_brocot_nodes={sb_nodes} (depth<=8), "
        f"both 3n+1 (D>0) and 3n-1 (D<0) regimes verified."
    )


if __name__ == "__main__":
    main()
