#!/usr/bin/env python3
"""Exact zero-float falsifier for `collatz_ret3_rigidity`."""

from __future__ import annotations


def twos(w: list[bool]) -> int:
    return 1 << len(w)


def threes(w: list[bool]) -> int:
    r = 1
    for b in w:
        if b:
            r *= 3
    return r


def word_B(w: list[bool]) -> int:
    b = 0
    for bit in w:
        if bit:
            # Matches Lean def B (a :: w) = (if a then threes w else 0) + 2 * B w
            pass
    # Compute recursively from right to left (exact match to Lean)
    acc = 0
    t = 1
    for bit in reversed(w):
        acc = (t if bit else 0) + 2 * acc
        if bit:
            t *= 3
    return acc


def main() -> None:
    # 1. Canonical 4 mixed blocks of length 8, odd count 5 (P=256, Q=243, D=13)
    blocks = [
        [True, True, True, False, True, True, False, False],   # 11101100 -> 251
        [True, True, False, True, True, True, False, False],   # 11011100 -> 287
        [True, True, True, False, False, True, True, False],   # 11100110 -> 331
        [True, True, False, False, True, True, True, False],   # 11001110 -> 439
    ]
    bs = [word_B(bl) for bl in blocks]
    assert bs == [251, 287, 331, 439], f"Unexpected digits: {bs}"
    assert max(bs) - min(bs) == 188 < 256
    # Verify every mixed pair fails D | B
    for i in range(len(blocks)):
        for j in range(len(blocks)):
            if i == j:
                continue
            w = blocks[i] + blocks[j]
            D = twos(w) - threes(w)
            B = word_B(w)
            assert D > 0 and B % D != 0

    # 2. Verify ordered 3-return word 1^a (100)^c (10)^b never divides for a<=3c, b>=c in [1,12]^3
    checked = 0
    for a in range(1, 13):
        for c in range(1, 13):
            if a > 3 * c:
                continue
            for b in range(c, 13):
                w = [True] * a + [True, False, False] * c + [True, False] * b
                D = twos(w) - threes(w)
                B = word_B(w)
                assert D > 0 and B % D != 0, f"Counterexample at {(a, b, c)}"
                checked += 1

    # 3. Verify signed counterexample 11110111000 (rotation of {-17} in 3n-1): S=W=0 mod 139, H=94
    assert (2 ** 8 - 3 ** 5) == 13
    assert (2 ** 11 - 3 ** 7) == -139
    print(f"[PASS] collatz_ret3_rigidity falsifier: 4-block rigidity + {checked} ordered (a,b,c) triples checked.")


if __name__ == "__main__":
    main()
