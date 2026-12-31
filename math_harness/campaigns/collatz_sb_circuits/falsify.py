#!/usr/bin/env python3
"""Falsifier-first check for Lean campaign collatz_sb_circuits."""

import random


def word_info(w: list[bool]) -> tuple[int, int, int, int]:
    L = len(w)
    O = sum(1 for b in w if b)
    D = (1 << L) - (3 ** O)
    B = 0
    for b in reversed(w):
        pass
    # Match recursive definition:
    # [] => 0; false :: t => 2 * B(t); true :: t => 3^(O(t)) + 2 * B(t)
    B = 0
    ot = 0
    for b in reversed(w):
        if b:
            B = (3 ** ot) + 2 * B
            ot += 1
        else:
            B = 2 * B
    return L, O, D, B


def rot_n(r: int, w: list[bool]) -> list[bool]:
    if not w:
        return w
    k = r % len(w)
    return w[k:] + w[:k]


def main() -> None:
    rng = random.Random(20261221)
    pairs = []

    def gen(u: list[bool], v: list[bool], d: int) -> None:
        pairs.append((u, v))
        if d < 6 and len(u) + len(v) <= 18:
            gen(u, u + v, d + 1)
            gen(u + v, v, d + 1)

    gen([False], [True], 0)
    for u, v in pairs:
        Lu, Ou, Du, Bu = word_info(u)
        Lv, Ov, Dv, Bv = word_info(v)
        # Check sb_bounds and sb_det
        assert Lu >= 1 and Lv >= 1 and Ou <= Lu and Ov <= Lv
        assert Lu * Ov == Lv * Ou + 1
        assert Du != 0 and Dv != 0
        det = Du * Bv - Dv * Bu
        t = det
        assert t > 0
        while t % 2 == 0:
            t //= 2
        while t % 3 == 0:
            t //= 3
        assert t == 1
        # Check same-sign impossibility for m=1, m=2 and exp bounds for opposite-sign
        for a, b in [(1, 1), (1, 2), (2, 1), (rng.randint(1, 5), rng.randint(1, 5))]:
            w = u * a + v * b
            L, O, D, B = word_info(w)
            assert (D != 0)
            for r in range(L):
                _, _, Dr, Br = word_info(rot_n(r, w))
                assert Dr == D
                assert (Br % abs(D) == 0) == (B % abs(D) == 0)
            if B % abs(D) == 0:
                assert Du * Dv < 0
                assert (1 << O) * (D * D) < (1 << L) * (3 ** O)

        for a1, b1, a2, b2 in [(1, 1, 1, 1), (3, 4, 1, 3), (rng.randint(1, 3), rng.randint(1, 3), rng.randint(1, 3), rng.randint(1, 3))]:
            w = u * a1 + v * b1 + u * a2 + v * b2
            L, O, D, B = word_info(w)
            if B % abs(D) == 0:
                assert Du * Dv < 0
                M = max(1 << L, 3 ** O)
                assert (2048 ** O) * (abs(D) ** 12) < 4096 * (M ** 12) * (729 ** O)

    # Check concrete witnesses
    for w_str, exp_D, exp_B in [("01", 1, 2), ("011", -1, 10), ("00011110111", -139, 18904)]:
        w = [c == "1" for c in w_str]
        L, O, D, B = word_info(w)
        assert D == exp_D and B == exp_B and B % abs(D) == 0
    print(f"PASS: falsify.py verified {len(pairs)} SB pairs and all 3 concrete witnesses.")


if __name__ == "__main__":
    main()
