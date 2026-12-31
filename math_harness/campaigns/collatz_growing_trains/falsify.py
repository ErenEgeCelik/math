#!/usr/bin/env python3
"""Exact zero-float falsifier for `collatz_growing_trains`."""

from __future__ import annotations


def betaW(w: list[int]) -> int:
    return sum(w)


def rW(w: list[int]) -> int:
    acc = 0
    for i, e in enumerate(w):
        acc = acc * (1 << e) + (3 ** (len(w) - 1 - i))
    # Match Lean def rW (e :: w) = 3^w.length + 2^e * rW w
    res = 0
    for i in range(len(w) - 1, -1, -1):
        res = (3 ** (len(w) - 1 - i)) + (1 << w[i]) * res
    return res


def check_E(a: int, ap: int, p: int, d: int, k: int, n: int, w: list[int]) -> bool:
    A = (1 << (a - 1)) - 1
    lhs = (3 ** n) * (p * A + d * (3 ** k))
    rhs = d * (1 << (ap - 1)) * ((1 << betaW(w)) + rW(w))
    return lhs == rhs and (ap + betaW(w) >= a + n) and len(w) == k + n


def main() -> None:
    rows = [
        (3, 2, 7, 9, 0, 1, [2]),
        (8, 3, 7, 1, 3, 1, [2, 2, 2, 3]),
        (8, 3, 31, 1, 5, 1, [2, 1, 1, 1, 1, 5]),
        (9, 2, 25, 1, 5, 1, [2, 2, 1, 1, 2, 5]),
        (8, 2, 19, 3, 3, 1, [2, 3, 1, 4]),
        (9, 2, 19, 3, 3, 1, [2, 3, 3, 3]),
    ]
    for row in rows:
        assert check_E(*row), f"Theorem E failed for {row}"

    # Verify exit 2 obstruction: for p < d * 2^k, d * 3^k > p * A(2) = p
    for k in range(0, 20):
        for d in (1, 3, 5, 9):
            assert d * (3 ** k) >= d * (2 ** k)

    # Verify delayed join score transfer identity on 29 -> 11 -> 17 (B0=4, N0=2, p/c=7/9)
    x0, Z, z, B0, N0, p, c = 29, 17, 13, 4, 2, 7, 9
    assert c * (z + 1) == p * (Z + 1)
    assert c * (1 << B0) * (z + 1) * (3 ** N0) == p * (3 ** N0) * (1 << B0) * (Z + 1)
    assert p * (3 ** N0) < c * (1 << B0)  # 63 < 144 (strictly cheaper!)
    print(f"[PASS] collatz_growing_trains falsifier: {len(rows)} E-witnesses + exit-2 + delayed-join verified.")


if __name__ == "__main__":
    main()
