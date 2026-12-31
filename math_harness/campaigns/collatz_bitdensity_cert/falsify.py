#!/usr/bin/env python3
"""
Falsifier-first independent exact-integer audit for Campaign 8 (`collatz_bitdensity_cert`).

Verifies:
1. Exact integer Chernoff weight condition and `S_3` (`k = 3`, 16 states, 64 lifts)
   tilted Perron–Frobenius certificate embedded in `Solution.lean` over `p ∈ [0.35, 0.45]`.
2. Exact multi-step `iterSum` sub-multiplicativity and strict exponential decay for `L = 0..5`.
3. Non-triviality: constant potential `v ≡ 1` fails contraction on `[0.35, 0.45]`.
4. Optional cross-check against a Track 40 `k = 11` (`[0.108, 0.878]`) `results.json`
   when `TRACK40_RESULTS` is provided in the environment.
"""

from __future__ import annotations

import json
import os
import sys
from fractions import Fraction
from pathlib import Path

# Lean-embedded S_3 certificate constants
CERT_N = 16
CERT_D = 100
CERT_UA = 35
CERT_UB = 45
CERT_W0 = 855
CERT_W1 = 1097
CERT_WD = 1000
CERT_RNUM = 99790
CERT_RDEN = 100000
TAU_NUM = 63
TAU_DEN = 100

CERT_V = [
    1000, 1074, 1040, 1091,
    1017, 1073, 1067, 1098,
    1021, 1078, 1012, 1100,
    1039, 1039, 1051, 1109,
]

TRACK40_RESULTS_ENV = os.environ.get("TRACK40_RESULTS", "")


def step_state(gi: int, y: int) -> int:
    ev = y % 2
    cp = (y // 2 if ev == 0 else (3 * y + 1) // 2) % 8
    gp = gi if ev == 0 else 1 - gi
    return gp * 8 + cp


def collatz_e0(s: int, a: int) -> int:
    return (s % 8 + 8 * (a % 2)) % 2


def collatz_next0(s: int, a: int) -> int:
    return step_state(s // 8, s % 8 + 8 * (a % 2))


def collatz_e1(s: int, a: int) -> int:
    g1 = (1 if s // 8 == 0 else 3) + 8 * (a // 2)
    return (s % 8 + 8 * (a % 2) + g1) % 2


def collatz_next1(s: int, a: int) -> int:
    g1 = (1 if s // 8 == 0 else 3) + 8 * (a // 2)
    return step_state(s // 8, s % 8 + 8 * (a % 2) + g1)


def weight_of_bit(e: int) -> int:
    return CERT_W1 if e == 1 else CERT_W0


def collatz_action_step(u: int, a: int, v: list[int], s: int) -> int:
    w0 = (CERT_D - u) * weight_of_bit(collatz_e0(s, a))
    w1 = u * weight_of_bit(collatz_e1(s, a))
    return w0 * v[collatz_next0(s, a)] + w1 * v[collatz_next1(s, a)]


def collatz_max_step(u: int, v: list[int], s: int) -> int:
    return max(collatz_action_step(u, a, v, s) for a in range(4))


def verify_s3_certificate() -> None:
    assert len(CERT_V) == CERT_N
    assert all(val > 0 for val in CERT_V), "Potential vector must be strictly positive"
    assert CERT_W0 < CERT_WD < CERT_W1, "Chernoff weights must satisfy W_0 < W_D < W_1"
    assert (CERT_W1 ** TAU_NUM) * (CERT_W0 ** (TAU_DEN - TAU_NUM)) >= (CERT_WD ** TAU_DEN), (
        "Chernoff weight inequality W_1^63 * W_0^37 >= W_D^100 failed"
    )
    assert CERT_RNUM < CERT_RDEN == CERT_D * CERT_WD

    # Verify closure of S_3 transitions
    for s in range(CERT_N):
        for a in range(4):
            assert 0 <= collatz_next0(s, a) < CERT_N
            assert 0 <= collatz_next1(s, a) < CERT_N

    # Verify exact 1-step contraction for every integer u in [35, 45] and all 16 states x 4 actions
    worst_ratio = Fraction(0, 1)
    for u in range(CERT_UA, CERT_UB + 1):
        for s in range(CERT_N):
            val = collatz_max_step(u, CERT_V, s)
            rhs = CERT_RNUM * CERT_V[s]
            assert val <= rhs, f"Contraction failed at u={u}, s={s}: {val} > {rhs}"
            r = Fraction(val, CERT_RDEN * CERT_V[s])
            if r > worst_ratio:
                worst_ratio = r

    assert worst_ratio <= Fraction(CERT_RNUM, CERT_RDEN) < 1

    # Verify exact multi-step iterSum bound for L = 0..5 at u in {35, 40, 45}
    for u in (35, 40, 45):
        cur = list(CERT_V)
        for L in range(6):
            rnum_pow = CERT_RNUM ** L
            rden_pow = CERT_RDEN ** L
            for s in range(CERT_N):
                assert cur[s] <= rnum_pow * CERT_V[s], f"iterSum failed at u={u}, L={L}, s={s}"
                if L >= 1:
                    assert cur[s] < rden_pow * CERT_V[s], f"strict decay failed at u={u}, L={L}, s={s}"
            cur = [collatz_max_step(u, cur, s) for s in range(CERT_N)]

    # Non-triviality check: constant potential v == 1 must FAIL at u = 35
    v_const = [1] * CERT_N
    const_max = max(collatz_max_step(CERT_UA, v_const, s) for s in range(CERT_N))
    assert const_max > CERT_RDEN, f"Expected constant v=1 to fail at u=35, got {const_max}/{CERT_RDEN}"

    print(
        f"[OK] S_3 (k=3, 16 states, 64 lifts) certificate verified on [0.35, 0.45]: "
        f"worst_ratio={worst_ratio} <= {CERT_RNUM}/{CERT_RDEN} < 1 (const v=1 fails at {const_max}/{CERT_RDEN})"
    )


def verify_track40_k11() -> None:
    if not TRACK40_RESULTS_ENV:
        return
    track40_path = Path(TRACK40_RESULTS_ENV)
    assert track40_path.exists(), f"Missing Track 40 results file: {track40_path}"
    data = json.loads(track40_path.read_text(encoding="utf-8"))
    b1 = data["opportunity_b1"]
    band = b1["new_certified_band"]
    assert band == [0.108, 0.878], f"Unexpected Track 40 band: {band}"

    exts = b1["exact_int64_extensions"]
    assert len(exts) >= 2
    by_label = {entry["label"]: entry for entry in exts}
    for label, expected_u_a, expected_u_b in [
        ("left_k11", 108, 115),
        ("right_k11", 870, 878),
    ]:
        entry = by_label[label]
        assert entry["ok"] is True, f"{label} not ok"
        assert entry["k"] == 11
        assert entry["lifts_verified"] == 4194304
        assert entry["u_a"] == expected_u_a and entry["u_b"] == expected_u_b
        w0, w1, wd = int(entry["W_0"]), int(entry["W_1"]), int(entry["W_D"])
        rnum, rden = int(entry["R_num"]), int(entry["R_den"])
        assert w0 < wd < w1
        assert (w1 ** TAU_NUM) * (w0 ** (TAU_DEN - TAU_NUM)) >= (wd ** TAU_DEN), (
            f"{label}: Chernoff weight inequality failed"
        )
        assert rnum < rden, f"{label}: R_num={rnum} not < R_den={rden}"
        print(
            f"[OK] Track 40 {label} (k=11, 4,194,304 lifts, [{expected_u_a/1000:.3f}, {expected_u_b/1000:.3f}]): "
            f"R={rnum}/{rden} < 1, Chernoff weights valid"
        )


def main() -> int:
    verify_s3_certificate()
    verify_track40_k11()
    print("SURVIVED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
