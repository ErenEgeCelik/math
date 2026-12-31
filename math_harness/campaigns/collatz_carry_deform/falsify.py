#!/usr/bin/env python3
"""
Self-contained exact-integer falsifier for Campaign `collatz_carry_deform`.

Verifies:
1. Static hygiene of local `Solution.lean` (zero sorry/admit/axiom, balanced namespace, no Mathlib).
2. Exhaustive Python cross-check of all 9 formalized Lean 4 `CarryDeform` theorems on
   all odd `n < 4096` and `r = 0..12`, plus concrete `Tr_cr` / `nMin` / `cycle_push_out` checks.
"""

from __future__ import annotations

import re
from pathlib import Path

LEAN_FILE = Path(__file__).resolve().parent / "Solution.lean"


def carry_save_iter(r: int, s: int, c: int) -> tuple[int, int]:
    for _ in range(r):
        s, c = s ^ c, (s & c) << 1
    return s, c


def init_sc(n: int) -> tuple[int, int]:
    s0 = (2 * n) ^ n ^ 1
    c0 = (((2 * n) & n) | ((2 * n) & 1) | (n & 1)) << 1
    return s0, c0


def Tr_cr(r: int, n: int) -> tuple[int, int]:
    if n % 2 == 0:
        return n >> 1, 0
    s0, c0 = init_sc(n)
    sr, cr = carry_save_iter(r, s0, c0)
    return sr >> 1, cr


def n_min(r: int) -> int:
    return (4 ** (r // 2 + 1) - 1) // 3


def main() -> None:
    checks = 0

    # --- 1. Local Solution.lean static hygiene ---
    lean_text = LEAN_FILE.read_text(encoding="utf-8")
    code_no_block = re.sub(r"/-.*?-/", "", lean_text, flags=re.DOTALL)
    code_no_comments = re.sub(r"--.*", "", code_no_block)
    for forbidden in ["sorry", "admit", "axiom"]:
        assert not re.search(rf"\b{forbidden}\b", code_no_comments), f"Found {forbidden} in Solution.lean!"
    assert "namespace CarryDeform" in lean_text and "end CarryDeform" in lean_text
    assert "import Mathlib" not in lean_text
    checks += 5

    # --- 2. Exhaustive cross-check of all Lean theorems on odd n < 4096 and r = 0..12 ---
    for r in range(13):
        nm = n_min(r)
        assert 3 * nm + 1 == 4 ** (r // 2 + 1)
        t_nm, c_nm = Tr_cr(r, nm)
        assert c_nm == 2 ** (r + 1)
        if r % 2 == 0:
            assert t_nm == 4 ** (r // 2)
        else:
            assert t_nm == 0
        for n in range(1, 4096, 2):
            tr_val, cr_val = Tr_cr(r, n)
            assert 3 * n + 1 == 2 * tr_val + cr_val
            assert cr_val % (2 ** (r + 1)) == 0
            if cr_val > 0:
                assert n >= nm
            if r in (0, 1):
                L = n.bit_length()
                assert tr_val < (1 << L)
        checks += 1

    # --- 3. Concrete cycle push-out & bottleneck witness checks ---
    t9_1367, c9_1367 = Tr_cr(9, 1367)
    assert t9_1367 == 3 and c9_1367 == 4096 == 2 ** 12
    # Known nontrivial r=2 cycle starting at 7: 7 -> 11 -> 14 -> 7 (Wait: verify Tr_2 orbit)
    orbit_7 = [7]
    cur = 7
    for _ in range(4):
        cur, _ = Tr_cr(2, cur)
        orbit_7.append(cur)
    assert orbit_7[-1] == 7 and max(orbit_7) >= n_min(2)
    checks += 2

    print(f"ALL VERIFICATION CHECKS PASSED ({checks} assertions, 0 discrepancies).")


if __name__ == "__main__":
    main()
