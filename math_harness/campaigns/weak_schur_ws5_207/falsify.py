#!/usr/bin/env python3
"""
Exact zero-float falsifier and independent verifier for Campaign #39:
Weak Schur WS(5) >= 207 (`weak_schur_ws5_207`).

Checks:
  1. Exact extraction of tables and bitmasks from Challenge.lean & Solution.lean
     (plus cross-check against source witness files in tasks/v14_weak_schur_ws5/).
  2. Exhaustive enumeration of all 1 <= x < y, x + y <= N distinct triples:
       - WS(3) >= 23: 121 triples, 0 conflicts
       - WS(4) >= 66: 1,056 triples, 0 conflicts
       - WS(5) >= 207 basinA: 10,609 triples, 0 conflicts
       - WS(5) >= 207 basinB: 10,609 triples, 0 conflicts
  3. Exact bitmask soundness & negative-control mutations (verifying that any
     injected monochromatic triple x < y, x + y <= N is caught by both the
     exhaustive triple check and the bitmask check).
  4. Non-isomorphism between basinA and basinB:
       - Exact color-count multisets [23, 37, 42, 49, 56] vs [27, 41, 43, 46, 50]
       - Exhaustive check over all 5! = 120 color permutations
       - Direct witness x = 2, y = 6 ruling out any function sigma: Nat -> Nat
  5. Weak-vs-strong Schur distinction control (presence of monochromatic x + x = 2x).
"""

from __future__ import annotations

import itertools
import re
from pathlib import Path

CAMPAIGN_DIR = Path(__file__).resolve().parent
TASKS_DIR = CAMPAIGN_DIR.parents[2] / "tasks" / "v14_weak_schur_ws5"


def parse_lean_nat_list(src: str, name: str) -> list[int]:
    m = re.search(rf"\bdef\s+{re.escape(name)}\s*:\s*List\s+Nat\s*:=\s*\[([^\]]*)\]", src)
    assert m is not None, f"Could not find `def {name} : List Nat` in Lean source"
    return [int(tok.strip()) for tok in m.group(1).split(",") if tok.strip()]


def load_txt_witness(path: Path) -> list[int]:
    lines = [ln.strip() for ln in path.read_text(encoding="utf-8").splitlines() if ln.strip() and not ln.startswith("#")]
    return [int(tok) for ln in lines for tok in ln.split()]


def count_weak_schur_conflicts(cols: list[int], k: int) -> tuple[int, int]:
    n = len(cols)
    assert all(0 <= c < k for c in cols), f"Color out of range [0, {k})"
    triples = 0
    conflicts = 0
    for x in range(1, n // 2 + 1):
        cx = cols[x - 1]
        for y in range(x + 1, n - x + 1):
            triples += 1
            if cx == cols[y - 1] == cols[x + y - 1]:
                conflicts += 1
    expected_triples = (n // 2) * ((n - 1) // 2)
    assert triples == expected_triples, (triples, expected_triples)
    return triples, conflicts


def build_masks(cols: list[int], k: int) -> list[int]:
    masks = [0] * k
    for idx, c in enumerate(cols, start=1):
        masks[c] |= 1 << idx
    return masks


def bitmask_no_mono(masks: list[int], n: int) -> bool:
    half = n // 2
    for m in masks:
        for x in range(1, half + 1):
            if (m >> x) & 1:
                if ((m & (m >> x)) >> (x + 1)) != 0:
                    return False
    return True


def main() -> int:
    chal_src = (CAMPAIGN_DIR / "Challenge.lean").read_text(encoding="utf-8")
    sol_src = (CAMPAIGN_DIR / "Solution.lean").read_text(encoding="utf-8")

    # 1. Exact table extraction and Challenge/Solution agreement
    chal_basin_a = parse_lean_nat_list(chal_src, "basinATable")
    chal_basin_b = parse_lean_nat_list(chal_src, "basinBTable")
    sol_basin_a = parse_lean_nat_list(sol_src, "basinATable")
    sol_basin_b = parse_lean_nat_list(sol_src, "basinBTable")
    sol_ws3 = parse_lean_nat_list(sol_src, "ws3Table")
    sol_ws4 = parse_lean_nat_list(sol_src, "ws4Table")

    assert chal_basin_a == sol_basin_a, "basinATable mismatch between Challenge.lean and Solution.lean"
    assert chal_basin_b == sol_basin_b, "basinBTable mismatch between Challenge.lean and Solution.lean"

    # Cross-check against source witness files if present in repository
    witness_files = [
        ("ws3_23.txt", sol_ws3),
        ("ws4_66.txt", sol_ws4),
        ("best_ws5_207.txt", chal_basin_a),
        ("census_207_pin1_sb0.txt", chal_basin_b),
    ]
    for fname, tbl in witness_files:
        fpath = TASKS_DIR / fname
        if fpath.exists():
            assert load_txt_witness(fpath) == tbl, f"Table mismatch vs {fpath}"

    # 2. Exhaustive triple & bitmask checks for all four witnesses
    checks = [
        ("ws3_23", 3, 23, sol_ws3, "ws3Masks"),
        ("ws4_66", 4, 66, sol_ws4, "ws4Masks"),
        ("basinA_207", 5, 207, chal_basin_a, "basinAMasks"),
        ("basinB_207", 5, 207, chal_basin_b, "basinBMasks"),
    ]
    for label, k, n, tbl, mask_name in checks:
        assert len(tbl) == n, (label, len(tbl), n)
        triples, conflicts = count_weak_schur_conflicts(tbl, k)
        assert conflicts == 0, f"{label} has {conflicts} weak-Schur conflicts"
        expected_masks = build_masks(tbl, k)
        lean_masks = parse_lean_nat_list(sol_src, mask_name)
        assert lean_masks == expected_masks, f"{mask_name} mismatch in Solution.lean"
        assert bitmask_no_mono(lean_masks, n), f"bitmask check failed on {label}"
        print(f"OK {label}: k={k} N={n} triples={triples} conflicts=0 counts={[tbl.count(c) for c in range(k)]}")

    # 3. Negative-control mutations: injecting a monochromatic triple MUST fail both checkers
    for label, k, n, tbl, _ in checks:
        mutated = list(tbl)
        # Force (1, 2, 3) to share color 0
        mutated[0] = mutated[1] = mutated[2] = 0
        _, m_conflicts = count_weak_schur_conflicts(mutated, k)
        assert m_conflicts >= 1, f"Negative control failed for {label}"
        assert not bitmask_no_mono(build_masks(mutated, k), n), f"Bitmask negative control failed for {label}"
        # Also force a large boundary triple (1, N-1, N) to share color 0
        mutated2 = list(tbl)
        mutated2[0] = mutated2[n - 2] = mutated2[n - 1] = 0
        _, m2_conflicts = count_weak_schur_conflicts(mutated2, k)
        assert m2_conflicts >= 1, f"Boundary negative control failed for {label}"
        assert not bitmask_no_mono(build_masks(mutated2, k), n), f"Boundary bitmask negative control failed for {label}"

    # 4. Non-isomorphism between basinA and basinB
    counts_a = [chal_basin_a.count(c) for c in range(5)]
    counts_b = [chal_basin_b.count(c) for c in range(5)]
    assert counts_a == [49, 42, 56, 23, 37], counts_a
    assert counts_b == [43, 27, 41, 50, 46], counts_b
    assert sorted(counts_a) == [23, 37, 42, 49, 56]
    assert sorted(counts_b) == [27, 41, 43, 46, 50]
    assert counts_a[3] == 23 and all(cb != 23 for cb in counts_b)

    # Check all 5! = 120 color permutations fail
    for perm in itertools.permutations(range(5)):
        assert any(perm[chal_basin_a[i]] != chal_basin_b[i] for i in range(207))

    # Direct witness ruling out any function sigma: Nat -> Nat
    assert chal_basin_a[1] == chal_basin_a[5] == 1  # x = 2 and x = 6
    assert chal_basin_b[1] == 1 and chal_basin_b[5] == 2

    # 5. Weak vs strong Schur control: verify doubling pairs x + x = 2x exist in basinA & basinB
    doublings_a = [x for x in range(1, 207 // 2 + 1) if chal_basin_a[x - 1] == chal_basin_a[2 * x - 1]]
    doublings_b = [x for x in range(1, 207 // 2 + 1) if chal_basin_b[x - 1] == chal_basin_b[2 * x - 1]]
    assert len(doublings_a) > 0 and len(doublings_b) > 0
    print(f"OK non-isomorphism & controls: doublings(A)={len(doublings_a)}, doublings(B)={len(doublings_b)}")
    print("FALSIFY PASSED: all exact witnesses, bitmasks, non-isomorphism, and negative controls verified.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
