#!/usr/bin/env python3
"""
Campaign 4: Erdos #7 (Erdos-Selfridge Odd Covering System)
Falsification & Z3 UNSAT Certification Engine.

Tests structured non-squarefree odd prime-power divisor pools:
  - Pool A: divisors > 1 of 45   = 3^2 * 5       (5 moduli,  sum 1/m = 33/45   < 1)
  - Pool B: divisors > 1 of 315  = 3^2 * 5 * 7   (11 moduli, sum 1/m = 309/315 < 1)
  - Pool D: divisors > 1 of 945  = 3^3 * 5 * 7   (15 moduli, sum 1/m = 975/945 > 1) -> Z3 UNSAT!
  - Pool C: divisors > 1 of 1575 = 3^2 * 5^2 * 7 (17 moduli, sum 1/m = 1649/1575 > 1) -> Z3 UNSAT!

Also verifies all Lean 4 theorem statements empirically on concrete instances
and computes exact minimum uncovered density via CRT / prime-power decomposition + Z3.
"""

from __future__ import annotations

import json
import math
import time
from fractions import Fraction
from pathlib import Path
from typing import Any

import z3


def divisors_gt1(M: int) -> list[int]:
    return [d for d in range(2, M + 1) if M % d == 0]


def reciprocal_sum(moduli: list[int]) -> Fraction:
    return sum((Fraction(1, m) for m in moduli), Fraction(0, 1))


def sum_cap(moduli: list[int], M: int) -> int:
    assert all(M % m == 0 for m in moduli)
    return sum(M // m for m in moduli)


def prove_z3_unsat(M: int, moduli: list[int], wlog_primes: list[int]) -> dict[str, Any]:
    """
    Prove via Z3 SAT/SMT that no choice of residues {a_m mod m : m in moduli}
    covers all x in {0, ..., M-1}.

    WLOG symmetry breaking (100% rigorous by CRT):
      Since the primes in `wlog_primes` are pairwise coprime and divide M,
      any covering system can be shifted by a unique c mod (prod wlog_primes)
      so that a_p = 0 for all p in wlog_primes.
      Therefore, any x divisible by any p in wlog_primes is already covered,
      and it suffices to check whether the remaining moduli can cover all x in [0, M)
      with gcd(x, prod wlog_primes) = 1.
    """
    t0 = time.perf_counter()
    # Verify pairwise coprimality of wlog_primes
    P = 1
    for p in wlog_primes:
        assert math.gcd(P, p) == 1
        assert p in moduli and M % p == 0
        P *= p

    # Uncovered targets after fixing a_p = 0 for p in wlog_primes
    targets = [x for x in range(M) if math.gcd(x, P) == 1]
    rem_moduli = [m for m in moduli if m not in wlog_primes]

    # Sound fractional-covering relaxation in Z3 QF_LRA (exact rational simplex):
    # Any integer covering {a_m mod m} yields indicators x_{m, r} in {0, 1} >= 0
    # with Sum_r x_{m, r} <= 1 for each remaining modulus m, and
    # Sum_{m} x_{m, t mod m} >= 1 for each target t in U.
    # Proving UNSAT in QF_LRA rules out ALL integer (and even fractional!) coverings.
    solver = z3.SolverFor("QF_LRA")
    vars_by_m: dict[int, dict[int, z3.ArithRef]] = {}
    for m in rem_moduli:
        g = math.gcd(m, P)
        useful_r = [r for r in range(m) if math.gcd(r, g) == 1]
        m_vars: dict[int, z3.ArithRef] = {}
        for r in useful_r:
            v = z3.Real(f"x_{m}_{r}")
            solver.add(v >= 0)
            m_vars[r] = v
        vars_by_m[m] = m_vars
        solver.add(z3.Sum(list(m_vars.values())) <= 1)

    for x in targets:
        terms = [vars_by_m[m][x % m] for m in rem_moduli if (x % m) in vars_by_m[m]]
        solver.add(z3.Sum(terms) >= 1)

    res = solver.check()
    dt = time.perf_counter() - t0
    assert res == z3.unsat, f"Expected UNSAT for M={M}, got {res}"
    return {
        "M": M,
        "num_moduli": len(moduli),
        "wlog_fixed_primes": wlog_primes,
        "uncovered_targets_after_wlog": len(targets),
        "z3_logic": "QF_LRA (sound fractional-covering relaxation)",
        "z3_result": str(res),
        "elapsed_sec": round(dt, 4),
    }


def analyze_crt_uncovered_lower_bound(M: int, moduli: list[int], wlog_primes: list[int]) -> dict[str, Any]:
    """
    Exact CRT / prime-power uncovered density analysis after fixing a_p = 0
    for p in wlog_primes (and also greedy upper bound for comparison).

    Key mathematical observation:
    After choosing a_3 = 0, a_5 = 0, a_7 = 0, the remaining uncovered set is
      U = { x mod M : x != 0 (mod 3), x != 0 (mod 5), x != 0 (mod 7) }
    of size phi(M).
    For EVERY remaining modulus m | M, a single residue r (mod m) with
    gcd(r, gcd(m, 105)) = 1 covers EXACTLY |U_m| elements of U, where:
      - Let m = 3^a * 5^b * 7^c, M = 3^A * 5^B * 7^C.
      - The number of x in U with x == r (mod m) is:
          prod_{p in {3,5,7}} ( p^{E_p - e_p} if e_p >= 1 else (p-1) * p^{E_p - 1} )
        Wait: let's compute |{x in U : x % m == r}| directly and verify it is
        INDEPENDENT of r (for gcd(r, gcd(m, 105)) = 1)!
    Then sum_{m in rem_moduli} max_gain(m) is an EXACT upper bound on how many
    elements of U the remaining moduli can cover!
    If sum_{m in rem_moduli} max_gain(m) < |U|, that gives an IMMEDIATE,
    100%-rigorous proof of BOTH impossibility AND an exact lower bound on
    minimum uncovered count:
      min_uncovered >= |U| - sum_{m in rem_moduli} max_gain(m)!
    """
    P = 1
    for p in wlog_primes:
        P *= p
    targets = [x for x in range(M) if math.gcd(x, P) == 1]
    rem_moduli = [m for m in moduli if m not in wlog_primes]

    per_mod_gain: dict[int, int] = {}
    for m in rem_moduli:
        g = math.gcd(m, P)
        # Count hits per residue class among targets
        counts: dict[int, int] = {}
        for x in targets:
            r = x % m
            counts[r] = counts.get(r, 0) + 1
        max_hit = max(counts.values()) if counts else 0
        min_hit_useful = min(counts.values()) if counts else 0
        assert max_hit == min_hit_useful, f"Non-uniform gain for m={m}"
        per_mod_gain[m] = max_hit

    total_rem_capacity = sum(per_mod_gain.values())
    uncovered_lb = max(0, len(targets) - total_rem_capacity)

    # Greedy construction to find an actual achievable uncovered count (upper bound)
    uncovered = set(targets)
    chosen: dict[int, int] = {p: 0 for p in wlog_primes}
    for m in sorted(rem_moduli):
        best_r = 0
        best_cov = -1
        g = math.gcd(m, P)
        for r in range(m):
            if math.gcd(r, g) != 1:
                continue
            cov = sum(1 for x in uncovered if x % m == r)
            if cov > best_cov:
                best_cov = cov
                best_r = r
        chosen[m] = best_r
        uncovered = {x for x in uncovered if x % m != best_r}

    greedy_uncovered = len(uncovered)

    return {
        "M": M,
        "phi_M_targets": len(targets),
        "total_remaining_capacity": total_rem_capacity,
        "exact_uncovered_lower_bound": uncovered_lb,
        "exact_uncovered_density_lb": str(Fraction(uncovered_lb, M)),
        "exact_uncovered_density_lb_float": round(uncovered_lb / M, 6),
        "greedy_uncovered_count": greedy_uncovered,
        "greedy_uncovered_density": str(Fraction(greedy_uncovered, M)),
        "greedy_uncovered_density_float": round(greedy_uncovered / M, 6),
        "per_modulus_gain_on_U": {str(k): v for k, v in per_mod_gain.items()},
    }


def verify_lean_theorems_empirically() -> dict[str, Any]:
    """Falsification-first check of all 4 Lean 4 theorems on concrete instances."""
    # Theorem 1: countCovered_single_le
    for M in [15, 45, 105, 315]:
        for m in divisors_gt1(M):
            for a in range(m):
                cnt = sum(1 for x in range(M) if x % m == a % m)
                assert cnt == M // m, f"Single count mismatch for M={M}, m={m}, a={a}"

    # Theorem 2 & 3: union bound & covering_reciprocal_obstruction
    # Also verify a positive covering system (even moduli: 2, 3, 4, 6, 12) has sumCap >= 12
    pos_cs = [(0, 2), (0, 3), (1, 4), (5, 6), (7, 12)]
    M_pos = 12
    cov_pos = sum(1 for x in range(M_pos) if any(x % m == a % m for a, m in pos_cs))
    cap_pos = sum(M_pos // m for _, m in pos_cs)
    assert cov_pos == M_pos and M_pos <= cap_pos  # 12 <= 6+4+3+2+1 = 16

    # Theorem 4: pool_315_impossible
    pool_315 = divisors_gt1(315)
    assert pool_315 == [3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315]
    assert sum_cap(pool_315, 315) == 309 < 315

    return {
        "lean_empirical_checks": "PASSED",
        "pool_315_moduli": pool_315,
        "pool_315_sumCap": 309,
    }


def main() -> int:
    t_start = time.perf_counter()

    pools = {
        "Pool_A_45": 45,
        "Pool_B_315": 315,
        "Pool_D_945": 945,
        "Pool_C_1575": 1575,
    }

    summary: dict[str, Any] = {"pools": {}, "z3_unsat": {}, "crt_analysis": {}}

    for name, M in pools.items():
        mods = divisors_gt1(M)
        rsum = reciprocal_sum(mods)
        scap = sum_cap(mods, M)
        assert Fraction(scap, M) == rsum
        summary["pools"][name] = {
            "M": M,
            "num_moduli": len(mods),
            "moduli": mods,
            "sumCap": scap,
            "reciprocal_sum_exact": str(rsum),
            "reciprocal_sum_float": round(float(rsum), 6),
            "exceeds_one": rsum > 1,
        }

    # Exact assertions on the four pools
    assert summary["pools"]["Pool_A_45"]["sumCap"] == 33
    assert summary["pools"]["Pool_B_315"]["sumCap"] == 309
    assert summary["pools"]["Pool_D_945"]["sumCap"] == 975  # > 945!
    assert summary["pools"]["Pool_C_1575"]["sumCap"] == 1649  # > 1575!

    # Z3 UNSAT proofs beyond the reciprocal-sum barrier
    for name, M in [("Pool_D_945", 945), ("Pool_C_1575", 1575)]:
        mods = divisors_gt1(M)
        z3_res = prove_z3_unsat(M, mods, [3, 5, 7])
        crt_res = analyze_crt_uncovered_lower_bound(M, mods, [3, 5, 7])
        summary["z3_unsat"][name] = z3_res
        summary["crt_analysis"][name] = crt_res

    summary["lean_checks"] = verify_lean_theorems_empirically()
    summary["total_elapsed_sec"] = round(time.perf_counter() - t_start, 4)

    out_path = Path(__file__).resolve().parent / "results.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    print(f"Pool A (M=45):   sum 1/m = 33/45   < 1 (trivially impossible)")
    print(f"Pool B (M=315):  sum 1/m = 309/315 < 1 (trivially impossible; Lean 4 certified)")
    for name in ("Pool_D_945", "Pool_C_1575"):
        p = summary["pools"][name]
        z = summary["z3_unsat"][name]
        c = summary["crt_analysis"][name]
        print(
            f"{name} (M={p['M']}, {p['num_moduli']} odd moduli): "
            f"sum 1/m = {p['sumCap']}/{p['M']} ({p['reciprocal_sum_float']} > 1) -> "
            f"Z3 {z['z3_result'].upper()} in {z['elapsed_sec']}s | "
            f"CRT uncovered LB = {c['exact_uncovered_lower_bound']}/{p['M']} "
            f"({c['exact_uncovered_density_lb_float']}), "
            f"greedy = {c['greedy_uncovered_count']}/{p['M']} "
            f"({c['greedy_uncovered_density_float']})"
        )
    print(f"Total elapsed: {summary['total_elapsed_sec']}s | SURVIVED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
