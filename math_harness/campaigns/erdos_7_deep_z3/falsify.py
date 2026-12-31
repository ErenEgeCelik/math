#!/usr/bin/env python3
"""
Campaign 10: Erdos #7 (Erdos-Selfridge Odd Covering System)
Deep Z3 UNSAT & Exact CRT Coprime-Counting Obstruction Engine.

Pushes beyond the reciprocal-sum barrier (sum 1/m > 1) on non-squarefree odd pools:
  - Pool D (M = 945   = 3^3 * 5 * 7,      15 odd moduli, sum 1/m = 1.031746 > 1)
  - Pool C (M = 1575  = 3^2 * 5^2 * 7,    17 odd moduli, sum 1/m = 1.046984 > 1)
  - Pool E (M = 4725  = 3^3 * 5^2 * 7,    23 odd moduli, sum 1/m = 1.099471 > 1) -> CRT + Z3 UNSAT!
  - Pool F (M = 3465  = 3^2 * 5 * 7 * 11, 23 odd moduli, sum 1/m = 1.161039 > 1) -> CRT + Z3 UNSAT!
  - Pool G (M = 17325 = 3^2 * 5^2 * 7*11, 35 odd moduli, sum 1/m = 1.233074 > 1) -> Exact CRT Obstruction!

Key Exact CRT Coprime-Counting Theorem (formalized in Core Lean 4.37.1, `namespace Erdos7CRT`):
  After WLOG shifting so prime moduli p_1, ..., p_r | M cover 0 (mod p_i), the uncovered
  elements of [0, M) are exactly the phi(M) integers coprime to M.
  Every composite divisor m | M with residue a hits:
    - 0 coprime elements if gcd(a, m) > 1,
    - EXACTLY phi(M) / phi(m) = (M / (m * d)) * phi(d) coprime elements if gcd(a, m) = 1,
      where d = prod_{p | M, p nmid m} p.
  Hence if sum_{composite m | M} phi(M) / phi(m) < phi(M), NO covering system exists,
  and at least phi(M) - sum_{composite m | M} phi(M) / phi(m) residues mod M remain uncovered!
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


def prime_factors(n: int) -> list[int]:
    ps: list[int] = []
    d = 2
    t = n
    while d * d <= t:
        if t % d == 0:
            ps.append(d)
            while t % d == 0:
                t //= d
        d += 1
    if t > 1:
        ps.append(t)
    return ps


def euler_phi(n: int) -> int:
    res = n
    for p in prime_factors(n):
        res -= res // p
    return res


def reciprocal_sum(moduli: list[int]) -> Fraction:
    return sum((Fraction(1, m) for m in moduli), Fraction(0, 1))


def sum_cap(moduli: list[int], M: int) -> int:
    assert all(M % m == 0 for m in moduli)
    return sum(M // m for m in moduli)


def prove_z3_unsat(M: int, moduli: list[int], wlog_primes: list[int]) -> dict[str, Any]:
    """
    Certify via Z3 QF_LRA (sound fractional-covering relaxation) that no choice of
    residues {a_m mod m : m in moduli} covers all x in [0, M).
    """
    t0 = time.perf_counter()
    P = 1
    for p in wlog_primes:
        assert math.gcd(P, p) == 1
        assert p in moduli and M % p == 0
        P *= p

    targets = [x for x in range(M) if math.gcd(x, P) == 1]
    rem_moduli = [m for m in moduli if m not in wlog_primes]

    solver = z3.SolverFor("QF_LRA")
    vars_by_m: dict[int, dict[int, z3.ArithRef]] = {}
    for m in rem_moduli:
        g = math.gcd(m, P)
        m_vars: dict[int, z3.ArithRef] = {}
        for r in range(m):
            if math.gcd(r, g) == 1:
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


def analyze_crt_coprime_obstruction(
    M: int, moduli: list[int], wlog_primes: list[int], run_greedy: bool = True
) -> dict[str, Any]:
    """
    Exact CRT coprime-counting lower bound after fixing a_p = 0 for all p | M.
    Verifies both direct enumeration on U = {x in [0, M) : gcd(x, M) = 1} AND
    the exact algebraic identity:
      coprime_cap(M, m) = phi(M) // phi(m) = (M // (m * d)) * phi(d),
      where d = prod_{p | M, p nmid m} p.
    """
    t0 = time.perf_counter()
    P = 1
    for p in wlog_primes:
        P *= p
    assert sorted(wlog_primes) == prime_factors(M)

    targets = [x for x in range(M) if math.gcd(x, P) == 1]
    phi_M = euler_phi(M)
    assert len(targets) == phi_M

    rem_moduli = [m for m in moduli if m not in wlog_primes]
    per_mod_gain: dict[int, int] = {}

    for m in rem_moduli:
        # Exact algebraic formula
        phi_m = euler_phi(m)
        assert phi_M % phi_m == 0
        alg_cap = phi_M // phi_m

        # Complementary squarefree product d = prod_{p | M, p nmid m} p
        d = 1
        for p in wlog_primes:
            if m % p != 0:
                d *= p
        assert M % (m * d) == 0
        assert math.gcd(m, d) == 1
        d_cap = (M // (m * d)) * euler_phi(d)
        assert alg_cap == d_cap, f"Formula mismatch for M={M}, m={m}: {alg_cap} != {d_cap}"

        # Direct enumeration check on all coprime targets
        counts: dict[int, int] = {}
        for x in targets:
            r = x % m
            counts[r] = counts.get(r, 0) + 1
        assert len(counts) == phi_m
        assert all(c == alg_cap for c in counts.values())
        per_mod_gain[m] = alg_cap

    total_rem_capacity = sum(per_mod_gain.values())
    uncovered_lb = max(0, phi_M - total_rem_capacity)
    assert total_rem_capacity < phi_M, f"Expected strict CRT obstruction for M={M}"

    out: dict[str, Any] = {
        "M": M,
        "wlog_primes": wlog_primes,
        "phi_M_targets": phi_M,
        "total_remaining_capacity": total_rem_capacity,
        "coprime_capacity_ratio_exact": str(Fraction(total_rem_capacity, phi_M)),
        "coprime_capacity_ratio_float": round(total_rem_capacity / phi_M, 6),
        "exact_uncovered_lower_bound": uncovered_lb,
        "exact_uncovered_density_lb": str(Fraction(uncovered_lb, M)),
        "exact_uncovered_density_lb_float": round(uncovered_lb / M, 6),
        "per_modulus_gain_on_U": {str(k): v for k, v in per_mod_gain.items()},
    }

    if run_greedy:
        uncovered = set(targets)
        for m in sorted(rem_moduli):
            best_r = 0
            best_cov = -1
            g = math.gcd(m, P)
            # Group uncovered elements by x % m in O(|uncovered|)
            bucket: dict[int, int] = {}
            for x in uncovered:
                r = x % m
                bucket[r] = bucket.get(r, 0) + 1
            for r, cov in bucket.items():
                if math.gcd(r, g) == 1 and cov > best_cov:
                    best_cov = cov
                    best_r = r
            if best_cov > 0:
                uncovered = {x for x in uncovered if x % m != best_r}
        greedy_uncovered = len(uncovered)
        assert greedy_uncovered >= uncovered_lb
        out["greedy_uncovered_count"] = greedy_uncovered
        out["greedy_uncovered_density"] = str(Fraction(greedy_uncovered, M))
        out["greedy_uncovered_density_float"] = round(greedy_uncovered / M, 6)

    out["elapsed_sec"] = round(time.perf_counter() - t0, 4)
    return out


def verify_lean_theorems_empirically() -> dict[str, Any]:
    """Falsification-first check of all Lean 4 (`Erdos7CRT`) theorems on concrete instances."""
    # 1. Single-congruence coprime bound on M=945 and M=1575 for every divisor m and residue a
    for M, primes in [(945, [3, 5, 7]), (1575, [3, 5, 7])]:
        phi_M = euler_phi(M)
        comp_mods = [m for m in divisors_gt1(M) if m not in primes]
        for m in comp_mods:
            cap = phi_M // euler_phi(m)
            # Check a sample including coprime and non-coprime residues
            for a in range(min(m, 30)):
                hits_cnt = sum(1 for x in range(M) if math.gcd(x, M) == 1 and x % m == a % m)
                if math.gcd(a, m) == 1:
                    assert hits_cnt == cap
                else:
                    assert hits_cnt == 0

    # 2. Exact sums for pool_945_coprime_impossible and pool_1575_coprime_impossible
    comp_945 = [m for m in divisors_gt1(945) if m not in (3, 5, 7)]
    cap_945 = sum(euler_phi(945) // euler_phi(m) for m in comp_945)
    assert euler_phi(945) == 432 and cap_945 == 257 and cap_945 < 432

    comp_1575 = [m for m in divisors_gt1(1575) if m not in (3, 5, 7)]
    cap_1575 = sum(euler_phi(1575) // euler_phi(m) for m in comp_1575)
    assert euler_phi(1575) == 720 and cap_1575 == 440 and cap_1575 < 720

    # 3. Positive sanity check: valid even covering system (mod 12) has coprime capacity >= phi(12)
    # Prime moduli (0, 2), (0, 3) leave U = {1, 5, 7, 11} (phi(12) = 4).
    # Composite moduli (1, 4), (5, 6), (7, 12) have capacities 4/2 + 4/2 + 4/4 = 5 >= 4.
    pos_comp = [(1, 4), (5, 6), (7, 12)]
    M_pos = 12
    U_pos = [x for x in range(M_pos) if math.gcd(x, M_pos) == 1]
    assert all(any(x % m == a % m for a, m in pos_comp) for x in U_pos)
    pos_cap = sum(euler_phi(M_pos) // euler_phi(m) for _, m in pos_comp)
    assert len(U_pos) == 4 and pos_cap == 5 and len(U_pos) <= pos_cap

    return {
        "lean_empirical_checks": "PASSED",
        "pool_945_phi": 432,
        "pool_945_sumCoprimeCap": 257,
        "pool_1575_phi": 720,
        "pool_1575_sumCoprimeCap": 440,
    }


def main() -> int:
    t_start = time.perf_counter()

    pool_specs = [
        ("Pool_D_945", 945, [3, 5, 7], False),
        ("Pool_C_1575", 1575, [3, 5, 7], False),
        ("Pool_E_4725", 4725, [3, 5, 7], True),
        ("Pool_F_3465", 3465, [3, 5, 7, 11], True),
        ("Pool_G_17325", 17325, [3, 5, 7, 11], False),
    ]

    summary: dict[str, Any] = {"pools": {}, "z3_unsat": {}, "crt_analysis": {}}

    for name, M, wlog_primes, do_z3 in pool_specs:
        mods = divisors_gt1(M)
        rsum = reciprocal_sum(mods)
        scap = sum_cap(mods, M)
        assert Fraction(scap, M) == rsum
        assert rsum > 1, f"Expected sum 1/m > 1 for {name}"
        summary["pools"][name] = {
            "M": M,
            "num_moduli": len(mods),
            "wlog_primes": wlog_primes,
            "sumCap": scap,
            "reciprocal_sum_exact": str(rsum),
            "reciprocal_sum_float": round(float(rsum), 6),
            "exceeds_one": True,
        }
        crt_res = analyze_crt_coprime_obstruction(M, mods, wlog_primes, run_greedy=True)
        summary["crt_analysis"][name] = crt_res
        if do_z3:
            z3_res = prove_z3_unsat(M, mods, wlog_primes)
            summary["z3_unsat"][name] = z3_res

    # Exact regression assertions on all five pools
    assert summary["crt_analysis"]["Pool_D_945"]["phi_M_targets"] == 432
    assert summary["crt_analysis"]["Pool_D_945"]["total_remaining_capacity"] == 257
    assert summary["crt_analysis"]["Pool_D_945"]["exact_uncovered_lower_bound"] == 175

    assert summary["crt_analysis"]["Pool_C_1575"]["phi_M_targets"] == 720
    assert summary["crt_analysis"]["Pool_C_1575"]["total_remaining_capacity"] == 440
    assert summary["crt_analysis"]["Pool_C_1575"]["exact_uncovered_lower_bound"] == 280

    assert summary["crt_analysis"]["Pool_E_4725"]["phi_M_targets"] == 2160
    assert summary["crt_analysis"]["Pool_E_4725"]["total_remaining_capacity"] == 1502
    assert summary["crt_analysis"]["Pool_E_4725"]["exact_uncovered_lower_bound"] == 658
    assert summary["z3_unsat"]["Pool_E_4725"]["z3_result"] == "unsat"

    assert summary["crt_analysis"]["Pool_F_3465"]["phi_M_targets"] == 1440
    assert summary["crt_analysis"]["Pool_F_3465"]["total_remaining_capacity"] == 946
    assert summary["crt_analysis"]["Pool_F_3465"]["exact_uncovered_lower_bound"] == 494
    assert summary["z3_unsat"]["Pool_F_3465"]["z3_result"] == "unsat"

    assert summary["crt_analysis"]["Pool_G_17325"]["phi_M_targets"] == 7200
    assert summary["crt_analysis"]["Pool_G_17325"]["total_remaining_capacity"] == 5500
    assert summary["crt_analysis"]["Pool_G_17325"]["exact_uncovered_lower_bound"] == 1700

    summary["lean_checks"] = verify_lean_theorems_empirically()
    summary["total_elapsed_sec"] = round(time.perf_counter() - t_start, 4)

    out_path = Path(__file__).resolve().parent / "results.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    for name, M, _, do_z3 in pool_specs:
        p = summary["pools"][name]
        c = summary["crt_analysis"][name]
        z_str = ""
        if do_z3:
            z = summary["z3_unsat"][name]
            z_str = f" | Z3 {z['z3_result'].upper()} ({z['elapsed_sec']}s)"
        print(
            f"{name:12s} (M={M:5d}, {p['num_moduli']:2d} odd moduli): "
            f"sum 1/m = {p['reciprocal_sum_float']:.6f} > 1 | "
            f"CRT cap = {c['total_remaining_capacity']}/{c['phi_M_targets']} "
            f"(LB = {c['exact_uncovered_lower_bound']}/{M} = {c['exact_uncovered_density_lb_float']:.6f}, "
            f"greedy = {c['greedy_uncovered_count']}/{M}){z_str}"
        )
    print(f"Total elapsed: {summary['total_elapsed_sec']}s | SURVIVED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
