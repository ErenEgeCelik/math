#!/usr/bin/env python3
"""Track B — Counterexample-Driven `+1` vs `-1` Twin Anomaly Lab (pure stdlib, zero floats).

Compares genuine `3n+1` trajectories/shadows against `3n-1` cycles (`1, 5, 17`)
and multi-scale basin/carry statistics using exact integer / Fraction arithmetic.

Usage:
  python3 -B math_harness/track_b/anomaly_lab.py --self-test
  python3 -B math_harness/track_b/anomaly_lab.py --compare-twins [--N 5000] [--json]
  python3 -B math_harness/track_b/anomaly_lab.py --eval-feature cand.py [--json]
"""

from __future__ import annotations

import argparse
import importlib.util
import json
from fractions import Fraction
from pathlib import Path


def _syr_steps(start: int, sign: int, max_odd: int) -> dict[str, object]:
    """Trace `max_odd` Syracuse odd steps for `3x + sign` (sign in {+1, -1})."""
    x = start
    gaps: list[int] = []
    v3_vals: list[int] = []
    s3_vals: list[int] = []
    odd_seen: list[int] = [x]
    carry_runs = 0
    cur_run = 0
    max_run = 0
    for _ in range(max_odd):
        if x % 2 == 0:
            while x % 2 == 0:
                x //= 2
        num = 3 * x + sign
        assert num > 0
        g = 0
        while num % 2 == 0:
            num //= 2
            g += 1
        gaps.append(g)
        if g == 1:
            cur_run += 1
            if cur_run > max_run:
                max_run = cur_run
        else:
            if cur_run > 0:
                carry_runs += 1
            cur_run = 0
        # v_3(num + sign) and base-3 digit sum of num
        t = num + sign
        v3 = 0
        while t > 0 and t % 3 == 0:
            t //= 3
            v3 += 1
        v3_vals.append(v3)
        tmp, s3 = num, 0
        while tmp > 0:
            s3 += tmp % 3
            tmp //= 3
        s3_vals.append(s3)
        x = num
        odd_seen.append(x)
    # exact mean gap, lag-1 gap-1 persistence, mean s3 delta
    n = len(gaps)
    ones = sum(1 for g in gaps if g == 1)
    one_to_one = sum(1 for a, b in zip(gaps, gaps[1:]) if a == 1 and b == 1)
    persist = Fraction(one_to_one, ones) if ones else Fraction(0)
    s3_start = 0
    tmp = start
    while tmp > 0:
        s3_start += tmp % 3
        tmp //= 3
    return {
        "start": start,
        "sign": sign,
        "steps": n,
        "mean_gap": Fraction(sum(gaps), n),
        "frac_g1": Fraction(ones, n),
        "g1_persist": persist,
        "max_g1_run": max_run,
        "v3_plus_sign_mean": Fraction(sum(v3_vals), n),
        "s3_delta_per_step": Fraction(s3_vals[-1] - s3_start, n),
        "end": x,
        "min_odd": min(odd_seen),
        "max_odd": max(odd_seen),
    }


def _fmt_frac(f: Fraction, digits: int = 4) -> str:
    """Format exact Fraction as fixed decimal string WITHOUT using floats."""
    sign = "-" if f < 0 else ""
    af = abs(f)
    scale = 10 ** digits
    scaled = (af.numerator * scale) // af.denominator
    whole, frac = divmod(scaled, scale)
    return f"{sign}{whole}.{frac:0{digits}d}"


def _basin_contrast(limit: int) -> dict[str, object]:
    """Exact comparison of 3n+1 vs 3n-1 neighbor transitions & carry means on 1..limit."""
    def minus_basin(n: int) -> int:
        seen: dict[int, None] = {}
        x = n
        while x not in (1, 5, 17):
            if x in seen:
                return x
            seen[x] = None
            x = x // 2 if x % 2 == 0 else (3 * x - 1) // 2
        return x

    counts = {1: 0, 5: 0, 17: 0}
    prev = None
    diff_neighbors = 0
    for n in range(1, limit + 1):
        b = minus_basin(n)
        counts[b] = counts.get(b, 0) + 1
        if prev is not None and prev != b:
            diff_neighbors += 1
        prev = b
    # Compare mean odd-step gap on odd starts 1..limit (first 16 odd steps)
    sum_g_plus = sum_g_minus = 0
    cnt_odd = 0
    for n in range(1, limit + 1, 2):
        xp, xm = n, n
        for _ in range(16):
            np = 3 * xp + 1
            while np % 2 == 0:
                np //= 2
                sum_g_plus += 1
            xp = np
            nm = 3 * xm - 1
            while nm % 2 == 0:
                nm //= 2
                sum_g_minus += 1
            xm = nm
        cnt_odd += 1
    return {
        "limit": limit,
        "minus_basins": counts,
        "minus_neighbor_diff_frac": Fraction(diff_neighbors, limit - 1),
        "plus_mean_gap_16": Fraction(sum_g_plus, cnt_odd * 16),
        "minus_mean_gap_16": Fraction(sum_g_minus, cnt_odd * 16),
    }


def compare_twins(limit: int = 5000) -> dict[str, object]:
    specs = [
        ("3n+1_1", 1, 1, 30),
        ("3n+1_27", 27, 1, 41),
        ("3n+1_703", 703, 1, 60),
        ("Open_879->911", 879, 1, 41),
        ("Open_1071->1079", 1071, 1, 46),
        ("shadow_8^8-5", (8 ** 8) - 5, 1, 24),
        ("cantor_3^20-1", (3 ** 20) - 1, 1, 40),
        ("3n-1_1", 1, -1, 30),
        ("3n-1_5", 5, -1, 30),
        ("3n-1_17", 17, -1, 35),
    ]
    rows = []
    for label, x, sgn, st in specs:
        r = _syr_steps(x, sgn, st)
        r["label"] = label
        rows.append(r)
    basin = _basin_contrast(limit)
    return {"twins": rows, "basin": basin}


def eval_custom_feature(script_path: Path, steps: int = 40) -> dict[str, object]:
    spec = importlib.util.spec_from_file_location("anomaly_feature", str(script_path))
    if spec is None or spec.loader is None:
        raise ImportError(f"Cannot load feature script: {script_path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    fn = getattr(mod, "feature", None)
    if not callable(fn):
        raise AttributeError(f"{script_path} must define feature(x: int, sign: int, steps: int) -> Fraction")

    plus_starts = [27, 703, 879, 1071, (8 ** 6) - 5, (3 ** 12) - 1]
    minus_starts = [1, 5, 17, 25, 37, 41]
    pvals = [Fraction(fn(x, 1, steps)) for x in plus_starts]
    mvals = [Fraction(fn(x, -1, steps)) for x in minus_starts]
    pmin, pmax = min(pvals), max(pvals)
    mmin, mmax = min(mvals), max(mvals)
    disjoint = (pmax < mmin) or (mmax < pmin)
    return {
        "script": str(script_path),
        "plus_values": {str(x): str(v) for x, v in zip(plus_starts, pvals)},
        "minus_values": {str(x): str(v) for x, v in zip(minus_starts, mvals)},
        "plus_range": [str(pmin), str(pmax)],
        "minus_range": [str(mmin), str(mmax)],
        "disjoint_ranges": disjoint,
        "verdict": "SEPARATES_TWINS" if disjoint else "OVERLAPS_OR_SYMMETRIC",
    }


def cmd_self_test() -> int:
    data = compare_twins(limit=1000)
    assert len(data["twins"]) == 10
    b = data["basin"]
    assert sum(b["minus_basins"].values()) == 1000
    assert b["minus_basins"][1] > 0 and b["minus_basins"][5] > 0 and b["minus_basins"][17] > 0
    print("[PASS] anomaly_lab.py self-test: 10 twin traces + N=1000 basin contrast verified (zero floats).")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Track B +1 vs -1 twin anomaly lab")
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--compare-twins", action="store_true")
    parser.add_argument("--N", type=int, default=5000)
    parser.add_argument("--eval-feature", type=Path)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()

    if args.self_test:
        return cmd_self_test()
    if args.eval_feature:
        res = eval_custom_feature(args.eval_feature)
        if args.json:
            print(json.dumps(res, indent=2))
        else:
            print(f"=== Anomaly Feature Verdict: {res['verdict']} ({res['script']}) ===")
            print(f"  +1 range: [{res['plus_range'][0]}, {res['plus_range'][1]}]  vals={res['plus_values']}")
            print(f"  -1 range: [{res['minus_range'][0]}, {res['minus_range'][1]}]  vals={res['minus_values']}")
        return 0
    if args.compare_twins:
        data = compare_twins(limit=args.N)
        if args.json:
            safe = {
                "twins": [{k: (str(v) if isinstance(v, Fraction) else v) for k, v in r.items()} for r in data["twins"]],
                "basin": {k: (str(v) if isinstance(v, Fraction) else v) for k, v in data["basin"].items()},
            }
            print(json.dumps(safe, indent=2))
        else:
            print("=== Twin Anomaly Table (exact rational -> decimal display, zero floats) ===")
            print(f"{'Label':18s} {'sgn':>3s} {'mean_g':>7s} {'f(g=1)':>7s} {'persist':>7s} {'max1':>4s} {'v3_mean':>7s} {'ds3/step':>9s}")
            for r in data["twins"]:
                print(
                    f"{r['label']:18s} {r['sign']:+3d} "
                    f"{_fmt_frac(r['mean_gap']):>7s} {_fmt_frac(r['frac_g1']):>7s} "
                    f"{_fmt_frac(r['g1_persist']):>7s} {r['max_g1_run']:4d} "
                    f"{_fmt_frac(r['v3_plus_sign_mean']):>7s} {_fmt_frac(r['s3_delta_per_step']):>9s}"
                )
            b = data["basin"]
            print(f"\n=== Multi-Scale Contrast (1..{b['limit']}) ===")
            print(f"  3n-1 basins: {b['minus_basins']}  neighbor_diff={_fmt_frac(b['minus_neighbor_diff_frac'])}")
            print(f"  16-step odd mean gap: 3n+1={_fmt_frac(b['plus_mean_gap_16'])} vs 3n-1={_fmt_frac(b['minus_mean_gap_16'])}")
        return 0
    parser.print_help()
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
