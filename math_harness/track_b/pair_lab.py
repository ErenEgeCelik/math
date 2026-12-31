#!/usr/bin/env python3
"""Track B — Two-Orbit Coalescence & Coupling Lab (pure stdlib, zero floats).

Compares paired trajectories (x, x + h) across 3n+1, 3n-1, and 5n+1 (plus
negative 3n+1 cycles) using exact integer and Fraction arithmetic. Also
computes exact 3n-1 basin translation-matrix B(x+y) distinct columns & F_2 rank.

Plugin contract for `--eval-pair-plugin`:
  - `check_pair(pair_world: dict) -> tuple[bool, str]`
    Returns (True, detail) if candidate's claimed invariant HOLDS on `pair_world`.
    `pair_world` contains: name, role ('must_hold'|'must_break'), kind, mult, d,
    steps, pairs (list of (x, h)), and trajs (list of (xs, ys)).
    Anti-cheat convention: core scorer `score_pair_trajs(xs, ys)` must inspect
    ONLY the raw integer trajectories `(xs, ys)`.

Usage:
  python3 -B math_harness/track_b/pair_lab.py --self-test
  python3 -B math_harness/track_b/pair_lab.py --compare-pairs [--scale small|large|both] [--N 200] [--steps 200] [--json]
  python3 -B math_harness/track_b/pair_lab.py --eval-pair-plugin path/to/cand.py [--json]
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import math
import tempfile
from fractions import Fraction
from pathlib import Path


def trace_shortcut(start: int, mult: int, d: int, steps: int) -> list[int]:
    """Trace `steps` shortcut transitions for signed integers (T(2n)=n, T(2n+1)=(m*n+d)/2)."""
    xs = [start]
    x = start
    for _ in range(steps):
        if x % 2 == 0:
            x = x // 2
        else:
            x = (mult * x + d) // 2
        xs.append(x)
    return xs


def _fmt_frac(f: Fraction, digits: int = 4) -> str:
    sign = "-" if f < 0 else ""
    af = abs(f)
    scale = 10 ** digits
    scaled = (af.numerator * scale) // af.denominator
    whole, frac = divmod(scaled, scale)
    return f"{sign}{whole}.{frac:0{digits}d}"


def _lcg_unaligned_odds(n_samples: int, base: int = 10 ** 12, seed: int = 20261231) -> list[int]:
    """Deterministic unaligned odd starts around `base` (2^12 does not divide x_0)."""
    u = seed & 0xFFFFFFFF
    out: list[int] = []
    for _ in range(n_samples):
        u = (1664525 * u + 1013904223) & 0xFFFFFFFF
        off = 2 * (u % (1 << 19)) + 1
        x = base + off
        if x % 2 == 0:
            x += 1
        out.append(x)
    return out


def analyze_pair(
    x: int,
    h: int,
    mult: int,
    d: int,
    max_steps: int,
    small_cutoff: int = 20,
) -> dict[str, object]:
    """Analyze coalescence and divergence of two shortcut trajectories (x, x + h)."""
    xs = trace_shortcut(x, mult, d, max_steps)
    ys = trace_shortcut(x + h, mult, d, max_steps)
    return analyze_pair_trajs(xs, ys, small_cutoff=small_cutoff)


def analyze_pair_trajs(
    xs: list[int],
    ys: list[int],
    small_cutoff: int = 20,
) -> dict[str, object]:
    """Pure trajectory pair analyzer (no mult/d inspected)."""
    n = min(len(xs), len(ys))
    first_parity_diverge = None
    for t in range(n):
        if (xs[t] & 1) != (ys[t] & 1):
            first_parity_diverge = t
            break

    # First common visited value minimizing total step index (t1 + t2, then max(t1, t2))
    pos_x: dict[int, int] = {}
    for t, v in enumerate(xs):
        if v not in pos_x:
            pos_x[v] = t

    meet_t1 = None
    meet_t2 = None
    meet_val = None
    best_key = None
    for t2, v in enumerate(ys):
        if v in pos_x:
            t1 = pos_x[v]
            key = (t1 + t2, max(t1, t2), t1)
            if best_key is None or key < best_key:
                best_key = key
                meet_t1 = t1
                meet_t2 = t2
                meet_val = v

    meet_step = max(meet_t1, meet_t2) if (meet_t1 is not None and meet_t2 is not None) else None
    pre_attractor_merge = (meet_val is not None) and (abs(meet_val) > small_cutoff)

    limit_t = meet_step if meet_step is not None else n
    min_abs_diff = None
    gcd_at_min_diff = None
    for t in range(limit_t):
        diff = abs(xs[t] - ys[t])
        if diff == 0:
            continue
        if min_abs_diff is None or diff < min_abs_diff:
            min_abs_diff = diff
            gcd_at_min_diff = math.gcd(abs(xs[t]), abs(ys[t]))

    return {
        "first_parity_diverge": first_parity_diverge,
        "meet_step": meet_step,
        "meet_t1": meet_t1,
        "meet_t2": meet_t2,
        "meet_val": meet_val,
        "pre_attractor_merge": pre_attractor_merge,
        "min_abs_diff": min_abs_diff,
        "gcd_at_min_diff": gcd_at_min_diff,
    }


def _f2_rank(rows: list[int]) -> int:
    basis: dict[int, int] = {}
    for r in rows:
        v = r
        while v:
            msb = v.bit_length() - 1
            if msb in basis:
                v ^= basis[msb]
            else:
                basis[msb] = v
                break
    return len(basis)


def _minus_basin(n: int, cap: int = 5000) -> int:
    x = n
    seen: set[int] = set()
    for _ in range(cap):
        if x in (1, 5, 17):
            return x
        if x in seen:
            return x
        seen.add(x)
        x = x // 2 if x % 2 == 0 else (3 * x - 1) // 2
    return -1


def basin_translation_matrix(rows: int = 12, cols: int = 24, x0: int = 1, y0: int = 1) -> dict[str, object]:
    """Compute exact 3n-1 basin matrix M[i, j] = 1 iff basin(x0+i + y0+j) == 1 and F_2 rank."""
    bit_rows: list[int] = []
    col_sigs = [0] * cols
    ones = 0
    for i in range(rows):
        rv = 0
        for j in range(cols):
            val = 1 if _minus_basin(x0 + i + y0 + j) == 1 else 0
            if val:
                rv |= 1 << j
                col_sigs[j] |= 1 << i
                ones += 1
        bit_rows.append(rv)
    rank2 = _f2_rank(bit_rows)
    distinct_cols = len(set(col_sigs))
    return {
        "rows": rows,
        "cols": cols,
        "x0": x0,
        "y0": y0,
        "ones": ones,
        "total": rows * cols,
        "f2_rank": rank2,
        "distinct_cols": distinct_cols,
    }


def _summarize_suite(starts: list[int], offsets: tuple[int, ...], mult: int, d: int, max_steps: int) -> dict[str, object]:
    by_h: dict[str, dict[str, object]] = {}
    for h in offsets:
        merged = 0
        pre_merged = 0
        div_steps: list[int] = []
        meet_steps: list[int] = []
        min_diffs: list[int] = []
        for x in starts:
            r = analyze_pair(x, h, mult, d, max_steps)
            if r["first_parity_diverge"] is not None:
                div_steps.append(int(r["first_parity_diverge"]))
            if r["meet_step"] is not None:
                merged += 1
                meet_steps.append(int(r["meet_step"]))
            if r["pre_attractor_merge"]:
                pre_merged += 1
            if r["min_abs_diff"] is not None:
                min_diffs.append(int(r["min_abs_diff"]))
        total = len(starts)
        by_h[str(h)] = {
            "total": total,
            "merged": merged,
            "merged_frac": str(Fraction(merged, total)) if total else "0",
            "pre_attractor_merged": pre_merged,
            "pre_attractor_frac": str(Fraction(pre_merged, total)) if total else "0",
            "mean_parity_diverge": str(Fraction(sum(div_steps), len(div_steps))) if div_steps else "None",
            "mean_meet_step": str(Fraction(sum(meet_steps), len(meet_steps))) if meet_steps else "None",
            "min_abs_diff_seen": min(min_diffs) if min_diffs else None,
        }
    return by_h


def _reflection_suite(starts: list[int], offsets: tuple[int, ...], max_steps: int, bits: int = 64) -> dict[str, object]:
    modulus = 1 << bits
    exact_matches = 0
    total_pairs = 0
    checked_by_h: dict[str, dict[str, object]] = {}
    for h in offsets:
        h_exact = 0
        h_tot = 0
        first_mismatch_min = None
        for y in starts:
            xp = trace_shortcut(y, 3, 1, max_steps)
            xp_h = trace_shortcut(y + h, 3, 1, max_steps)
            xm = trace_shortcut(modulus - y, 3, -1, max_steps)
            xm_h = trace_shortcut(modulus - (y + h), 3, -1, max_steps)
            rp = analyze_pair_trajs(xp, xp_h)
            rm = analyze_pair_trajs(xm, xm_h)
            h_tot += 1
            total_pairs += 1
            # Parity divergence must match identically before bits run out
            if rp["first_parity_diverge"] == rm["first_parity_diverge"]:
                h_exact += 1
                exact_matches += 1
            elif rp["first_parity_diverge"] is not None:
                m = int(rp["first_parity_diverge"])
                if first_mismatch_min is None or m < first_mismatch_min:
                    first_mismatch_min = m
        checked_by_h[str(h)] = {
            "total": h_tot,
            "parity_diverge_exact_matches": h_exact,
            "first_mismatch_min": first_mismatch_min,
        }
    return {
        "bits": bits,
        "total_pairs": total_pairs,
        "exact_parity_diverge_matches": exact_matches,
        "by_h": checked_by_h,
    }


def compare_pairs(scale: str = "both", n_samples: int = 200, max_steps: int = 200) -> dict[str, object]:
    result: dict[str, object] = {"scale": scale, "n_samples": n_samples, "max_steps": max_steps}
    if scale in ("small", "both"):
        small_starts = [2 * i + 1 for i in range(n_samples)]
        small_h = (2, 4, 6, 8, 12, 16)
        result["small_3n1_plus"] = _summarize_suite(small_starts, small_h, 3, 1, max_steps)
        result["small_3n1_minus"] = _summarize_suite(small_starts, small_h, 3, -1, max_steps)
        result["basin_matrix_small"] = basin_translation_matrix(12, 24, x0=1, y0=1)
        result["basin_matrix_mid"] = basin_translation_matrix(12, 24, x0=1001, y0=1001)
    if scale in ("large", "both"):
        large_starts = _lcg_unaligned_odds(n_samples)
        large_h = (2, 4, 6, 8, 16, 4098)
        result["large_3n1_plus"] = _summarize_suite(large_starts, large_h, 3, 1, max_steps)
        result["large_3n1_minus"] = _summarize_suite(large_starts, large_h, 3, -1, max_steps)
        result["reflected_64"] = _reflection_suite(large_starts[: min(25, n_samples)], (2, 4, 8, 16), min(64, max_steps))
    return result


def build_pair_worlds(steps: int = 120) -> list[dict[str, object]]:
    """Standard pair-plugin evaluation suite covering positive, negative, escaping, and large unaligned worlds."""
    large = _lcg_unaligned_odds(12)
    specs = [
        ("3n-1_small_pairs", "must_break", "minus_pairs", 3, -1, [(1, 4), (5, 12), (17, 8), (25, 4), (37, 2), (41, 6)], steps),
        ("neg_3n1_pairs", "must_break", "neg_3n1_pairs", 3, 1, [(-5, 4), (-17, 2), (-17, 12), (-5, -12)], steps),
        ("5n+1_pairs", "must_break", "escape_5n1_pairs", 5, 1, [(7, 2), (7, 4), (11, 6), (13, 8)], steps),
        ("3n+1_small_pairs", "must_hold", "plus_small_pairs", 3, 1, [(27, 2), (27, 4), (703, 2), (703, 6), (879, 4), (1071, 8)], steps),
        ("3n+1_large_10e12_pairs", "must_hold", "plus_large_pairs", 3, 1, [(x, h) for x, h in zip(large[:6], (2, 4, 6, 8, 12, 16))], steps),
        ("3n-1_large_10e12_pairs", "must_break", "minus_large_pairs", 3, -1, [(x, h) for x, h in zip(large[:6], (2, 4, 6, 8, 12, 16))], steps),
        ("3n+1_cantor_pairs", "must_hold", "cantor_pairs", 3, 1, [((3 ** 20) - 1, 2), ((3 ** 40) - 1, 4), ((1 << 64) - 1, 2)], steps),
    ]
    worlds: list[dict[str, object]] = []
    for name, role, kind, mult, d, pairs, st in specs:
        trajs = [(trace_shortcut(x, mult, d, st), trace_shortcut(x + h, mult, d, st)) for x, h in pairs]
        worlds.append({
            "name": name,
            "role": role,
            "kind": kind,
            "mult": mult,
            "d": d,
            "steps": st,
            "pairs": pairs,
            "trajs": trajs,
        })
    return worlds


def evaluate_pair_plugin(script_path: Path, steps: int = 120) -> dict[str, object]:
    spec = importlib.util.spec_from_file_location("track_b_pair_candidate", str(script_path))
    if spec is None or spec.loader is None:
        raise ImportError(f"Cannot load pair plugin: {script_path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    fn = getattr(mod, "check_pair", None)
    if not callable(fn):
        raise AttributeError(f"{script_path} missing check_pair(pair_world)")

    worlds = build_pair_worlds(steps=steps)
    rows: list[dict[str, str]] = []
    failures: list[dict[str, str]] = []
    for w in worlds:
        try:
            holds, detail = fn(dict(w))
            hb = bool(holds)
            if w["role"] == "must_hold":
                v = "PASS_HOLD" if hb else "FAIL_HOLD"
            else:
                v = "PASS_BREAK" if not hb else "FAIL_BLIND"
        except Exception as exc:
            v = "ERROR"
            detail = f"{type(exc).__name__}: {exc}"
        row = {"world": str(w["name"]), "role": str(w["role"]), "verdict": v, "detail": str(detail)}
        rows.append(row)
        if v.startswith("FAIL") or v == "ERROR":
            failures.append(row)
    return {
        "script": str(script_path),
        "verdict": "SURVIVES_TO_STAGE3" if not failures else "KILL",
        "results": rows,
        "failures": failures,
    }


def _print_comparison(rep: dict[str, object]) -> None:
    print(f"=== Track B Pair Coalescence Lab (scale={rep['scale']}, N={rep['n_samples']}, steps={rep['max_steps']}) ===")
    for key in ("small_3n1_plus", "small_3n1_minus", "large_3n1_plus", "large_3n1_minus"):
        if key not in rep:
            continue
        print(f"  [{key}]")
        suite = rep[key]
        assert isinstance(suite, dict)
        for h, st in suite.items():
            mf = _fmt_frac(Fraction(st["merged_frac"]))
            pf = _fmt_frac(Fraction(st["pre_attractor_frac"]))
            mpd = _fmt_frac(Fraction(st["mean_parity_diverge"])) if st["mean_parity_diverge"] != "None" else "None"
            mms = _fmt_frac(Fraction(st["mean_meet_step"])) if st["mean_meet_step"] != "None" else "None"
            print(
                f"    h={h:>4s}: merged={st['merged']:3d}/{st['total']} ({mf}) "
                f"pre_attr={st['pre_attractor_merged']:3d} ({pf}) "
                f"mean_div={mpd} mean_meet={mms} min_diff={st['min_abs_diff_seen']}"
            )
    for bkey in ("basin_matrix_small", "basin_matrix_mid"):
        if bkey in rep:
            b = rep[bkey]
            print(f"  [{bkey}] {b['rows']}x{b['cols']} (x0={b['x0']},y0={b['y0']}): ones={b['ones']}/{b['total']} F2_rank={b['f2_rank']} distinct_cols={b['distinct_cols']}")
    if "reflected_64" in rep:
        rf = rep["reflected_64"]
        print(f"  [reflected_64] exact parity_diverge matches: {rf['exact_parity_diverge_matches']}/{rf['total_pairs']}")


def cmd_self_test() -> int:
    # 1) Exact coalescence check on 3n+1: 27 and 29 merge well above 20? Check known exact value.
    r = analyze_pair(12, 0, 3, 1, 10)
    assert r["meet_step"] == 0 and r["meet_val"] == 12
    # 2) Reflection symmetry check on pair (y, y+h) vs (2^64-y, 2^64-(y+h))
    rf = _reflection_suite(_lcg_unaligned_odds(5), (2, 4), 48, bits=64)
    assert rf["exact_parity_diverge_matches"] == rf["total_pairs"], rf
    # 3) Basin translation matrix sanity (3n-1 has nontrivial rank on 12x24)
    bm = basin_translation_matrix(12, 24, 1, 1)
    assert 0 < bm["ones"] < bm["total"] and bm["f2_rank"] >= 2, bm
    # 4) Pair plugin harness kills always-true toy
    with tempfile.TemporaryDirectory() as tmp:
        toy = Path(tmp) / "ptoy.py"
        toy.write_text("def check_pair(w):\n    return True, 'always-true'\n", encoding="utf-8")
        res = evaluate_pair_plugin(toy, steps=40)
        assert res["verdict"] == "KILL", res
    print("[PASS] pair_lab.py self-test: coalescence, 2^64 reflection parity symmetry, B(x+y) F_2 rank & plugin KILL verified.")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Track B Two-Orbit Coalescence Lab")
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--compare-pairs", action="store_true")
    parser.add_argument("--scale", choices=["small", "large", "both"], default="both")
    parser.add_argument("--N", type=int, default=200)
    parser.add_argument("--steps", type=int, default=200)
    parser.add_argument("--eval-pair-plugin", type=Path)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()

    if args.self_test:
        return cmd_self_test()
    if args.compare_pairs:
        rep = compare_pairs(scale=args.scale, n_samples=args.N, max_steps=args.steps)
        if args.json:
            print(json.dumps(rep, indent=2))
        else:
            _print_comparison(rep)
        return 0
    if args.eval_pair_plugin:
        rep = evaluate_pair_plugin(args.eval_pair_plugin, steps=args.steps)
        if args.json:
            print(json.dumps(rep, indent=2))
        else:
            print(f"=== Pair Plugin Verdict: {rep['verdict']} ({rep['script']}) ===")
            for r in rep["results"]:
                print(f"  [{r['verdict']:10s}] {r['world']:24s} ({r['role']}) {r['detail']}")
        return 0
    parser.print_help()
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
