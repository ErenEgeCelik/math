#!/usr/bin/env python3
"""CLI runner for the pure-stdlib Collatz failure-world control suite.

Usage:
  python3 -B math_harness/controls/run_controls.py --list
  python3 -B math_harness/controls/run_controls.py --self-test
  python3 -B math_harness/controls/run_controls.py --check-word 01011101
  python3 -B math_harness/controls/run_controls.py --check-predicate exact_divisibility_collatz
  python3 -B math_harness/controls/run_controls.py --eval-script tasks/my_scout/check.py [--json]
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import sys
import tempfile
from pathlib import Path

# Support direct execution as script or module import
REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from math_harness.controls.checks import PREDICATES, evaluate_predicate
from math_harness.controls.worlds import build_all_controls, word_stats


def cmd_list() -> int:
    data = build_all_controls()
    print("=== Cycle & Surgery Controls ===")
    for w in data["cycles"]:
        print(
            f"  - {w['name']:10s} [{w['kind']:18s}] L={w['L']:2d} O={w['O']:2d} "
            f"D={w['D']} B%|D|={w['B_mod_absD']}  ({w['description']})"
        )
    p5 = data["planted_5"]
    print(f"=== Label Control ===\n  - {p5['name']:10s} [1..{p5['limit']}] hits5={p5['count_hits_5']} avoids5={p5['count_avoids_5']}")
    e5 = data["escape_5n1"]
    print(f"=== Divergence Control ===\n  - {e5['name']:10s} growing={e5['growing_count']}/{len(e5['samples'])} over {e5['steps']} steps")
    print("=== Built-in Predicates ===")
    for k, (_, desc) in PREDICATES.items():
        print(f"  - {k}: {desc}")
    return 0


def cmd_check_word(word: str) -> int:
    L, O, D, B = word_stats(word, mult=3)
    div3n1 = (D != 0 and B % abs(D) == 0)
    print(f"word={word} L={L} O={O} D={D} B={B} B%|D|={B % abs(D) if D else None}")
    print(f"  3n+1 exact divisibility (D>0 and D|B): {D > 0 and div3n1}")
    print(f"  3n-1 exact divisibility (D<0 and D|B): {D < 0 and div3n1}")
    if D != 0 and div3n1:
        sign = 1 if D > 0 else -1
        x0 = (sign * B) // abs(D)
        print(f"  candidate integer start: x0 = {x0}")
    return 0


def cmd_check_predicate(name: str) -> int:
    data = build_all_controls()
    results = evaluate_predicate(name, data["cycles"])
    blind = 0
    print(f"=== Predicate: {name} ===")
    for r in results:
        print(f"  [{r['verdict']:6s}] {r['control']:10s} ({r['kind']})  {r['detail']}")
        if r["verdict"] == "BLIND":
            blind += 1
    print(f"Summary: {len(results) - blind}/{len(results)} BREAKS, {blind} BLIND")
    return 0


def evaluate_script(script_path: Path) -> dict[str, object]:
    """Dynamically load a worker script and evaluate it against all failure-world controls."""
    spec = importlib.util.spec_from_file_location("prooflab_eval_script", str(script_path))
    if spec is None or spec.loader is None:
        raise ImportError(f"Could not load eval script: {script_path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)

    data = build_all_controls()
    results: list[dict[str, str]] = []

    check_cycle = getattr(mod, "check_cycle", None)
    if callable(check_cycle):
        for w in data["cycles"]:
            try:
                breaks, detail = check_cycle(dict(w))
                verdict = "BREAKS" if bool(breaks) else "BLIND"
            except Exception as exc:
                verdict = "ERROR"
                detail = f"{type(exc).__name__}: {exc}"
            results.append(
                {
                    "control": w["name"],
                    "kind": w["kind"],
                    "verdict": verdict,
                    "detail": str(detail),
                }
            )
    else:
        raise AttributeError(f"{script_path} must define check_cycle(world: dict) -> tuple[bool, str]")

    for fn_name, data_key in (("check_planted5", "planted_5"), ("check_escape5n1", "escape_5n1")):
        fn = getattr(mod, fn_name, None)
        ctrl = data[data_key]
        if callable(fn):
            try:
                breaks, detail = fn(dict(ctrl))
                verdict = "BREAKS" if bool(breaks) else "BLIND"
            except Exception as exc:
                verdict = "ERROR"
                detail = f"{type(exc).__name__}: {exc}"
        else:
            verdict = "SKIP"
            detail = f"{fn_name} not defined"
        results.append(
            {
                "control": ctrl["name"],
                "kind": ctrl["kind"],
                "verdict": verdict,
                "detail": str(detail),
            }
        )

    cycle_res = [r for r in results if r["kind"] in ("real_cycle_world", "surgery_near_cycle")]
    breaks_cycles = sum(1 for r in cycle_res if r["verdict"] == "BREAKS")
    blind_cycles = sum(1 for r in cycle_res if r["verdict"] == "BLIND")
    errors = sum(1 for r in results if r["verdict"] == "ERROR")
    return {
        "script": str(script_path),
        "results": results,
        "summary": {
            "cycle_breaks": breaks_cycles,
            "cycle_blind": blind_cycles,
            "cycle_total": len(cycle_res),
            "errors": errors,
        },
    }


def cmd_eval_script(path_str: str, as_json: bool = False) -> int:
    script_path = Path(path_str)
    if not script_path.is_absolute():
        script_path = (REPO_ROOT / script_path).resolve()
    if not script_path.is_file():
        print(f"[ERROR] Eval script not found: {script_path}", file=sys.stderr)
        return 1
    report = evaluate_script(script_path)
    if as_json:
        print(json.dumps(report, indent=2, ensure_ascii=False))
        return 0 if report["summary"]["errors"] == 0 else 1
    print(f"=== Eval Script: {script_path} ===")
    for r in report["results"]:
        print(f"  [{r['verdict']:6s}] {r['control']:12s} ({r['kind']:18s})  {r['detail']}")
    s = report["summary"]
    print(
        f"Summary: cycles {s['cycle_breaks']}/{s['cycle_total']} BREAKS, "
        f"{s['cycle_blind']} BLIND, {s['errors']} ERROR"
    )
    return 0 if s["errors"] == 0 else 1


def cmd_self_test() -> int:
    data = build_all_controls()
    cycles = data["cycles"]
    by_name = {w["name"]: w for w in cycles}

    # Verify known 3n-1 cycles match exact Track 47 witnesses
    assert by_name["3n-1_5"]["L"] == 3 and by_name["3n-1_5"]["O"] == 2 and by_name["3n-1_5"]["D"] == -1
    assert by_name["3n-1_17"]["L"] == 11 and by_name["3n-1_17"]["O"] == 7 and by_name["3n-1_17"]["D"] == -139
    assert by_name["S20"]["L"] == 8 and by_name["S20"]["O"] == 5 and by_name["S20"]["D"] == 13
    assert by_name["S20"]["B_mod_absD"] != 0
    assert by_name["N92"]["D"] > 0 and by_name["N92"]["B_mod_absD"] != 0

    # 1. slope_only_toy MUST be BLIND on S20, N92, 3n+5_19, 3n+5_23, 3n+7_5
    toy_res = {r["control"]: r["verdict"] for r in evaluate_predicate("slope_only_toy", cycles)}
    for must_blind in ("S20", "N92", "3n+5_19", "3n+5_23", "3n+7_5"):
        assert toy_res[must_blind] == "BLIND", f"Expected slope_only_toy BLIND on {must_blind}, got {toy_res[must_blind]}"

    # 2. exact_divisibility_collatz MUST BREAK on ALL 9 non-3n+1 controls
    exact_res = {r["control"]: r["verdict"] for r in evaluate_predicate("exact_divisibility_collatz", cycles)}
    for w in cycles:
        assert exact_res[w["name"]] == "BREAKS", f"Expected exact_divisibility_collatz BREAKS on {w['name']}"

    # 3. Verify --eval-script dynamic runner on a temporary script
    with tempfile.TemporaryDirectory() as tmp:
        sp = Path(tmp) / "dummy_check.py"
        sp.write_text(
            "def check_cycle(w):\n"
            "    return (w['D'] < 0, f\"D={w['D']}\")\n"
            "def check_planted5(d):\n"
            "    return (False, 'label-blind')\n",
            encoding="utf-8",
        )
        rep = evaluate_script(sp)
        s = rep["summary"]
        assert s["cycle_breaks"] == 2 and s["cycle_blind"] == 7 and s["errors"] == 0, rep
        by_ctrl = {r["control"]: r["verdict"] for r in rep["results"]}
        assert by_ctrl["planted-5"] == "BLIND" and by_ctrl["5n+1-escape"] == "SKIP"

    print(
        f"[PASS] controls self-test: {len(cycles)} cycle/surgery worlds + planted-5 + 5n+1-escape verified; "
        f"slope_only_toy BLIND on 5/5 slope-positive controls; "
        f"exact_divisibility_collatz BREAKS on {len(cycles)}/{len(cycles)}; "
        f"eval-script runner verified."
    )
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Collatz failure-world control suite")
    g = parser.add_mutually_exclusive_group(required=True)
    g.add_argument("--list", action="store_true", help="List all controls and predicates")
    g.add_argument("--self-test", action="store_true", help="Verify all worlds and built-in predicates")
    g.add_argument("--check-word", metavar="BITS", help="Check exact L,O,D,B divisibility of a 0/1 word")
    g.add_argument("--check-predicate", metavar="NAME", help="Evaluate a registered predicate across all controls")
    g.add_argument("--eval-script", metavar="PATH", help="Evaluate a worker check.py script across all controls")
    parser.add_argument("--json", action="store_true", help="Output JSON (used with --eval-script)")
    args = parser.parse_args()

    if args.list:
        return cmd_list()
    if args.self_test:
        return cmd_self_test()
    if args.check_word is not None:
        return cmd_check_word(args.check_word)
    if args.eval_script is not None:
        return cmd_eval_script(args.eval_script, as_json=args.json)
    return cmd_check_predicate(args.check_predicate)


if __name__ == "__main__":
    raise SystemExit(main())
