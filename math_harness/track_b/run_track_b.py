#!/usr/bin/env python3
"""One-command Track B runner: guillotine evaluation + optional ledger auto-recording.

Usage:
  python3 -B math_harness/track_b/run_track_b.py --self-test
  python3 -B math_harness/track_b/run_track_b.py \
    --eval-script tasks/my_cand/cand.py --id trackb_v2_my_cand --family carry \
    [--mode auto|cycle|orbit] [--constraint "..."] [--record] [--json]
"""

from __future__ import annotations

import argparse
import json
import sys
import tempfile
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from math_harness.track_b.guillotine import evaluate_guillotine
from math_harness.track_b.mutation_ledger import LEDGER_PATH, append_entry, load_entries


def cmd_self_test() -> int:
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp)
        ledger = p / "ledger.jsonl"
        cand = p / "cand.py"
        cand.write_text("def check_orbit(s):\n    return True, 'toy'\n", encoding="utf-8")
        res = evaluate_guillotine(cand, mode="orbit")
        assert res["verdict"] == "KILL"
        first_fail = res["failures"][0]
        ok = append_entry(
            {
                "id": "selftest_1",
                "family": "test",
                "verdict": res["verdict"],
                "failed_world": first_fail["control"],
                "witness": first_fail["detail"],
                "constraint": "Self-test constraint",
            },
            ledger,
        )
        assert ok is True
        assert append_entry({"id": "selftest_1", "verdict": "KILL"}, ledger) is False
        assert len(load_entries(ledger)) == 1
    print("[PASS] run_track_b.py self-test: guillotine + idempotent ledger recording verified.")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Track B one-command runner")
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--eval-script", type=Path)
    parser.add_argument("--id", dest="cand_id")
    parser.add_argument("--family", default="unspecified")
    parser.add_argument("--mode", choices=["auto", "cycle", "orbit"], default="auto")
    parser.add_argument("--constraint", default="")
    parser.add_argument("--record", action="store_true")
    parser.add_argument("--ledger", type=Path, default=LEDGER_PATH)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()

    if args.self_test:
        return cmd_self_test()
    if not args.eval_script:
        parser.print_help()
        return 1

    res = evaluate_guillotine(args.eval_script, mode=args.mode)
    failures = res["failures"]
    failed_world = ", ".join(f["control"] for f in failures[:3]) if failures else "none"
    witness = failures[0]["detail"] if failures else "all 16-world checks passed"

    recorded = False
    if args.record:
        if not args.cand_id:
            parser.error("--record requires --id")
        constraint = args.constraint or (
            f"Candidate {args.cand_id} killed on {failed_world}; next mutation must handle this world."
            if res["verdict"] == "KILL"
            else f"Candidate {args.cand_id} survived guillotine; proceed to Stage 3 adversarial critique."
        )
        recorded = append_entry(
            {
                "id": args.cand_id,
                "family": args.family,
                "verdict": res["verdict"],
                "failed_world": failed_world,
                "witness": witness,
                "constraint": constraint,
            },
            args.ledger,
        )

    out = dict(res)
    out["active_constraints_count"] = len(load_entries(args.ledger))
    out["recorded"] = recorded
    if args.json:
        print(json.dumps(out, indent=2))
    else:
        print(f"=== Track B Verdict: {res['verdict']} (id={args.cand_id or 'unnamed'}, recorded={recorded}) ===")
        for r in res["cycle_results"]:
            print(f"  [cycle {r['verdict']:14s}] {r['control']:18s} {r['detail']}")
        for r in res["orbit_results"]:
            print(f"  [orbit {r['verdict']:14s}] {r['control']:20s} ({r['role']}) {r['detail']}")
        print(f"Active mutation constraints in ledger: {out['active_constraints_count']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
