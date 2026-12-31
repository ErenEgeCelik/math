#!/usr/bin/env python3
"""Post-mortem mutation constraint ledger for Track B (`log/mutation_constraints.jsonl`).

Usage:
  python3 -B math_harness/track_b/mutation_ledger.py --seed
  python3 -B math_harness/track_b/mutation_ledger.py --list
  python3 -B math_harness/track_b/mutation_ledger.py --prompt-block
  python3 -B math_harness/track_b/mutation_ledger.py --record \
    --id trackb_v2_foo --family carry --verdict KILL \
    --failed-world cantor_3m_minus_1 --witness "z=3^80-1 => -79" \
    --constraint "Must stay bounded on z=3^m-1 Cantor seeds."
"""

from __future__ import annotations

import argparse
import json
from datetime import datetime, timezone
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
LEDGER_PATH = REPO_ROOT / "log" / "mutation_constraints.jsonl"

SEED_CONSTRAINTS: list[dict[str, str]] = [
    {
        "id": "MC-01",
        "family": "local_symmetry",
        "verdict": "KILL",
        "failed_world": "3n-1_5, 3n-1_17",
        "witness": "mod 2^k/3^m impurity flat ~0.666; untrunct. depth-d tree depends only on y mod 3^d",
        "constraint": "No fixed-modulus (mod 2^k or 3^m) local statistic or residue histogram; must break y -> -y reflection.",
    },
    {
        "id": "MC-02",
        "family": "adelic_entropy",
        "verdict": "KILL",
        "failed_world": "stealth_fuel",
        "witness": "n_k = (2^(k+2)-5)/3 -> 2^k-1 (k=5: 27->41->31)",
        "constraint": "No finite-horizon local fuel/energy potential Psi_T; must handle unbounded stealth-fuel preimages.",
    },
    {
        "id": "MC-03",
        "family": "two_room_gluing",
        "verdict": "KILL",
        "failed_world": "Open_879->911, Open_1071->1079, 3n-1_17",
        "witness": "det=2^((s/g)L)-3^((s/g)O); kappa(-)=2^mR-3^s-kappa(+); Open_879 survives k=3..19",
        "constraint": "No (H,L) overlapping-window seam gluing or X_ceil-anchored local CRT; collapses to D|B until full wraparound.",
    },
    {
        "id": "MC-04",
        "family": "primitive_abc",
        "verdict": "KILL",
        "failed_world": "primitive_triple_collision",
        "witness": "101010 and 111000 both collapse to 27+37=64 (3n-1: 64+17=81)",
        "constraint": "Never discard word-dependent offset B(w) into a primitive abc triple; unreduced divisibility D|B(w) must survive.",
    },
    {
        "id": "MC-05",
        "family": "base3_digits",
        "verdict": "KILL",
        "failed_world": "cantor_3m_minus_1",
        "witness": "z=3^m-1 gives Phi_2a(z,1)=1-m (-9,-19,-39,-79 for m=10,20,40,80)",
        "constraint": "Unamortized base-3 digit-sum surplus s_3(z)-s_3(x_s) fails Cantor seeds; any base-3 observable must amortize v_3(z+1) / L_3(z).",
    },
    {
        "id": "MC-06",
        "family": "renewal_2adic",
        "verdict": "KILL",
        "failed_world": "pure_ones_2k_minus_1",
        "witness": "k_0=1198 => k_1=17, Phi_1a=+13, Phi_1b=17/4 (z=27 => +1)",
        "constraint": "No renewal potential measuring k_{j+1}-a_j-L_2(m_j); 2-adic lifts fuel unbounded run regrowth.",
    },
    {
        "id": "MC-07",
        "family": "neg_attractor",
        "verdict": "KILL",
        "failed_world": "escape_5n1",
        "witness": "5n+1 at z=7 satisfies D_s<0 and Q_s>=1 on 200/200 steps; 3n+1 climbs crash Phi_3b to 2^-106",
        "constraint": "Positivity-vs-negative-attractor shadow ratios Q_s must reject diverging 5n+1 without crashing on 3n+1 climbs (27, 703).",
    },
    {
        "id": "MC-08",
        "family": "transfer_matrix",
        "verdict": "KILL",
        "failed_world": "unbalanced_e306",
        "witness": "p <= L^(2/3-eps) << |D|; E_4 excess 97.8% trivial integer swaps; I_top blows up as 2^(cO)",
        "constraint": "No polynomial-modulus transfer-matrix bound or bounded-amplitude I_top on unbalanced high-entropy cycles (x_max/x_min=2^(cO)).",
    },
]


def load_entries(path: Path = LEDGER_PATH) -> list[dict[str, str]]:
    if not path.is_file():
        return []
    entries: list[dict[str, str]] = []
    for line in path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if line:
            entries.append(json.loads(line))
    return entries


def append_entry(entry: dict[str, str], path: Path = LEDGER_PATH) -> bool:
    """Append entry idempotently by `id` (or append with timestamp if new)."""
    path.parent.mkdir(parents=True, exist_ok=True)
    existing = load_entries(path)
    if any(e.get("id") == entry["id"] for e in existing):
        return False
    rec = dict(entry)
    rec.setdefault("timestamp", datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"))
    with path.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(rec, ensure_ascii=False) + "\n")
    return True


def seed_ledger(path: Path = LEDGER_PATH) -> int:
    added = 0
    for item in SEED_CONSTRAINTS:
        if append_entry(item, path):
            added += 1
    return added


def format_prompt_block(entries: list[dict[str, str]]) -> str:
    lines = [
        "## Mandatory Track B Post-Mortem Constraints (Auto-Injected)",
        "",
        "Every new candidate object MUST explicitly satisfy or bypass all active `KILL` constraints below:",
        "",
    ]
    for e in entries:
        if e.get("verdict") == "KILL":
            lines.append(
                f"- **{e['id']}** (`{e.get('family','')}`, killed by `{e.get('failed_world','')}`): "
                f"{e.get('constraint','')} *(witness: {e.get('witness','')})*"
            )
    survivors = [e for e in entries if e.get("verdict") == "SURVIVES_TO_STAGE3"]
    if survivors:
        lines.append("")
        lines.append("### Active Stage-3 Survivors")
        for e in survivors:
            lines.append(f"- **{e['id']}** (`{e.get('family','')}`): {e.get('constraint','')}")
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(description="Track B post-mortem mutation constraint ledger")
    parser.add_argument("--ledger", type=Path, default=LEDGER_PATH)
    parser.add_argument("--seed", action="store_true", help="Idempotently seed v5-v9 constraints")
    parser.add_argument("--list", action="store_true", help="Print ledger summary")
    parser.add_argument("--prompt-block", action="store_true", help="Print markdown block for worker prompts")
    parser.add_argument("--record", action="store_true", help="Append one new verdict record")
    parser.add_argument("--id", dest="entry_id")
    parser.add_argument("--family", default="unspecified")
    parser.add_argument("--verdict", choices=["KILL", "SURVIVES_TO_STAGE3"])
    parser.add_argument("--failed-world", default="none")
    parser.add_argument("--witness", default="")
    parser.add_argument("--constraint", default="")
    args = parser.parse_args()

    if args.seed:
        added = seed_ledger(args.ledger)
        total = len(load_entries(args.ledger))
        print(f"[SEED] added={added} total={total} path={args.ledger}")
        return 0

    if args.record:
        if not args.entry_id or not args.verdict:
            parser.error("--record requires --id and --verdict")
        ok = append_entry(
            {
                "id": args.entry_id,
                "family": args.family,
                "verdict": args.verdict,
                "failed_world": args.failed_world,
                "witness": args.witness,
                "constraint": args.constraint or f"Record from {args.entry_id}.",
            },
            args.ledger,
        )
        print(f"[RECORD] id={args.entry_id} verdict={args.verdict} appended={ok}")
        return 0

    entries = load_entries(args.ledger)
    if args.prompt_block:
        print(format_prompt_block(entries))
        return 0

    kills = sum(1 for e in entries if e.get("verdict") == "KILL")
    surv = sum(1 for e in entries if e.get("verdict") == "SURVIVES_TO_STAGE3")
    print(f"=== Mutation Constraint Ledger ({len(entries)} entries: {kills} KILL, {surv} SURVIVES_TO_STAGE3) ===")
    for e in entries:
        print(f"  - [{e['verdict']:18s}] {e['id']:22s} ({e.get('family','')}) world={e.get('failed_world','')}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
