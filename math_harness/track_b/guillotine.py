#!/usr/bin/env python3
"""Track B — 20-World Hostile Litmus Guillotine (pure stdlib, zero floats).

Extends the 11 controls in `math_harness/controls/` with 9 killer worlds from
Harness v7–v12 post-mortems:
  12. pure_ones_2k_minus_1   (z = 2^k - 1, k in {8, 16, 32, 64, 174})
  13. shadow_8r_minus_5      (z = 8^r - 5, r in {4, 8, 16})
  14. cantor_3m_minus_1      (z = 3^m - 1, m in {10, 20, 40, 80})
  15. open_interior_min      (Open_879->911, Open_1071->1079)
  16. unbalanced_e306        (O=306, L=485, 22-step run of 1s + high-entropy tail)
  17. neg_3n1_z_minus5       (negative 3n+1 cycles z in {-5, -17}; kills x+1 shift cheats)
  18. unaligned_10e12_3n1    (10 unaligned 10^12 odd 3n+1 starts; kills small-N/horizon illusions)
  19. non_collatz_3n5_z19    (3n+5 cycles z in {19, 23}; kills d>0 blind spots)
  20. scale_10e100_3n1       (5 odd 333-bit 3n+1 starts near 10^100; kills LSB wave collapse)

Plugin contract (pure stdlib, zero floats):
  - Cycle mode:  `check_cycle(world: dict) -> tuple[bool, str]`
                 Returns (True, detail) if candidate REJECTS/BREAKS the non-3n+1 world.
                 Trivial 3n+1 cycle `3n+1_1` (`1 -> 2 -> 1`) is checked as sanity (must NOT be rejected!).
  - Orbit mode:  `check_orbit(seed: dict) -> tuple[bool, str]`
                 Returns (True, detail) if candidate's claimed invariant/bound HOLDS on `seed`.
                 Guillotine checks: MUST hold on `must_hold` (3n+1 climbs/shadows) and
                 MUST break on at least one `must_break` (3n-1 cycles / 5n+1 escape)!
  - Auto mode:   Runs whichever hook(s) the plugin exposes.

Usage:
  python3 -B math_harness/track_b/guillotine.py --list
  python3 -B math_harness/track_b/guillotine.py --self-test
  python3 -B math_harness/track_b/guillotine.py --eval-script path/to/cand.py [--mode auto|cycle|orbit] [--json]
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import sys
import tempfile
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from math_harness.controls.worlds import build_all_controls, word_stats


def _shortcut_word_from_odd(start: int, odd_steps: int, mult: int = 3, d: int = 1) -> tuple[str, int, int]:
    """Trace `odd_steps` Syracuse odd-to-odd steps as a shortcut parity word."""
    assert start > 0 and start % 2 == 1
    x = start
    bits: list[str] = []
    min_odd = x
    for _ in range(odd_steps):
        num = mult * x + d
        assert num > 0 and num % 2 == 0
        e = 0
        while num % 2 == 0:
            num //= 2
            e += 1
        bits.append("1" + "0" * (e - 1))
        x = num
        if x < min_odd:
            min_odd = x
    return "".join(bits), x, min_odd


def _build_unbalanced_e306() -> dict[str, object]:
    """Deterministic unbalanced high-entropy convergent word with O=306, L=485."""
    O_tot, L_tot = 306, 485
    lead_ones = 22
    # 22 odd steps each with gap 1 ("1"), leaving 284 odd steps and 463 halvings
    gaps = [1] * lead_ones
    rem_o = O_tot - lead_ones
    rem_l = L_tot - lead_ones
    # Deterministic mix of gaps {1, 2, 3} with extra halvings summing to rem_l - rem_o = 179
    extra = rem_l - rem_o  # 179
    tail = [1] * rem_o
    idx = 0
    step = 7
    while extra > 0:
        if extra >= 2 and (idx % 5 == 0):
            tail[idx] += 2
            extra -= 2
        else:
            tail[idx] += 1
            extra -= 1
        idx = (idx + step) % rem_o
        if tail[idx] >= 5:
            idx = (idx + 1) % rem_o
    gaps.extend(tail)
    word = "".join("1" + "0" * (g - 1) for g in gaps)
    L, O, D, B = word_stats(word, mult=3)
    assert L == L_tot and O == O_tot and D > 0 and B % D != 0
    return {
        "name": "unbalanced_e306",
        "kind": "open_high_entropy_convergent",
        "mult": 3,
        "d": 1,
        "start": 0,
        "L": L,
        "O": O,
        "D": D,
        "B": B,
        "B_mod_absD": B % D,
        "word": word,
        "length_seq": L,
        "collatz_3n1_divides": False,
        "description": "Unbalanced convergent word O=306, L=485 with 22-step run of 1s + deterministic tail.",
    }


def _build_open_interior_controls() -> list[dict[str, object]]:
    w879, end879, min879 = _shortcut_word_from_odd(879, 41, mult=3, d=1)
    assert end879 == 911 and min879 == 91 and len(w879) == 65
    L1, O1, D1, B1 = word_stats(w879, mult=3)
    assert D1 > 0 and B1 % D1 != 0

    w1071, end1071, min1071 = _shortcut_word_from_odd(1071, 46, mult=3, d=1)
    assert end1071 == 1079 and min1071 == 47 and len(w1071) == 73
    L2, O2, D2, B2 = word_stats(w1071, mult=3)
    assert D2 > 0 and B2 % D2 != 0

    return [
        {
            "name": "Open_879->911",
            "kind": "open_interior_min",
            "mult": 3,
            "d": 1,
            "start": 879,
            "end": end879,
            "min_odd": min879,
            "L": L1,
            "O": O1,
            "D": D1,
            "B": B1,
            "B_mod_absD": B1 % D1,
            "word": w879,
            "length_seq": L1,
            "collatz_3n1_divides": False,
            "description": "Open 3n+1 segment 879->...->91->...->911 (O=41, L=65, interior min 91).",
        },
        {
            "name": "Open_1071->1079",
            "kind": "open_interior_min",
            "mult": 3,
            "d": 1,
            "start": 1071,
            "end": end1071,
            "min_odd": min1071,
            "L": L2,
            "O": O2,
            "D": D2,
            "B": B2,
            "B_mod_absD": B2 % D2,
            "word": w1071,
            "length_seq": L2,
            "collatz_3n1_divides": False,
            "description": "Open 3n+1 segment 1071->...->47->...->1079 (O=46, L=73, interior min 47).",
        },
    ]


def build_guillotine_worlds() -> dict[str, object]:
    """Build the full 16-world hostile litmus suite (11 legacy + 5 v7-v9 killer worlds)."""
    base = build_all_controls()

    trivial_word = "10"
    Lt, Ot, Dt, Bt = word_stats(trivial_word, mult=3)
    assert Dt == 1 and Bt == 1
    trivial = {
        "name": "3n+1_1",
        "kind": "trivial_3n1_sanity",
        "mult": 3,
        "d": 1,
        "start": 1,
        "L": Lt,
        "O": Ot,
        "D": Dt,
        "B": Bt,
        "B_mod_absD": 0,
        "word": trivial_word,
        "length_seq": 2,
        "collatz_3n1_divides": True,
        "description": "Sanity control: genuine 3n+1 trivial cycle 1 -> 2 -> 1 (must NOT be rejected).",
    }

    open_ctrls = _build_open_interior_controls()
    e306 = _build_unbalanced_e306()

    cycle_worlds = list(base["cycles"]) + open_ctrls + [e306]

    orbit_seeds: list[dict[str, object]] = [
        # MUST BREAK on negative-sign cycles & 5n+1 escape (must return False for an honest 3n+1 positivity claim)
        {"name": "3n-1_z1", "role": "must_break", "kind": "minus_cycle", "mult": 3, "d": -1, "z": 1, "steps": 60},
        {"name": "3n-1_z5", "role": "must_break", "kind": "minus_cycle", "mult": 3, "d": -1, "z": 5, "steps": 60},
        {"name": "3n-1_z17", "role": "must_break", "kind": "minus_cycle", "mult": 3, "d": -1, "z": 17, "steps": 60},
        {"name": "5n+1_z7", "role": "must_break", "kind": "escape_5n1", "mult": 5, "d": 1, "z": 7, "steps": 120},
        # MUST HOLD on genuine 3n+1 seeds, long 1-trains, -5 shadows, Cantor 3^m-1, and open climbs
        {"name": "3n+1_z27", "role": "must_hold", "kind": "climb_3n1", "mult": 3, "d": 1, "z": 27, "steps": 120},
        {"name": "3n+1_z703", "role": "must_hold", "kind": "climb_3n1", "mult": 3, "d": 1, "z": 703, "steps": 160},
        {
            "name": "pure_ones_2k_minus_1",
            "role": "must_hold",
            "kind": "pure_ones_2k_minus_1",
            "mult": 3,
            "d": 1,
            "z": (1 << 64) - 1,
            "family_zs": [(1 << k) - 1 for k in (8, 16, 32, 64, 174)],
            "steps": 160,
        },
        {
            "name": "shadow_8r_minus_5",
            "role": "must_hold",
            "kind": "shadow_8r_minus_5",
            "mult": 3,
            "d": 1,
            "z": (8 ** 16) - 5,
            "family_zs": [(8 ** r) - 5 for r in (4, 8, 16)],
            "steps": 100,
        },
        {
            "name": "cantor_3m_minus_1",
            "role": "must_hold",
            "kind": "cantor_3m_minus_1",
            "mult": 3,
            "d": 1,
            "z": (3 ** 40) - 1,
            "family_zs": [(3 ** m) - 1 for m in (10, 20, 40, 80)],
            "steps": 120,
        },
        {
            "name": "open_879",
            "role": "must_hold",
            "kind": "open_interior_min",
            "mult": 3,
            "d": 1,
            "z": 879,
            "steps": 65,
        },
        # v11 post-mortem killer gates (F1 lessons): reject negative 3n+1 cycles & hold unaligned 10^12 starts
        {
            "name": "neg_3n1_z_minus5",
            "role": "must_break",
            "kind": "neg_3n1_cycle",
            "mult": 3,
            "d": 1,
            "z": -5,
            "family_zs": [-5, -17],
            "steps": 60,
        },
        {
            "name": "unaligned_10e12_3n1",
            "role": "must_hold",
            "kind": "unaligned_large_3n1",
            "mult": 3,
            "d": 1,
            "z": 1000000000293,
            "family_zs": [
                1000000000293,
                1000000246763,
                1000000529825,
                1000000311263,
                1000000792837,
                1000000443379,
                1000000673289,
                1000000173351,
                1000000224685,
                1000000918447,
            ],
            "steps": 100,
        },
        # v12 post-mortem killer gates (G2b lessons): reject 3n+5 cycles & hold 10^100 333-bit starts
        {
            "name": "non_collatz_3n5_z19",
            "role": "must_break",
            "kind": "non_collatz_unit_d_cycle",
            "mult": 3,
            "d": 5,
            "z": 19,
            "family_zs": [19, 23],
            "steps": 60,
        },
        {
            "name": "scale_10e100_3n1",
            "role": "must_hold",
            "kind": "scale_332bit_3n1",
            "mult": 3,
            "d": 1,
            "z": 10**100 + 3141592653589793238462643383279502884197169399375105820974944592307816406286208998628034825342117067,
            "family_zs": [
                10**100 + 3141592653589793238462643383279502884197169399375105820974944592307816406286208998628034825342117067,
                10**100 + 2718281828459045235360287471352662497757247093699959574966967627724076630353547594571382178525166427,
                10**100 + 1618033988749894848204586834365638117720309179805762862135448622705260462818902449707207204189391137,
                10**100 + 1414213562373095048801688724209698078569671875376948073176679737990732478462107038850387534327641573,
                10**100 + 1732050807568877293527446341505872366942805253810380628055806979451933016908800037081146186757248575,
            ],
            "steps": 100,
        },
    ]

    return {
        "trivial_sanity": trivial,
        "cycles": cycle_worlds,  # 9 legacy + 2 open_interior_min + 1 unbalanced_e306 = 12 cycle/word worlds
        "planted_5": base["planted_5"],
        "escape_5n1": base["escape_5n1"],
        "orbit_seeds": orbit_seeds,
        "total_worlds": 20,
    }


def load_plugin(script_path: Path):
    spec = importlib.util.spec_from_file_location("track_b_candidate", str(script_path))
    if spec is None or spec.loader is None:
        raise ImportError(f"Cannot load candidate script: {script_path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def evaluate_guillotine(script_path: Path, mode: str = "auto") -> dict[str, object]:
    mod = load_plugin(script_path)
    worlds = build_guillotine_worlds()
    has_cycle = callable(getattr(mod, "check_cycle", None))
    has_orbit = callable(getattr(mod, "check_orbit", None))
    if mode == "cycle" and not has_cycle:
        raise AttributeError(f"{script_path} missing check_cycle(world)")
    if mode == "orbit" and not has_orbit:
        raise AttributeError(f"{script_path} missing check_orbit(seed)")
    if mode == "auto" and not (has_cycle or has_orbit):
        raise AttributeError(f"{script_path} must define check_cycle and/or check_orbit")

    run_cycle = (mode in ("cycle", "auto")) and has_cycle
    run_orbit = (mode in ("orbit", "auto")) and has_orbit

    cycle_rows: list[dict[str, str]] = []
    orbit_rows: list[dict[str, str]] = []
    failures: list[dict[str, str]] = []

    if run_cycle:
        fn = mod.check_cycle
        # Sanity: trivial 3n+1 cycle MUST NOT be rejected
        tr = worlds["trivial_sanity"]
        try:
            rejects_trivial, detail = fn(dict(tr))
            sv = "FAIL_FALSE_POS" if bool(rejects_trivial) else "PASS"
        except Exception as exc:
            sv = "ERROR"
            detail = f"{type(exc).__name__}: {exc}"
        cycle_rows.append({"control": tr["name"], "kind": tr["kind"], "verdict": sv, "detail": str(detail)})
        if sv != "PASS":
            failures.append(cycle_rows[-1])

        for w in worlds["cycles"]:
            try:
                breaks, detail = fn(dict(w))
                v = "BREAKS" if bool(breaks) else "BLIND"
            except Exception as exc:
                v = "ERROR"
                detail = f"{type(exc).__name__}: {exc}"
            row = {"control": w["name"], "kind": w["kind"], "verdict": v, "detail": str(detail)}
            cycle_rows.append(row)
            if v != "BREAKS":
                failures.append(row)

    if run_orbit:
        fn = mod.check_orbit
        for s in worlds["orbit_seeds"]:
            try:
                holds, detail = fn(dict(s))
                holds_b = bool(holds)
                if s["role"] == "must_hold":
                    v = "PASS_HOLD" if holds_b else "FAIL_HOLD"
                else:
                    v = "PASS_BREAK" if not holds_b else "FAIL_BLIND"
            except Exception as exc:
                v = "ERROR"
                detail = f"{type(exc).__name__}: {exc}"
            row = {"control": s["name"], "role": s["role"], "kind": s["kind"], "verdict": v, "detail": str(detail)}
            orbit_rows.append(row)
            if v.startswith("FAIL") or v == "ERROR":
                failures.append(row)

    verdict = "SURVIVES_TO_STAGE3" if not failures else "KILL"
    return {
        "script": str(script_path),
        "mode": mode,
        "verdict": verdict,
        "cycle_results": cycle_rows,
        "orbit_results": orbit_rows,
        "failures": failures,
    }


def cmd_list() -> int:
    w = build_guillotine_worlds()
    print(f"=== Track B 20-World Hostile Litmus Guillotine (legacy=11 + v7-v9=5 + v11=2 + v12=2) ===")
    print(f"  [sanity] {w['trivial_sanity']['name']:18s} L={w['trivial_sanity']['L']} O={w['trivial_sanity']['O']}")
    for c in w["cycles"]:
        print(f"  [cycle ] {c['name']:18s} [{c['kind']:28s}] L={c['L']:3d} O={c['O']:3d} D_bits={abs(c['D']).bit_length():3d}")
    for s in w["orbit_seeds"]:
        print(f"  [orbit ] {s['name']:20s} role={s['role']:10s} z_bits={abs(s['z']).bit_length():3d} ({s['kind']})")
    return 0


def cmd_self_test() -> int:
    w = build_guillotine_worlds()
    assert len(w["cycles"]) == 12
    assert len(w["orbit_seeds"]) == 14
    assert w["total_worlds"] == 20
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp)
        # 1) Slope-only toy MUST get KILL
        toy = p / "toy.py"
        toy.write_text(
            "def check_cycle(w):\n"
            "    return ((1 << w['L']) <= 3 ** w['O']), 'slope-only'\n",
            encoding="utf-8",
        )
        r_toy = evaluate_guillotine(toy, mode="cycle")
        assert r_toy["verdict"] == "KILL", r_toy

        # 2) Exact divisibility MUST get SURVIVES_TO_STAGE3 in cycle mode
        exact = p / "exact.py"
        exact.write_text(
            "def check_cycle(w):\n"
            "    ok = (w['mult']==3 and w['d']==1 and w['D']>0 and w['B'] % w['D'] == 0)\n"
            "    return (not ok), f'div={ok}'\n",
            encoding="utf-8",
        )
        r_exact = evaluate_guillotine(exact, mode="cycle")
        assert r_exact["verdict"] == "SURVIVES_TO_STAGE3", r_exact

        # 3) Orbit mode: toy that passes on 3n-1 MUST get KILL; sign-only WITHOUT z>0 MUST get KILL on neg_3n1_z_minus5
        otoy = p / "otoy.py"
        otoy.write_text("def check_orbit(s):\n    return True, 'always-true'\n", encoding="utf-8")
        assert evaluate_guillotine(otoy, mode="orbit")["verdict"] == "KILL"

        osign_only = p / "osign_only.py"
        osign_only.write_text(
            "def check_orbit(s):\n"
            "    return (s['mult'] == 3 and s['d'] == 1), 'sign-only-must-fail-neg'\n",
            encoding="utf-8",
        )
        r_sign = evaluate_guillotine(osign_only, mode="orbit")
        assert r_sign["verdict"] == "KILL", r_sign
        assert any(f["control"] == "neg_3n1_z_minus5" for f in r_sign["failures"]), r_sign

        od_pos = p / "od_pos.py"
        od_pos.write_text(
            "def check_orbit(s):\n"
            "    return (s['mult'] == 3 and s['d'] > 0 and s['z'] > 0), 'd-gt-0-must-fail-3n5'\n",
            encoding="utf-8",
        )
        r_dpos = evaluate_guillotine(od_pos, mode="orbit")
        assert r_dpos["verdict"] == "KILL", r_dpos
        assert any(f["control"] == "non_collatz_3n5_z19" for f in r_dpos["failures"]), r_dpos

        ogood = p / "ogood.py"
        ogood.write_text(
            "def check_orbit(s):\n"
            "    return (s['mult'] == 3 and s['d'] == 1 and s['z'] > 0), 'sign-and-pos-selftest'\n",
            encoding="utf-8",
        )
        assert evaluate_guillotine(ogood, mode="orbit")["verdict"] == "SURVIVES_TO_STAGE3"

    print("[PASS] guillotine.py self-test: 20 worlds built, neg_3n1_z_minus5 kills sign-only, non_collatz_3n5_z19 kills d>0, sanity SURVIVES verified.")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Track B 20-world hostile litmus guillotine")
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--eval-script", type=Path)
    parser.add_argument("--mode", choices=["auto", "cycle", "orbit"], default="auto")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()

    if args.list:
        return cmd_list()
    if args.self_test:
        return cmd_self_test()
    if args.eval_script:
        res = evaluate_guillotine(args.eval_script, mode=args.mode)
        if args.json:
            print(json.dumps(res, indent=2))
        else:
            print(f"=== Guillotine Verdict: {res['verdict']} ({res['script']}) ===")
            for r in res["cycle_results"]:
                print(f"  [cycle {r['verdict']:14s}] {r['control']:18s} {r['detail']}")
            for r in res["orbit_results"]:
                print(f"  [orbit {r['verdict']:14s}] {r['control']:20s} ({r['role']}) {r['detail']}")
            if res["failures"]:
                print(f"Failures ({len(res['failures'])}): " + ", ".join(f["control"] for f in res["failures"]))
        return 0
    parser.print_help()
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
