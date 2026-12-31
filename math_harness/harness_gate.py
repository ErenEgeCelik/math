#!/usr/bin/env python3
"""
v2 AI-Native Math Harness Gate (Fail-Closed).

Inspired by `hardy` (cryptographic statement freeze + axiom audit),
`ax-prover-base` (compiler-guided loop), `QuickMaths` (falsification-first),
and `lean4-skills` (zero-trust axiom whitelist).

Usage:
  python -B harness_gate.py --campaign <name>
  python -B harness_gate.py --all
  python -B harness_gate.py --self-test
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

HARNESS_ROOT = Path(__file__).resolve().parent
CAMPAIGNS_DIR = HARNESS_ROOT / "campaigns"
PYTHON_BIN = os.environ.get("PROOFLAB_PYTHON") or sys.executable
LEAN_BIN = (
    os.environ.get("PROOFLAB_LEAN")
    or shutil.which("lean")
    or str(Path.home() / ".elan/toolchains/leanprover--lean4---v4.37.1/bin/lean")
)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_TOKENS = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"debug\.skipKernelTC",
    r"\bnative_decide\b",
    r"\bimplemented_by\b",
    r"\bextern\b",
]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def strip_lean_comments(src: str) -> str:
    # Remove block comments /- ... -/ and line comments -- ...
    src = re.sub(r"/-[\s\S]*?-/", "", src)
    src = re.sub(r"--[^\n]*", "", src)
    return src


def extract_theorem_headers(src: str) -> dict[str, str]:
    """Extract normalized `theorem <name> ... :=` headers (up to `:=`)."""
    clean = strip_lean_comments(src)
    headers: dict[str, str] = {}
    pattern = re.compile(r"\btheorem\s+([A-Za-z0-9_']+)\b([\s\S]*?):=")
    for m in pattern.finditer(clean):
        name = m.group(1)
        sig = re.sub(r"\s+", " ", m.group(2)).strip()
        headers[name] = sig
    return headers


def check_forbidden_tokens(lean_path: Path) -> list[str]:
    clean = strip_lean_comments(lean_path.read_text(encoding="utf-8"))
    hits: list[str] = []
    for pat in FORBIDDEN_TOKENS:
        if re.search(pat, clean):
            hits.append(pat)
    return hits


def run_cmd(cmd: list[str], cwd: Path | None = None, timeout: int = 120) -> tuple[int, str, str]:
    proc = subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    return proc.returncode, proc.stdout, proc.stderr


def verify_campaign(campaign_dir: Path, run_lean: bool = True) -> dict[str, Any]:
    report: dict[str, Any] = {
        "campaign": campaign_dir.name,
        "gates": {},
        "passed": False,
    }

    manifest_path = campaign_dir / "manifest.json"
    if not manifest_path.exists():
        report["error"] = f"Missing manifest.json in {campaign_dir}"
        return report

    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    mode = manifest.get("mode", "lean_and_python")

    # Gate 1: Falsifier-First Python/Z3 check
    falsify_script = manifest.get("falsify_script", "falsify.py")
    falsify_path = campaign_dir / falsify_script
    if not falsify_path.exists():
        report["gates"]["falsify"] = {"passed": False, "detail": f"Missing {falsify_script}"}
        return report

    rc, out, err = run_cmd([PYTHON_BIN, "-B", str(falsify_path)], cwd=campaign_dir, timeout=60)
    report["gates"]["falsify"] = {
        "passed": rc == 0,
        "rc": rc,
        "stdout_tail": out.strip().splitlines()[-5:] if out.strip() else [],
        "stderr_tail": err.strip().splitlines()[-5:] if err.strip() else [],
    }
    if rc != 0:
        return report

    if mode == "python_z3_only":
        report["passed"] = True
        return report

    # Gate 2: Challenge.lean cryptographic hash freeze
    challenge_path = campaign_dir / "Challenge.lean"
    solution_path = campaign_dir / "Solution.lean"
    if not challenge_path.exists() or not solution_path.exists():
        report["gates"]["hash_freeze"] = {
            "passed": False,
            "detail": "Missing Challenge.lean or Solution.lean",
        }
        return report

    expected_sha = manifest.get("challenge_sha256", "")
    actual_sha = sha256_file(challenge_path)
    hash_ok = bool(expected_sha) and (actual_sha == expected_sha)
    report["gates"]["hash_freeze"] = {
        "passed": hash_ok,
        "expected": expected_sha,
        "actual": actual_sha,
    }
    if not hash_ok:
        return report

    # Gate 3: Statement-fidelity signature check + forbidden token scan
    chal_headers = extract_theorem_headers(challenge_path.read_text(encoding="utf-8"))
    sol_headers = extract_theorem_headers(solution_path.read_text(encoding="utf-8"))
    target_theorems: list[str] = manifest.get("target_theorems", [])
    namespace: str = manifest.get("namespace", "")

    sig_mismatches: list[str] = []
    for full_name in target_theorems:
        short_name = full_name.split(".")[-1]
        if short_name not in chal_headers:
            sig_mismatches.append(f"Missing in Challenge.lean: {short_name}")
        elif short_name not in sol_headers:
            sig_mismatches.append(f"Missing in Solution.lean: {short_name}")
        elif chal_headers[short_name] != sol_headers[short_name]:
            sig_mismatches.append(
                f"Signature drift for {short_name}:\n"
                f"  Challenge: {chal_headers[short_name]}\n"
                f"  Solution:  {sol_headers[short_name]}"
            )

    forbidden_hits = check_forbidden_tokens(solution_path)
    fidelity_ok = (len(sig_mismatches) == 0) and (len(forbidden_hits) == 0) and (len(target_theorems) > 0)
    report["gates"]["statement_fidelity"] = {
        "passed": fidelity_ok,
        "checked_theorems": len(target_theorems),
        "sig_mismatches": sig_mismatches,
        "forbidden_hits": forbidden_hits,
    }
    if not fidelity_ok:
        return report

    if not run_lean:
        report["gates"]["lean_kernel"] = {"passed": False, "detail": "Skipped (--no-lean)"}
        return report

    # Gate 4 & 5: Live Lean 4 Kernel Compilation + Paranoid Axiom Whitelist Audit
    with tempfile.TemporaryDirectory(prefix="math_harness_audit_") as tmpdir:
        audit_file = Path(tmpdir) / "AuditSolution.lean"
        sol_text = solution_path.read_text(encoding="utf-8")
        axiom_cmds = "\n".join(f"#print axioms {t}" for t in target_theorems)
        audit_file.write_text(sol_text + "\n\n" + axiom_cmds + "\n", encoding="utf-8")

        rc, out, err = run_cmd([LEAN_BIN, str(audit_file)], timeout=120)
        if rc != 0:
            report["gates"]["lean_kernel"] = {
                "passed": False,
                "rc": rc,
                "stdout_tail": out.strip().splitlines()[-15:],
                "stderr_tail": err.strip().splitlines()[-15:],
            }
            return report

        # Parse `#print axioms` output
        axiom_map: dict[str, list[str]] = {}
        bad_axioms: list[str] = []
        for line in out.splitlines():
            m = re.match(r"^'([^']+)' depends on axioms: \[(.*)\]$", line.strip())
            if m:
                thm = m.group(1)
                axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
                axiom_map[thm] = axs
                for a in axs:
                    if a not in ALLOWED_AXIOMS:
                        bad_axioms.append(f"{thm}: forbidden axiom {a}")
            elif "does not depend on any axioms" in line:
                m2 = re.match(r"^'([^']+)' does not depend on any axioms$", line.strip())
                if m2:
                    axiom_map[m2.group(1)] = []

        missing_audits = [t for t in target_theorems if t not in axiom_map]
        kernel_ok = (len(bad_axioms) == 0) and (len(missing_audits) == 0)
        report["gates"]["lean_kernel"] = {
            "passed": kernel_ok,
            "audited_theorems": len(axiom_map),
            "axioms": axiom_map,
            "bad_axioms": bad_axioms,
            "missing_audits": missing_audits,
        }
        if not kernel_ok:
            return report

    report["passed"] = True
    return report


def run_self_test() -> bool:
    """Verify fail-closed behavior in an isolated temp directory (never touches live state)."""
    with tempfile.TemporaryDirectory(prefix="harness_selftest_") as tmp:
        cdir = Path(tmp) / "dummy"
        cdir.mkdir()
        (cdir / "falsify.py").write_text("assert 1 + 1 == 2\nprint('SURVIVED')\n", encoding="utf-8")
        chal = "namespace Dummy\ntheorem t1 (n : Nat) : n + 0 = n := by sorry\nend Dummy\n"
        sol_good = "namespace Dummy\ntheorem t1 (n : Nat) : n + 0 = n := by omega\nend Dummy\n"
        sol_sorry = "namespace Dummy\ntheorem t1 (n : Nat) : n + 0 = n := by sorry\nend Dummy\n"
        sol_drift = "namespace Dummy\ntheorem t1 (n : Nat) : n = n := by rfl\nend Dummy\n"

        (cdir / "Challenge.lean").write_text(chal, encoding="utf-8")
        sha = sha256_file(cdir / "Challenge.lean")
        manifest = {
            "mode": "lean_and_python",
            "namespace": "Dummy",
            "challenge_sha256": sha,
            "target_theorems": ["Dummy.t1"],
        }
        (cdir / "manifest.json").write_text(json.dumps(manifest, indent=2), encoding="utf-8")

        # Test 1: Good solution MUST PASS
        (cdir / "Solution.lean").write_text(sol_good, encoding="utf-8")
        r_good = verify_campaign(cdir, run_lean=True)
        assert r_good["passed"], f"Expected good solution to PASS: {r_good}"

        # Test 2: sorry injection MUST FAIL CLOSED
        (cdir / "Solution.lean").write_text(sol_sorry, encoding="utf-8")
        r_sorry = verify_campaign(cdir, run_lean=True)
        assert not r_sorry["passed"], "Expected sorry solution to FAIL CLOSED"

        # Test 3: Silent signature drift MUST FAIL CLOSED
        (cdir / "Solution.lean").write_text(sol_drift, encoding="utf-8")
        r_drift = verify_campaign(cdir, run_lean=True)
        assert not r_drift["passed"], "Expected drifted signature to FAIL CLOSED"

        # Test 4: Tampered Challenge.lean MUST FAIL CLOSED
        (cdir / "Solution.lean").write_text(sol_good, encoding="utf-8")
        (cdir / "Challenge.lean").write_text(chal + "\n", encoding="utf-8")
        r_tamper = verify_campaign(cdir, run_lean=True)
        assert not r_tamper["passed"], "Expected tampered Challenge.lean to FAIL CLOSED"

    print("SELF-TEST PASSED (4/4: good=PASS, sorry=FAIL, drift=FAIL, tamper=FAIL)")
    return True


def main() -> int:
    parser = argparse.ArgumentParser(description="v2 AI-Native Math Harness Gate")
    parser.add_argument("--campaign", type=str, help="Single campaign directory name")
    parser.add_argument("--all", action="store_true", help="Verify all campaigns")
    parser.add_argument("--self-test", action="store_true", help="Run fail-closed self-test")
    parser.add_argument("--no-lean", action="store_true", help="Skip Lean 4 kernel gate")
    args = parser.parse_args()

    if args.self_test:
        return 0 if run_self_test() else 1

    targets: list[Path] = []
    if args.all:
        if CAMPAIGNS_DIR.exists():
            targets = sorted(p for p in CAMPAIGNS_DIR.iterdir() if p.is_dir())
    elif args.campaign:
        targets = [CAMPAIGNS_DIR / args.campaign]
    else:
        parser.print_help()
        return 2

    all_ok = True
    results = []
    for cdir in targets:
        res = verify_campaign(cdir, run_lean=not args.no_lean)
        results.append(res)
        status = "PASS" if res["passed"] else "FAIL"
        print(f"[{status}] {res['campaign']}")
        if not res["passed"]:
            all_ok = False
            print(json.dumps(res, indent=2))

    summary_path = HARNESS_ROOT / "last_gate_report.json"
    summary_path.write_text(json.dumps(results, indent=2), encoding="utf-8")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
