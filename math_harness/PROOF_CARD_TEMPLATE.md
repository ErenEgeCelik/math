# Proof Card — `<campaign_id>`

> Standardized 30-second external-verification card for Track A (Portfolio / External-Target) campaigns.

## 1. External Target & Source
- **External Problem / Open Question:** `<exact URL, commit, Principia note ID, Palomar ID, or anotb target>`
- **What Is Closed (exact scope):** `<1–2 sentences stating the exact mathematical claim proved, with all hypotheses>`
- **Gate Category:** `(a) Open literature sub-problem` | `(b) End-to-end real external repo improvement` | `(c) Nontrivial intermediate theorem`

## 2. Verified Formal Targets (Pure Core Lean 4.37.1)
| Theorem | Exact Statement Summary | Axioms (`#print axioms`) |
|---|---|---|
| `<Namespace.thm>` | `<summary>` | `propext, Classical.choice, Quot.sound` |

- **Challenge SHA-256:** `<sha256>` (frozen before prover starts)
- **Forbidden tokens:** `0` (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `debug.skipKernelTC`, `Mathlib`)

## 3. 30-Second One-Command Reproduction
```sh
python3 -B math_harness/harness_gate.py --campaign <campaign_id>
```

## 4. Controls & Litmus Status
- **Failure-world controls (`run_controls.py`):** `<PASS / BLIND (scope note) / n.a.>`
- **`3n - 1` litmus test:** `<BREAKS (why) / BLIND (explicitly scoped as host/transport theorem, NOT global exclusion)>`
- **Zero-float exact falsifier:** `<path>` (exit `0`)

## 5. Honest Scope Bounds
- **1-Sentence Referee Critique:** `<how a skeptical referee bounds the significance of this result>`
- **Not excluded:** `<exact open cases, denominators, grammars, or unproved extensions>`
