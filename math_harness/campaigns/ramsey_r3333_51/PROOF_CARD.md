# Proof Card — `ramsey_r3333_51`

> Standardized 30-second external-verification card for Campaign #40 (`R(3,3,3,3) >= 51`).

## 1. External Target & Source
- **External Problem:** Four-color triangle-free Ramsey lower bound `R(3,3,3,3) >= 51` (Chung 1973; Exoo 1995; Codish et al. 2016: `51 <= R(3,3,3,3) <= 62`) and structural separation of two distinct triangle-free 4-colorings of `K_50`.
- **Witness Sources:**
  1. `tasks/v15_r3333_k51_sat/solutions/c2a_K49_Z7xZ7_cadical_K49.txt` (`K_49` `Z_7 x Z_7` 4-coloring)
  2. `tasks/v14_r3333_and_erdos273/chung_K50.txt` (Chung `K_50` 4-coloring)
  3. `tasks/v15_r3333_k51_sat/solutions/nonchung_twisted_K50.txt` (twisted non-Chung `K_50` 4-coloring)
- **What Is Closed (exact scope):**
  1. Existence of a triangle-free 4-coloring of `K_49` (witnessed by `k49Z7xZ7`, `0` monochromatic triangles over `18,424` triples).
  2. Triangle-free 4-coloring verification of `chungK50` on `K_50` (`0` monochromatic triangles over `19,600` triples), establishing `R(3,3,3,3) >= 51`.
  3. Triangle-free 4-coloring verification of `twistedK50` on `K_50` (`0` monochromatic triangles over `19,600` triples).
  4. Non-isomorphism of `chungK50` and `twistedK50` under every vertex bijection `pi` on `{0, ..., 49}` and every color bijection `sigma` on `{0, 1, 2, 3}`, proved via an exact per-edge same-diagonal monochromatic `C_4` invariant (every edge of `chungK50` has `>= 2` distinct same-diagonal monochromatic `C_4`s, whereas edge `(0, 27)` of `twistedK50` admits only the unique opposite diagonal `{9, 10}`).
- **Gate Category:** `(b) Formal kernel verification of constructive Ramsey lower bound` + `(c) Non-isomorphism separation of two K_50 witnesses`

## 2. Verified Formal Targets (Pure Core Lean 4.37.1)
| Theorem | Exact Statement Summary | Axioms (`#print axioms`) |
|---|---|---|
| `RamseyR3333.ramsey_3333_k49_z7x7` | `∃ c, IsTriangleFree4Coloring 49 c` | `propext` |
| `RamseyR3333.ramsey_3333_ge_51_chung` | `IsTriangleFree4Coloring 50 chungK50` | `propext` |
| `RamseyR3333.ramsey_3333_ge_51_twisted` | `IsTriangleFree4Coloring 50 twistedK50` | `propext` |
| `RamseyR3333.ramsey_k50_non_isomorphic` | `∀ π σ, ¬ IsColoringIso 50 chungK50 twistedK50 π σ` | `propext` |

- **Challenge SHA-256:** `4823dc13570c112c6d9710669d507bbd5781318c52fb51e95f749bab53591ef4`
- **Forbidden tokens:** `0` (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `debug.skipKernelTC`, `Mathlib`)
- **Kernel compilation:** Pure `import Init` kernel reduction (zero `native_decide`), all `#print axioms` lines single-line `< 80` columns (`63`–`68` cols), `0` errors, `0` warnings.

## 3. 30-Second One-Command Reproduction
```sh
python3 -B math_harness/harness_gate.py --campaign ramsey_r3333_51
```

## 4. Controls & Cross-Checks
- **Zero-float exact falsifier:** [falsify.py](falsify.py) verifies bit-for-bit agreement between all three `.txt` witness files and the packed tables in `Challenge.lean` / `Solution.lean`, independently checks all `18,424` / `19,600` triples, verifies the global monochromatic `C_4` diagonal counts `(6120, 8160)` vs `(5736, 8544)` and per-edge minimum counts (`2` vs `1`), checks all `1,225` witness pairs in `chungWitnessTable`, and runs triangle-injection and permutation-invariance controls.

## 5. Honest Scope Bounds
- **1-Sentence Referee Critique:** The campaign formally verifies `R(3,3,3,3) >= 51` in pure Lean 4.37.1 kernel via two explicitly separated non-isomorphic triangle-free 4-colorings of `K_50` (plus a `Z_7 x Z_7` `K_49` witness), while leaving the existence or non-existence of a triangle-free 4-coloring of `K_51` (and the exact value of `R(3,3,3,3) in [51, 62]`) open.
- **Not established:** Any upper bound on `R(3,3,3,3)`, any `K_51` witness or UNSAT proof, or a full enumeration of all non-isomorphic triangle-free 4-colorings of `K_50`.
