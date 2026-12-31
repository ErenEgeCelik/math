# Proof Card — `collatz_density1_collatz_bridge`

> Standardized 30-second external-verification card for Track A (Portfolio / External-Target) Campaign #37.

## 1. External Target & Source
- **External Problem / Open Question:**
  - `https://github.com/AxiomMath/CollatzPositiveDensity` (`HEAD = c2e1f71`, formalizing Kenny Lau, *Explicit positive lower density for the Collatz Conjecture*, `https://hexagonmath.org/2610.00249`, `Seed/RepunitResidues.lean`, `Maps/SyrPeriodicFiber.lean`, `Maps/DistinctSources.lean`, `Seed/GoodSeedExists.lean`, `Terminal/Charge.lean`, and Theorem 1.3).
  - `anotb/collatz-density` (`Level/Descent/Results.lean`: fixed-cutoff density-1 reduction to full Collatz convergence).
- **What Is Closed (exact scope):**
  1. **Algebraic & combinatorial backbone (pure `import Init`, zero Mathlib):** Proves the 3-adic Lifting-the-Exponent bound `3^(q+1) ∤ 4^c - 1` for `0 < c < 3^q`, surjectivity of `(4^v c - 1)/3` mod `3^q` for `c ≡ 1 (mod 3)`, fiber uniqueness of periodic points under any deterministic map `f : Nat → Nat`, existence of odd positive non-periodic Syracuse preimage seeds `M` with `3M + 1 = 2^e t ≥ 2^(2a) t` in every residue class mod `3^q` (for `t > 0`, `3 ∤ t`, `a ≥ 1`), injectivity of admissible inverse-Syracuse word-to-source maps from non-periodic odd roots `R`, and the cleared-denominator integer source charging inequality `X · ∑ 3^{|w|} 2^{E - A(w)} ≤ R · 2^E · |W|`.
  2. **Density-1-implies-Collatz bridge & `3n - 1` refutation:** Using pure `List Nat` (`Nodup`) integer definitions of `PosLowerDensity` and `ZeroDensity`, proves that positive lower density on all non-multiple-of-3 targets `t` combined with `hBelow` (`0 < y < M → Reaches collatz 1 y`) and `ZeroDensity` failure to reach below `M` implies `∀ x > 0, Reaches collatz 1 x`; conversely, proves pairwise disjointness of the `collatzMinus` basins of `1`, `5`, and `17` (via finite cycle closures of lengths `2`, `5`, and `18`) and deduces that the analogous positive-density cone hypothesis for `3n - 1` refutes `ZeroDensity` failure to reach `1`.
- **Gate Category:** `(a) Open literature sub-problem` + `(b) End-to-end real external repo improvement` (pure-`Init` zero-Mathlib kernel reconstruction) + `(c) Nontrivial intermediate theorem`

## 2. Verified Formal Targets (Pure Core Lean 4.37.1)
| Theorem | Exact Statement Summary | Axioms (`#print axioms`) |
|---|---|---|
| `CollatzDensity1Bridge.three_pow_succ_not_dvd_four_pow_sub_one` | `0 < c → c < 3^q → ¬ (3^(q+1) ∣ 4^c - 1)` | `propext, Classical.choice` |
| `CollatzDensity1Bridge.repunit_hits_all_mod_three_pow` | `c % 3 = 1 → ∃ v ∈ [a, a + 3^q), ((4^v c - 1)/3) % 3^q = r % 3^q` | `propext, Classical.choice, Quot.sound` |
| `CollatzDensity1Bridge.isPeriodic_eq_of_image_eq` | Periodic points `x, y` of `f : Nat → Nat` with `f x = f y` satisfy `x = y` | `propext` |
| `CollatzDensity1Bridge.exists_nonperiodic_seed_mod_three_pow` | For `t > 0`, `3 ∤ t`, `a ≥ 1`, `∃ M e` odd positive non-`syr`-periodic with `3M+1 = 2^e t ≥ 2^(2a) t` and `M ≡ r (mod 3^q)` | `propext, Classical.choice, Quot.sound` |
| `CollatzDensity1Bridge.distinct_admissible_words_distinct_sources` | For odd `R > 0` with `¬ IsPeriodic syr R`, `AdmissibleFrom R u x` and `AdmissibleFrom R v x` imply `u = v` | `propext, Classical.choice` |
| `CollatzDensity1Bridge.admissible_distinct_words_distinct_endpoints` | Distinct admissible words `u ≠ v` from non-periodic odd `R > 0` yield distinct endpoints `x ≠ y` | `propext, Classical.choice` |
| `CollatzDensity1Bridge.exact_source_charge_bound` | `X · sumNat (W.map (fun w => 3^|w| · 2^(E - valSum w))) ≤ R · 2^E · W.length` when each `w ∈ W` has `valSum w ≤ E` and endpoint `x ≥ X` | `propext, Classical.choice, Quot.sound` |
| `CollatzDensity1Bridge.posLowerDensity_not_zeroDensity` | `PosLowerDensity S → (∀ n, S n → E n) → ¬ ZeroDensity E` | `propext` |
| `CollatzDensity1Bridge.density1_below_M_implies_collatz` | Positive-density cone for `3 ∤ t` + `hBelow` on `(0, M)` + `ZeroDensity` non-descent below `M` implies `∀ x > 0, Reaches collatz 1 x` | `propext, Classical.choice, Quot.sound` |
| `CollatzDensity1Bridge.collatzMinus_three_basins_disjoint` | For every `n : Nat`, the `collatzMinus` basins of `1`, `5`, and `17` are pairwise disjoint | `propext, Classical.choice, Quot.sound` |
| `CollatzDensity1Bridge.collatzMinus_not_density1_reaches_one` | Positive-density cone for `collatzMinus` (`3 ∤ t`) refutes `ZeroDensity (fun n => 0 < n ∧ ¬ Reaches collatzMinus 1 n)` | `propext, Classical.choice, Quot.sound` |

- **Challenge SHA-256:** `8c35c3e5bdd864c7e56ab7600e3e80c3d865b68413c80e3d08f6f03c8b2c704f` (frozen before prover starts)
- **Forbidden tokens:** `0` (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `debug.skipKernelTC`, `Mathlib`)

## 3. 30-Second One-Command Reproduction
```sh
python3 -B math_harness/harness_gate.py --campaign collatz_density1_collatz_bridge
```
(Optionally set `PROOFLAB_LEAN=/path/to/lean` and `PROOFLAB_PYTHON=/path/to/python` if `lean` is not on `PATH`.)

## 4. Controls & Litmus Status
- **Failure-world controls (`run_controls.py`):** `n.a.` (algebraic/combinatorial density-bridge campaign with explicit `3n - 1` obstruction proved in-file)
- **`3n - 1` litmus test:** **Split explicitly by theorem class:**
  - **Theorems 1–8 (`BLIND`):** Repunit LTE, mod-`3^q` surjectivity, periodic-fiber uniqueness, non-periodic seed existence, inverse-tree injectivity, integer source charging, and density exclusion are sign-blind (`+1 ↔ -1`, up to replacing `(2^a R - 1)/3` by `(2^a R + 1)/3` and a constant factor on the charging inequality).
  - **Theorem 9 (`CONDITIONAL`):** Reduces full `3n + 1` convergence to three hypotheses (`hPosCone`, `hBelow`, `hDens1`).
  - **Theorems 10–11 (`BREAKS` / explicit refutation):** Prove pairwise disjointness of the `collatzMinus` basins of `1` (`{1, 2}`), `5` (`{5, 14, 7, 20, 10}`), and `17` (18-cycle), and prove that `hPosConeMinus` refutes `ZeroDensity` non-convergence to `1` for `3n - 1` (empirically on `1..1000`: `349` hit `1`, `306` hit `5`, `345` hit `17`).
- **Zero-float exact falsifier:** [falsify.py](falsify.py) (exit `0`; verifies all 11 statements and 6 sharpness/litmus guards including dropping `c < 3^q`, `t % 3 ≠ 0`, `¬ IsPeriodic syr R`, `OddN R`, and `hBelow`).

## 5. Honest Scope Bounds
- **1-Sentence Referee Critique:** This campaign formalizes the exact elementary number-theoretic, inverse-tree, source-charging, and density-1-to-Collatz reduction spine of the Mazur/Lau/Banthia architecture in pure `import Init` Lean 4.37.1 alongside the sharp `3n - 1` three-basin refutation, while leaving the analytic positive-lower-density cone (`hPosCone`) and exact `o(N)` fixed-cutoff descent (`hDens1`) as explicit hypotheses.
- **Not excluded:** Proving `hPosCone` (the 3-adic transfer-operator / Fourier-decay machinery of `AxiomMath/CollatzPositiveDensity`) in pure `Init`, improving fixed-cutoff descent from `1 - ε` to exact `ZeroDensity` (`o(N)`), or excluding nontrivial `3n + 1` cycles or divergent orbits unconditionally.
