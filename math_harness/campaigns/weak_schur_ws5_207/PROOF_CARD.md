# Proof Card — `weak_schur_ws5_207`

> Standardized 30-second external-verification card for Campaign #39 (Weak Schur `WS(5) ≥ 207`).

## 1. External Target & Source
- **External Problem / Open Question:** Weak Schur numbers `WS(k)` (OEIS A072842): the largest `N` such that `{1, ..., N}` admits a `k`-coloring with no monochromatic distinct triple `1 ≤ x < y, x + y ≤ N`. Known exact values are `WS(3) = 23` and `WS(4) = 66`; for `k = 5`, `arXiv:2611.22032` (*FunSearch and Structured SAT Search for Weak Schur Partitions*, Vicenzi et al., Nov 2026) established `WS(5) ≥ 207` (improving on `WS(5) ≥ 196`, Eliahou et al. 2012).
- **What Is Closed (exact scope):**
  1. Formal Lean 4.37.1 pure-kernel (`import Init` only, zero `native_decide`) lower bounds `WS(3) ≥ 23` (121 triples) and `WS(4) ≥ 66` (1,056 triples).
  2. Formal Lean 4.37.1 pure-kernel verification of two distinct `WS(5) ≥ 207` 5-colorings (10,609 triples each): `basinA` (from `best_ws5_207.txt`, color counts `[49, 42, 56, 23, 37]`, sorted `[23, 37, 42, 49, 56]`) and `basinB` (from `census_207_pin1_sb0.txt`, color counts `[43, 27, 41, 50, 46]`, sorted `[27, 41, 43, 46, 50]`).
  3. Formal non-isomorphism between `basinA` and `basinB`: both color-class-size multiset separation (`colorCount basinA 207 3 = 23` vs `∀ col < 5, colorCount basinB 207 col ≠ 23`) and non-existence of any color map `σ : Nat → Nat` satisfying `∀ x ∈ 1..207, σ (basinA x) = basinB x`.
- **Kernel Verification Method:** Each coloring is packed into `k` `Nat` bitmasks (`maskOfColorAcc`) proven sound via `Nat.testBit` lemmas (`table_valid_of_checks`), reducing all `10,609` triple checks per 207-coloring to `5 × 103 = 515` GMP bitwise-AND shifts evaluated in pure kernel `rfl` (`~0.32 s` total compile time, zero `native_decide`).

## 2. Verified Formal Targets (Pure Core Lean 4.37.1)
| Theorem | Exact Statement Summary | Axioms (`#print axioms`) |
|---|---|---|
| `WeakSchurWS5.weak_schur_3_ge_23` | `∃ c, IsWeakSchurValid 3 23 c` | `propext, Classical.choice, Quot.sound` |
| `WeakSchurWS5.weak_schur_4_ge_66` | `∃ c, IsWeakSchurValid 4 66 c` | `propext, Classical.choice, Quot.sound` |
| `WeakSchurWS5.weak_schur_5_ge_207_basinA` | `IsWeakSchurValid 5 207 basinA` | `propext, Classical.choice, Quot.sound` |
| `WeakSchurWS5.weak_schur_5_ge_207_basinB` | `IsWeakSchurValid 5 207 basinB` | `propext, Classical.choice, Quot.sound` |
| `WeakSchurWS5.ws5_207_basins_non_isomorphic` | `colorCount basinA 207 3 = 23 ∧ (∀ col < 5, colorCount basinB 207 col ≠ 23) ∧ ¬ ∃ σ, ∀ x ∈ 1..207, σ (basinA x) = basinB x` | `propext, Classical.choice, Quot.sound` |

- **Challenge SHA-256:** `e944ddcd4a1504f611bd8a87b9cd9b62b0539059bec1ab7b63a812ecba161809`
- **Forbidden tokens:** `0` (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `debug.skipKernelTC`, `Mathlib`)

## 3. 30-Second One-Command Reproduction
```sh
python3 -B math_harness/harness_gate.py --campaign weak_schur_ws5_207
```

## 4. Controls & Falsifier Status
- **Zero-float exact falsifier:** [falsify.py](falsify.py) (exit `0`): verifies exact table equality across `Challenge.lean`, `Solution.lean`, and source witness files; exhaustively checks all `121`, `1,056`, and `2 × 10,609` distinct triples; checks bitmask agreement; verifies 8 injected 1-conflict negative-control mutations fail both exhaustive and bitmask checkers; checks all `5! = 120` color permutations fail; and confirms monochromatic doubling pairs `x + x = 2x` exist (Weak vs. strong Schur distinction).

## 5. Honest Scope Bounds
- **1-Sentence Referee Critique:** This campaign formally verifies the constructive lower bounds `WS(3) ≥ 23`, `WS(4) ≥ 66`, and two non-isomorphic `WS(5) ≥ 207` witnesses in pure Lean 4.37.1 kernel logic without `native_decide`, matching the published `WS(5) ≥ 207` record while remaining silent on upper bounds (`WS(5) = 207` vs. `WS(5) ≥ 208`).
- **Not excluded:** Existence of a valid 5-coloring of `{1, ..., 208}` (or larger), or a complete SAT/UNSAT refutation proving `WS(5) = 207`, and upper bounds `WS(3) ≤ 23` / `WS(4) ≤ 66`.
