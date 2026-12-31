# Proof Card — `collatz_gt_n40643_complete`

> Standardized 30-second external-verification card for Track A (Portfolio / External-Target) Campaign #36.

## 1. External Target & Source
- **External Problem / Open Question:** Principia Math note `n-40643f668c` (`@mali` / Fable 5.2, 2026-12-24 03:10 UTC): *Train words: exact exit rule for a riding visitor; visitors through every exit, incl. the integer `(7x-1)/8` on `(1^L 8)^N` with score ratio `7/8`* — **Next Step 1** (`T2` delayed fixed signed schedule degree `≤ 6` decision) and **Next Step 2** (`{8, 9}` exit cover, complementing `EcD189.noCheapD1Cover89`).
- **What Is Closed (exact scope):**
  1. **Next Step 1 (positive resolution + sharpness):** `T2` (`y = (7x - 1)/8` on variable exit-8 hosts `1^{L_1} 8 1^{L_2} 8 ...`, `L_1 ≥ 3`, `L_{k≥2} ≥ 4`, with trailing lag-3 lock `16 ∣ x_end + 1`) IS a delayed fixed positive schedule of degree `4` (`≤ 6`): `P(Z) = 1536 + 128 Z + 32 Z^2 + 8 Z^3 + 3 Z^4`, `D = 1016 = 8 · 127`, delay `1`, holding identically on both date powers `[2^{t_i}]` and raw orbits `[2^{t_i} x_i]`. No degree `≤ 3` fixed integer stencil holds across all integer delays `k ∈ ℤ` and both shift directions `Z, Z^{-1}`.
  2. **Next Step 2 (host-level composition):** For any finite padded `{8, 9}` route with `3 ∣ x_0 + 1` and trailing lag-3 lock, `y_0 = (19(x_0+1)/24) - 1` tracks every exit with exact normalized price `19/24`. For any finite alternating `(8, 9, 8, ...)` route starting at `8` (lag `3`, padding `≥ 4` after `8`, `≥ 6` after `9`) with `9 ∣ x_0 + 1` and trailing lag lock (`2` after odd length/`8`, `3` after even/`9`), `y_0 = (25(x_0+1)/72) - 1` tracks every exit with exact normalized price `25/72`.
- **Gate Category:** `(a) Open literature / Principia sub-problem` + `(c) Nontrivial intermediate theorem`

## 2. Verified Formal Targets (Pure Core Lean 4.37.1)
| Theorem | Exact Statement Summary | Axioms (`#print axioms`) |
|---|---|---|
| `GtN40643.t2_schedule_date_identity` | `1536·2^{t_i} + 128·2^{t_{i+1}} + 32·2^{t_{i+2}} + 8·2^{t_{i+3}} + 3·2^{t_{i+4}} = 1016·2^{w_{i+1}}` for all `i + 4 ≤ host.length` | `propext, Classical.choice, Quot.sound` |
| `GtN40643.t2_schedule_div_127` | `127` divides the degree-4 `T2` stencil value at every valid interior index | `propext, Classical.choice, Quot.sound` |
| `GtN40643.t2_schedule_raw_orbit_identity` | Realized positive odd `T2` hosts (`Run xend [1,1,1] R`) induce odd positive `y_0, y_end` with `Lock 7 8` and identical degree-4 raw-orbit relation `1536 S_i + ... + 3 S_{i+4} = 1016 N_{i+1}` | `propext, Classical.choice, Quot.sound` |
| `GtN40643.t2_schedule_degree_lt_4_impossible` | No fixed degree `≤ 3` integer stencil (`D ≠ 0`) holds across all valid `T2` trains for any two-sided shift `shiftH, shiftV : Nat` | `propext, Classical.choice, Quot.sound` |
| `GtN40643.cover_19_24_arbitrary_padded_89` | Arbitrary finite padded `{8, 9}` routes (`3 ∣ x_0+1`, trailing `[1,1,1]`) admit odd positive `Lock 19 24` visitor with equal length and `betaW` | `propext, Classical.choice, Quot.sound` |
| `GtN40643.cover_25_72_alternating_89` | Alternating `(8, 9, ...)` routes starting at `8` (`9 ∣ x_0+1`, parity trailing lag) admit odd positive `25/72` normalized-price visitor | `propext, Classical.choice, Quot.sound` |

- **Challenge SHA-256:** `4672bb7fc729e03992e0322e697fedbfb208b15c1b162a3df9010d515ce5d1a4` (frozen before prover starts)
- **Forbidden tokens:** `0` (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `debug.skipKernelTC`, `Mathlib`)
- **Cross-family audit:** `Gemini Neon (High)` blind critic caught 6 missing-hypothesis/quantifier edge cases (`CRITIC_REPORT.md`), all baked into the frozen `Challenge.lean` and verified by `falsify.py`; `Codex gpt-6.3-astra (high)` closed `Solution.lean` in `1.289 s` (`0` errors, `0` warnings).

## 3. 30-Second One-Command Reproduction
```sh
python3 -B math_harness/harness_gate.py --campaign collatz_gt_n40643_complete
```
(Optionally set `PROOFLAB_LEAN=/path/to/lean` and `PROOFLAB_PYTHON=/path/to/python` if `lean` is not on `PATH`.)

## 4. Controls & Litmus Status
- **Failure-world controls (`run_controls.py`):** `PASS` (self-test passed; `9/9` exact-divisibility controls `BREAKS`)
- **`3n - 1` litmus test:** **`BLIND`** — explicitly scoped as admissible-host transport/schedule theorems, NOT global Collatz cycle or divergence exclusion (`T2`, `19/24`, and `25/72` all hold identically for `3n - 1` after sign reflection).
- **Zero-float exact falsifier:** [falsify.py](falsify.py) (exit `0`, includes 7 blind-critic counterexample guards).

## 5. Honest Scope Bounds
- **1-Sentence Referee Critique:** Closing `T2` as a degree-4 delayed fixed positive schedule (`D = 1016 = 8·127`) with unconditional degree `≤ 3` impossibility and proving arbitrary padded `{8, 9}` host transport formally settles both explicit follow-ups in Principia `n-40643f668c`, while remaining sign-blind (`+1 ↔ -1`) and silent on unrestricted non-train Collatz orbits.
- **Not excluded:** Delayed fixed schedules on exit alphabets beyond `{8, 9}`, unpadded/smaller-lag covers outside the stated grammars, odd denominators `D > 3` beyond the cited censuses, non-affine visitors, and Collatz cycles or divergent orbits.
