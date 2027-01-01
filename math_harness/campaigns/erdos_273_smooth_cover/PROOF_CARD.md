# Proof Card — `erdos_273_smooth_cover`

> Standardized 30-second external-verification card for Track A (Portfolio / External-Target) Campaign #38.

## 1. External Target & Source
- **External Problem / Open Question:**
  - **Erdős Problem #273** (Erdős–Graham, *Old and New Problems and Results in Combinatorial Number Theory*, 1980, p. 24; `https://erdosproblems.com/273`): Does there exist a finite distinct covering system of `ℤ` all of whose moduli belong to `{p - 1 : p ≥ 5 prime}`?
- **What Is Closed (exact scope):**
  1. **Kernel-certified in pure `import Init` Lean 4.37.1 (zero Mathlib, zero `native_decide`, zero upper cutoff on `lcm(M)`):**
     - Every Erdős #273 modulus `m ≥ 4` with `m + 1` prime is even (`erdos273_modulus_even`).
     - Any covering system `S` with common multiple `M` satisfies the cleared-denominator reciprocal sum bound `M ≤ ∑_{p ∈ S} (M / p.2)` (`covering_reciprocal_sum_ge_one`).
     - **Sharpness at `p = 3` (`m = 2`):** Constructive 12-congruence covering system with `L = 360`, distinct moduli `m ≥ 2` with `m + 1` prime, and every modulus `7`-smooth (in fact `5`-smooth), verified via a soundness-proved Boolean checker (`selfridge_p3_covering_exists`).
     - **Exact integer geometric tail bound:** For any finite `Nodup` list `T` of even `7`-smooth positive integers strictly outside box `(10, 6, 4, 4)` and common multiple `M`, proves the cleared-denominator bound corresponding to `∑_{n ∈ T} 1/n ≤ (35/16) * (2/2^10 + 1/3^6 + 1/5^4 + 1/7^4)` via finite geometric sum induction (`seven_smooth_box_tail_bound`).
     - **Parity-weighted residue-density dual:** For any covering system partitioned into `Core ++ BoxRest ++ TailRest` with even period `L = 2 * Lh`, even `BoxRest` moduli, and arbitrary integer weights `(a, b)`, proves the exact `Nat` dual covering inequality (`parity_dual_covering_ineq`).
     - **Unconditional `7`-smooth non-existence (`no_7smooth_erdos273_covering`):** No finite distinct covering system exists with moduli in `{p - 1 : p ≥ 5 prime, p - 1 is 7-smooth}`, with no upper cutoff on `lcm(M)`. Uses a `9 × 6 × 16` static composite factor-witness table for the `585` composite `n + 1` entries in the `864`-point even box `(10, 6, 4, 4)` (avoiding all primality proofs for the remaining `278` entries), translation/parity reduction on `{4, 6, 10}` mod `60`, and `6` closed integer leaves (`5` with weights `(1, 1)` and `1` with weights `(4, 5)`) at scale `D = 10^6`.
  2. **Exact zero-float Python/C extensions (not formalized in Lean):**
     - `falsify.py` independently cross-checks all 6 Lean theorems and additionally verifies the unconditional `11`-smooth non-existence certificate (`L = 5040`, `P = [4, 6, 10, 12, 16, 18, 28]`, box `(11, 7, 5, 4, 4)`, `226` nodes, `166` leaves, `0` survivors) in exact `int`/`Fraction` arithmetic.
     - Upstream exact-integer C verification (`tasks/v15_erdos273_smooth_theorem/erdos273_waste.c`) establishes the general lower bound `lcm(M) > 10^8` across all `10,136` candidates with `S(L) ≥ 1`.
- **Gate Category:** `(a) Open literature sub-problem` (unconditional `7`-smooth family of Erdős Problem #273 with sharpness at `p = 3`)

## 2. Verified Formal Targets (Pure Core Lean 4.37.1)
| Theorem | Exact Statement Summary | Axioms (`#print axioms`) |
|---|---|---|
| `Erdos273Smooth.erdos273_modulus_even` | `IsErdos273Modulus m → m % 2 = 0` | `propext, Classical.choice, Quot.sound` |
| `Erdos273Smooth.covering_reciprocal_sum_ge_one` | `IsCoveringSystem S → (∀ p ∈ S, p.2 ∣ M) → M ≤ sumNat (S.map (fun p => M / p.2))` | `propext, Classical.choice, Quot.sound` |
| `Erdos273Smooth.selfridge_p3_covering_exists` | `∃ S, IsCoveringSystem S ∧ ∀ p ∈ S, 2 ≤ p.2 ∧ IsPrime (p.2 + 1) ∧ IsSevenSmooth p.2` | `propext, Classical.choice, Quot.sound` |
| `Erdos273Smooth.seven_smooth_box_tail_bound` | Cleared-denominator `Nat` geometric tail bound `(35/16) * (2/2^10 + 1/3^6 + 1/5^4 + 1/7^4)` for any finite `Nodup` even `7`-smooth list outside box `(10, 6, 4, 4)` | `propext, Classical.choice, Quot.sound` |
| `Erdos273Smooth.parity_dual_covering_ineq` | Exact `Nat` parity-weighted residue-density dual inequality for any covering system `Core ++ BoxRest ++ TailRest` with even `BoxRest` moduli and weights `(a, b)` | `propext, Classical.choice, Quot.sound` |
| `Erdos273Smooth.no_7smooth_erdos273_covering` | `IsCoveringSystem S → (∀ p ∈ S, IsErdos273Modulus p.2) → (∀ p ∈ S, IsSevenSmooth p.2) → False` | `propext, Classical.choice, Quot.sound` |

- **Challenge SHA-256:** `807ee383223995a2eca71beb84811c768e89fc8b62c035147001d4c0ec1cf0c5` (frozen before prover starts)
- **Forbidden tokens:** `0` (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `debug.skipKernelTC`, `Mathlib`)

## 3. 30-Second One-Command Reproduction
```sh
python3 -B math_harness/harness_gate.py --campaign erdos_273_smooth_cover
```

## 4. Controls & Sharpness Status
- **Sharpness control (`selfridge_p3_covering_exists`):** Formally proved in Lean 4.37.1 — relaxing `4 ≤ m` (`p ≥ 5`) to `2 ≤ m` (`p ≥ 3`) yields an explicit `12`-congruence, `5`-smooth (hence `7`-smooth) covering system with `lcm = 360`.
- **Zero-float exact falsifier:** [falsify.py](falsify.py) (exit `0`; verifies all `6` Lean target statements, sharpness guards for `m = 1` and reciprocal sum `< 1`, all `864` box entries and `6` leaves for `7`-smooth, and the exact `11`-smooth `166`-leaf certificate).

## 5. Honest Scope Bounds
- **1-Sentence Referee Critique:** The Lean 4.37.1 kernel unconditionally certifies the `7`-smooth case of Erdős Problem #273 (no `lcm` cutoff, pure `import Init`, `0` warnings) together with exact `p = 3` sharpness, while the `11`-smooth `166`-leaf certificate and the general `lcm(M) > 10^8` lower bound are verified in exact zero-float Python/C rather than in the Lean kernel.
- **Not excluded:** General (non-`7`-smooth) Erdős #273 covering systems in Lean, `13`-smooth Erdős #273 covering systems (unclosed in both Lean and Python/C), and general Erdős #273 covering systems with `lcm(M) > 10^8`.
