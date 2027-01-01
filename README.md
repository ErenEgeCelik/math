# math

Pure-core **Lean 4.37.1** kernel-verified math campaigns (**42/42 `[PASS]`**, **381 target theorems**, `0 sorry`, `0 native_decide`, zero Mathlib) and an exact-arithmetic hostile-litmus discovery harness (**20 worlds**, **20 recorded negative-result constraints**) on structured sub-problems around the Collatz map (`3n + 1` and `3n - 1`), Growing Trains, Erdős problems (#7, #187, #273, #985), Weak Schur numbers (`WS(5)`), and multicolor Ramsey numbers (`R(3,3,3,3)`).

> **Scope disclaimer:** This repository does **not** claim a proof of the Collatz conjecture or full Erdős #273 / #187. It documents **unconditional pure-`Init` non-existence theorems for all `7`-smooth and all `11`-smooth Erdős #273 covering systems** (zero upper cutoff on `lcm(M)`), an audited general **`lcm(M) > 10^8`** lower bound for Erdős #273 (`10,136/10,136` candidates refuted), a pure-`Init` exact **`3a+1` / `8a+1` 3-AP threshold and compactness equivalence for Erdős #187**, two non-isomorphic kernel-verified `WS(5) ≥ 207` basins, two non-isomorphic kernel-verified `K_{50}` colorings (`R(3,3,3,3) ≥ 51`), partial structural Collatz/Growing Trains theorems, finite bases for Erdős #7 and #985, and a negative-results map of mechanisms killed by hostile failure worlds.

## Quick Start & Verification

Requires **Lean 4.37.1** (see [`lean-toolchain`](lean-toolchain)) and **Python 3.10+** (`z3-solver` is required for the two Erdős #7 Z3 falsifiers).

```bash
# 1. Verify all 42 frozen Lean 4.37.1 campaigns (SHA-256 freeze, signature fidelity,
#    forbidden-token scan, exact Python falsifier, live Lean kernel & #print axioms)
python3 -B math_harness/harness_gate.py --all

# 2. Verify the failure-world control suite
python3 -B math_harness/controls/run_controls.py --self-test

# 3. Verify the Track B 20-world hostile-litmus harness (5/5 self-tests)
python3 -B math_harness/track_b/guillotine.py --self-test
python3 -B math_harness/track_b/anomaly_lab.py --self-test
python3 -B math_harness/track_b/run_track_b.py --self-test
python3 -B math_harness/track_b/pair_lab.py --self-test
python3 -B math_harness/track_b/coupled_engine.py --self-test
```

Custom Python or Lean binaries can be passed via environment variables:

```bash
PROOFLAB_PYTHON=/path/to/python PROOFLAB_LEAN=/path/to/lean python3 -B math_harness/harness_gate.py --all
```

## Repository Layout

```text
math/
├── lean-toolchain                       # leanprover/lean4:v4.37.1
├── LICENSE                              # MIT License
├── README.md                            # This file
├── log/
│   └── mutation_constraints.jsonl       # 20-entry Track B wall & witness ledger
├── research/
│   └── erdos_273_smooth_and_lcm10e8/    # Audited Erdős #273 11-smooth + lcm > 10^8 C/Python package
└── math_harness/
    ├── harness_gate.py                  # Fail-closed verifier (SHA-256 freeze, signature check, axiom audit, falsify)
    ├── HARNESS_V7_DUAL.md               # Track A (portfolio) + Track B (litmus) harness specification
    ├── PROOF_CARD_TEMPLATE.md           # Standardized external-verification card template
    ├── controls/                        # Failure-world control suite (3n-1, 3n+5, 3n+7, 5n+1, S20, N92, planted-5...)
    ├── track_b/                         # 20-world guillotine, twin anomaly lab, pair_lab, coupled_engine, ledger
    ├── knowledge/
    │   └── DEAD_ENDS_AND_LITMUS.md      # Documented Collatz dead-ends, walls, and litmus rules
    └── campaigns/                       # 42 frozen Lean 4.37.1 campaigns (381 target theorems)
```

## Frozen Lean 4.37.1 Campaigns (`42/42 [PASS]`, `381` Target Theorems)

Every campaign uses pure `import Init` or `import Std` only — zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `debug.skipKernelTC`, or Mathlib. Every `Challenge.lean` is SHA-256 frozen in `manifest.json`, and every `#print axioms` check satisfies `⊆ {propext, Classical.choice, Quot.sound}`.

### 1. Growing Trains & `57 = 3·19` (10 campaigns, 126 theorems)

| Campaign | Targets | Summary |
|---|---:|---|
| [`collatz_growing_trains`](math_harness/campaigns/collatz_growing_trains) | 16 | Baseline Growing Trains formalization |
| [`collatz_ec_d1_89`](math_harness/campaigns/collatz_ec_d1_89) | 5 | Fixed-lag `D = 1` classification on `{8,9}` (`(7,3)` and `(31,5)` both fail exit `9`) |
| [`collatz_growing_trains_v2`](math_harness/campaigns/collatz_growing_trains_v2) | 22 | `RideBlocks` + score transfer framework |
| [`collatz_gt_cover_289`](math_harness/campaigns/collatz_gt_cover_289) | 11 | Universal bounded-`K` `{2,8,9}` affine no-go & 7-tile visitor |
| [`collatz_gt_coalesce_offset`](math_harness/campaigns/collatz_gt_coalesce_offset) | 12 | `L = 0` dichotomy, `Q = 1/3 → 1`, `y = x - 2` offset bridges |
| [`collatz_gt_inhom_covers`](math_harness/campaigns/collatz_gt_inhom_covers) | 15 | Non-vacuous score transfer, `highFinite`, `D_m = 3^{m+1}-2^{m+1}` covers, 2-power tilings |
| [`collatz_gt_tree_rigidity`](math_harness/campaigns/collatz_gt_tree_rigidity) | 9 | `FixedWordTreeRigidity`, variable-gap escapes, 9-block obstruction witness |
| [`collatz_gt_pure_dyadic_capstone`](math_harness/campaigns/collatz_gt_pure_dyadic_capstone) | 19 | `BlockMod57Invariant` (`57 = 3·19`), `ExactFiveOneStateLocks` (0 dyadic, 1 merge, 4 mod-19), `TilingTwoNineBlockObstruction`, 3 sharp counterexamples |
| [`collatz_gt_mod_p_schreier`](math_harness/campaigns/collatz_gt_mod_p_schreier) | 11 | `commutator_translation` (`w ↦ w + 57·2⁻¹⁰`), `gcd(N, 114)=1` single SCC, `40 = 9 + 31` 2-state classification, `47/76 < 2/3` mod-19 cover, `inhomRide_noMerge_of_mod19` |
| [`collatz_gt_n40643_complete`](math_harness/campaigns/collatz_gt_n40643_complete) | 6 | Full closure of Principia `n-40643f668c` Next Step 1 & 2 (`T2` degree-4 fixed positive schedule `P(Z)=1536+128Z+32Z²+8Z³+3Z⁴`, `D=1016`, degree `≤ 3` impossible across all `k∈ℤ`/`Z±1`; arbitrary padded `{8,9}` `19/24` and alternating `25/72` host transport; [`PROOF_CARD.md`](math_harness/campaigns/collatz_gt_n40643_complete/PROOF_CARD.md)) |

### 2. Zero-Baker Cycles, Sturmian, Laurent & Raney (11 campaigns, 106 theorems)

| Campaign | Targets | Summary |
|---|---:|---|
| [`collatz_sb_circuits`](math_harness/campaigns/collatz_sb_circuits) | 9 | Primitive Stern–Brocot 1- and 2-circuit classification across `3n+1` and `3n-1` |
| [`collatz_single_run_laurent`](math_harness/campaigns/collatz_single_run_laurent) | 4 | Baker-free `power_gap` for single-run words |
| [`collatz_two_run_laurent`](math_harness/campaigns/collatz_two_run_laurent) | 3 | Zero-Baker closure of all 2-run words |
| [`collatz_m_circuit_laurent`](math_harness/campaigns/collatz_m_circuit_laurent) | 5 | Baker-free `O_0(m)` and `no_three_run` (all 3-long-run positive cycles) |
| [`collatz_sturmian_collision`](math_harness/campaigns/collatz_sturmian_collision) | 11 | Dual-tree `Q(v)` → `no_sturmian_collatz_cycle` (zero Baker/Laurent; unique `3n-1` `(2,3)`) |
| [`collatz_entropy_zeroarc`](math_harness/campaigns/collatz_entropy_zeroarc) | 8 | Chebyshev `M = 30` (`κ_eff < 14.96`), `C = 48, λ = 1069/1000` cutoff, structural `Zero-Arc` |
| [`collatz_laurent_hanson_block9`](math_harness/campaigns/collatz_laurent_hanson_block9) | 8 | Hanson `M = 1806` (`d_n^{57} ≤ 2^{89n}`), `r7_slope_lt_1308` (homogeneous 2-log), `no_tile122_212_cycle` |
| [`collatz_crit_slope_cheb30`](math_harness/campaigns/collatz_crit_slope_cheb30) | 16 | Zero-`x_min` `no_T17_27_cycle`, 4 `x_min ≥ 2^14` exclusions, end-to-end `M=30` all-`N` (`1243/800`), `r7_cheb_power_gap` (`12.75 < κ_eff < 12.76`), `2,632`-bit cutoff |
| [`collatz_raney_mixed_slope`](math_harness/campaigns/collatz_raney_mixed_slope) | 10 | Sign-sensitive `raney_forward_contracting` (`B⁺ > 0`), zero-`x_min` `A₅ ∪ A₇` (gap `≥ 2`) & `T₁₇,₂₇ ∪ T₁₂,₁₉` (`r ≤ 2`), `S₇` `+1/-1` dichotomy |
| [`collatz_raney_multitile_e3`](math_harness/campaigns/collatz_raney_multitile_e3) | 15 | 2-tile forward Raney floor `3,832,491` (past `r=11`), `e ∈ {1,2,3}` mixed-slope closures & `sign_asymmetry_C8_E4_123` |
| [`collatz_unbalanced_raney_qr7`](math_harness/campaigns/collatz_unbalanced_raney_qr7) | 17 | 13 Bridges 1A/1B/1C + 4 unconditional linked theorems to `r7_cheb_power_gap` (one-sided `2,632b` cutoff, zero-`Balanced` linear cutoffs) |

### 3. 3-Return Rigidity & Cyclotomic / Mahler (5 campaigns, 45 theorems)

| Campaign | Targets | Summary |
|---|---:|---|
| [`collatz_ret3_rigidity`](math_harness/campaigns/collatz_ret3_rigidity) | 10 | 3-return rigidity foundation |
| [`collatz_ret3_coupled`](math_harness/campaigns/collatz_ret3_coupled) | 11 | `no_mixed_coupled_word` for width `< P + Q` |
| [`collatz_ret3_v2_structural`](math_harness/campaigns/collatz_ret3_v2_structural) | 6 | Two-digit divisibility and contracting macro structure |
| [`collatz_ret3_hybrid`](math_harness/campaigns/collatz_ret3_hybrid) | 5 | `B_{8,5}` carry-switch graph and grouped `{110, 1100}` exclusions |
| [`collatz_cyclotomic_ap`](math_harness/campaigns/collatz_cyclotomic_ap) | 13 | Cyclotomic LTE-free `T1` and conditional `T2/T3` obstructions |

### 4. Collatz Bit / Mod / Sign / Merge Foundations (7 campaigns, 50 theorems)

| Campaign | Targets | Summary |
|---|---:|---|
| [`collatz_bitdensity_cert`](math_harness/campaigns/collatz_bitdensity_cert) | 8 | Bit-density certificate bounds |
| [`collatz_carry_deform`](math_harness/campaigns/collatz_carry_deform) | 9 | Carry-deformation invariants |
| [`collatz_merge_cone`](math_harness/campaigns/collatz_merge_cone) | 6 | Inverse-tree merge cone bounds |
| [`collatz_mod9_squeeze`](math_harness/campaigns/collatz_mod9_squeeze) | 5 | Mod-9 squeeze lemmas |
| [`collatz_sign_bit_asymmetry`](math_harness/campaigns/collatz_sign_bit_asymmetry) | 6 | `+1` vs `-1` sign-bit asymmetry |
| [`collatz_sturmian_collapse`](math_harness/campaigns/collatz_sturmian_collapse) | 5 | Early Sturmian collapse foundation |
| [`collatz_density1_collatz_bridge`](math_harness/campaigns/collatz_density1_collatz_bridge) | 11 | Pure-`Init` AxiomMath/Banthia algebraic backbone: LTE `v_3(4^c-1)` & mod-`3^q` repunit surjectivity, non-periodic seed existence, inverse-Syracuse `DistinctSources` & exact integer `Charge` bound, unconditional density-1-implies-Collatz bridge, and `3n-1` 3-basin disjointness refutation ([`PROOF_CARD.md`](math_harness/campaigns/collatz_density1_collatz_bridge/PROOF_CARD.md)) |

### 5. Erdős, Covering Systems, Weak Schur & Ramsey (9 campaigns, 54 theorems)

| Campaign | Targets | Summary |
|---|---:|---|
| [`erdos_7_odd_covering`](math_harness/campaigns/erdos_7_odd_covering) | 4 | Odd covering systems obstruction checks |
| [`erdos_7_deep_z3`](math_harness/campaigns/erdos_7_deep_z3) | 5 | Deep Z3-backed covering verification |
| [`erdos_985`](math_harness/campaigns/erdos_985) | 5 | Erdős #985 initial verified lemmas |
| [`erdos_985_full`](math_harness/campaigns/erdos_985_full) | 14 | Erdős #985 expanded kernel verification |
| [`erdos_273_smooth_cover`](math_harness/campaigns/erdos_273_smooth_cover) | 6 | **Unconditional `7`-smooth non-existence theorem for Erdős #273** (all `lcm(M) < ∞`, zero cutoff, 6-leaf parity dual mod `60` + `864`-point box + `35/16` geometric tail + Selfridge `p=3` sharpness; [`PROOF_CARD.md`](math_harness/campaigns/erdos_273_smooth_cover/PROOF_CARD.md)) |
| [`erdos_273_11smooth_cover`](math_harness/campaigns/erdos_273_11smooth_cover) | 5 | **Unconditional `11`-smooth non-existence theorem for Erdős #273** (all `lcm(M) < ∞`, zero cutoff, `273` kernel-checked parity leaves mod `720` + base-`1024` packed hit bounds + `77/32` geometric tail, `23.87s` pure `Init`; [`PROOF_CARD.md`](math_harness/campaigns/erdos_273_11smooth_cover/PROOF_CARD.md)) |
| [`erdos_187_ap_band`](math_harness/campaigns/erdos_187_ap_band) | 6 | **Exact Erdős #187 3-AP threshold & finite-band compactness** (all `a ≥ 1`: sharp step `3a+1`, sharp window `8a+1` via `4×6` word-closure automaton, Cantor-diagonal `IsAdmissible` equivalence, conditional no-universal-upper-envelope, `2.21s` pure `Init`; [`PROOF_CARD.md`](math_harness/campaigns/erdos_187_ap_band/PROOF_CARD.md)) |
| [`weak_schur_ws5_207`](math_harness/campaigns/weak_schur_ws5_207) | 5 | Pure-`Init` bitmask kernel proofs of `WS(3) ≥ 23`, `WS(4) ≥ 66`, and **two non-isomorphic `WS(5) ≥ 207` basins** (`[49,42,56,23,37]` vs `[43,27,41,50,46]`, matching Nov 2026 `arXiv:2611.22032`; [`PROOF_CARD.md`](math_harness/campaigns/weak_schur_ws5_207/PROOF_CARD.md)) |
| [`ramsey_r3333_51`](math_harness/campaigns/ramsey_r3333_51) | 4 | Pure-`Init` bitmask kernel proofs of `12`-regular `Z_7×Z_7` `K_49`, Chung `K_50` (`R(3,3,3,3) ≥ 51`), non-isomorphic twisted-`K_16` `K_50`, and formal non-isomorphism via per-edge same-diagonal monochromatic `C_4` witness (`[propext]` only; [`PROOF_CARD.md`](math_harness/campaigns/ramsey_r3333_51/PROOF_CARD.md)) |

## Standalone Audited Research Package

- **[`research/erdos_273_smooth_and_lcm10e8/`](research/erdos_273_smooth_and_lcm10e8/):** Complete exact-integer C implementation (`erdos273_waste.c`), zero-float pure-stdlib verifiers (`verify_erdos273_smooth.py`, `audit_10e8.py`), full report (`REPORT.md`), and independent blind referee audit (`AUDIT_10E8.md`, **`AUDIT_PASS`**) establishing the general Erdős #273 lower bound **`lcm(M) > 100,000,000`** (`10,136/10,136` candidates refuted, `0` survivors) alongside the unconditional `7`-smooth and `11`-smooth non-existence proofs.

## Track B Hostile-Litmus Harness & Negative-Results Map

Before investing in formal Lean proofs, candidate Collatz invariants and coordinate shifts are filtered through exact-integer / exact-`Fraction` stress suites in [`math_harness/track_b/`](math_harness/track_b) (see [`HARNESS_V7_DUAL.md`](math_harness/HARNESS_V7_DUAL.md)):

- **`guillotine.py` (20-world hostile litmus):** tests candidate observables against `3n - 1` cycles (`5`, `17`), `3n + 5` (`19`, `23`), `3n + 7`, `5n + 1` cycles and diverging escapes, surgery worlds (`S20`, `N92`, `planted-5`), open climbing `3n + 1` orbits (`27`, `703`, `Open_879→911`, `Open_1071→1079`), Cantor seeds (`3^m - 1`), pure-ones seeds (`2^k - 1`), unbalanced high-entropy cycles (`e306`), negative `3n + 1` (`z = -5`), and large unaligned starts (`10^12`, `10^100`).
- **`anomaly_lab.py`:** twin `+1` vs `-1` comparison on matched bit-length orbits.
- **`pair_lab.py`:** two-orbit coalescence, trajectory-difference coupling, `2^K - x` reflection symmetry checks, and `B(x + y)` `𝔽_2` rank tests.
- **`coupled_engine.py`:** exact-`Fraction` coupled invariant search paired with 200-start blind out-of-sample tests (`10^12`, `10^100`) and `2^64 - y` reflection checks.
- **Negative-results map:** [`DEAD_ENDS_AND_LITMUS.md`](math_harness/knowledge/DEAD_ENDS_AND_LITMUS.md) and [`log/mutation_constraints.jsonl`](log/mutation_constraints.jsonl) record **20** tested mechanisms and walls (local mod-`2^k`/`3^m` symmetry, finite-horizon adelic fuel, overlapping-window seam gluing, primitive `abc` collapses, unamortized/borrow-capped base-3 potentials, binary carry horizons, morphism orbit rank, pair coalescence/difference coupling, parity-switched Lyapunov overfits, and finite-horizon arrival tautologies) with exact counterexample witnesses.
