# Literature Dead-Ends & Mandatory Litmus Tests

Updated: 2026-12-29

Consult before proposing any new Collatz lemma so we never burn tokens on known walls.

## 0. Strict Research Mode (4 Mandatory Rules — Effective 2026-12-21)
1. **Nontriviality Gate (filter BEFORE opening any Lean campaign or track):** At least one must honestly be YES:
   - (a) Advances a genuine open literature question or sub-problem,
   - (b) End-to-end improves a REAL external paper/repo's REAL proof without toy models,
   - (c) Produces a genuinely nontrivial intermediate theorem a domain referee would respect.
   No basic bit-arithmetic identities, finite `decide` tables, or identities of self-invented toy maps.
2. **Zero Hype & Real Source Rule:** Never use hype adjectives ("yayınlanabilir makale", "büyük buluş", "harika zafer"). State only exact proved facts and what is still missing. Clone/read and reproduce external sources to the last digit BEFORE optimizing. Reject Collatz cycle arguments failing the `3n - 1` litmus test.
3. **ONE Deep Target:** Never run 3–4 shallow parallel toy campaigns; pick the single highest-value hard target and go deep.
4. **Autonomous Threshold Reporting:** Do not ask "A or B?" choices; decide autonomously and report back only on (1) a verified nontrivial result passing the gate, or (2) a real mathematical wall explained plainly with 1–2 sharp mathematical questions.

## 1. The `3n - 1` Golden Litmus Test (MANDATORY FILTER)
- `3n - 1` (= `3n + 1` on $\mathbb{Z}_{<0}$) has **identical** KS/Shannon entropy ($\log 2$), carry geometry, 2-adic shift conjugacy $Q_\infty$, and channel capacity to `3n + 1` — yet it has nontrivial cycles (`{-5, -7, -10}` with Sturmian word `110`, and `{-17, ...}` at swap distance `3`).
- **Hard Rule:** Any proposed cycle-exclusion lemma that does **not** explicitly break when `+1 → -1` is automatically insufficient. Reject before proving.

## 2. Four Proven Collatz Walls (Track 27, 29, 35)
1. **Measure-Zero / Density Blind Spot (Track 29, 35):**
   - Exact ballot-survivor rate is $B(L)/2^L \sim C L^{-3/2} 2^{-0.05004447 L}$, leaving $10^{92.15}$ survivors at $X = 10^{100}$.
   - Mod-9 deterministic squeeze (`Track 18`) is **100% deterministically coupled** to 2-adic $O/L \ge 1/\log_2 3$ (`174,763/174,763`), and carry-domino rate `d_top >= 4` is uncoupled (`0.17019` vs `0.17015`) — neither increases the `0.050044` exponent.
2. **Tower-of-2s `abc` vs. Baker (Track 27):**
   - Even with Dec 2026 effective `abc` (`openai/math`, Arithmetic Tensor Geometry), its tower-of-2s constant $K_\varepsilon$ loses to unconditional Baker/Laurent on $|2^k - 3^s|$, and 3-term `abc` cannot close general $s$-term Collatz cycles.
3. **Bidirectional Carry & Conway Undecidability Wall (Track 35):**
   - Carries flow LSB → MSB while halving shifts MSB → LSB; generalized mod-$d$ Collatz maps are Turing-complete / $\Pi_2^0$-complete (Conway 1972; Kurtz–Simon 2007), blocking purely syntactic automata/channel proofs.
4. **Kolmogorov Complexity ($K$) Barrier (Track 35):**
   - $K(x)$ is incomputable, and a computable map $\Phi$ sending a low-$K$ periodic word $w$ to a low-$K$ integer $n_0$ with infinitely many 2-adic trailing zeros is not a contradiction (`(10)^\infty -> 1`, `(110)^\infty -> -5`).
5. **Three Specific Dead-Ends Confirmed by Tracks 40 & 42:**
   - **Multi-funnel `5 + 341` does NOT unlock `anotb` `K = 4`:** Adds only `+0.0567` bits of mass while inflating `|F_11|` by `1.57x–6.09x`.
   - **Track 41 toy mod-27 Fourier $L^1$ model does NOT match `anotb/collatz-density` (`Track 42` real audit):** In Banthia's actual `collatz-routing.tex`, $K = 4$ means $\log_2 D \le 2^{16} = 65{,}536$, whereas `EntryPrice` alone forces $q \ge 99{,}630$ ($157{,}910\text{ bits} > 2.41 \times 65{,}536$), and Banthia's later commits already reached $2^{414{,}806}$ (Lean) / $2^{180{,}300}$. Note: `anotb` proved `K = 4` (per user correction, 2026-12-29); do NOT chase `K = 4` via toy Fourier weight tuning.
   - **Size-only (`|N_3| < |D|`) fails on 1-swap 3-term collapse:** Along $\log_2 3$ convergents, $\log_2(|N_3|/|D|)$ grows exponentially (`+409.9` bits at `485/306`); 1-swap exclusion requires genuine $S$-unit/Baker divisibility, not size bounds.

## 3. Research Strategy Rules (`QuickMaths` / `hardy`)
- **Reproduce BEFORE optimizing (Track 42 Golden Rule):** Never build a toy model of an external paper/repo from memory or summaries. Always clone/read the exact source, reproduce its headline bound to the last digit FIRST, and only then test optimizations.
- **Falsify BEFORE proving:** Run exact Python/Z3 counterexample sweeps before writing Lean proofs.
- **Freeze statements cryptographically:** Hash-lock `Challenge.lean`; never let a prover alter theorem signatures.
- **Scale first, golf later:** Get `exit 0` and `0 sorry` first; compress in a separate pass.

## 4. Harness v5 & v6 Verified Kills & Structural Walls (2026-12-25 → 2026-12-29)

Every future agent MUST read this section before proposing a new coordinate shift or campaign.

### 4.1 `κ_eff`, Laurent Ruler & `M = 210` Saturation
- **Exhaustive `M = 210` `φ(y) ∈ {0, 1}` divisor search:** yields `0` new identities beyond `M = 30` (Sylvester `M = 210` moves `R_7` only `12.752 → 12.733`; breaking `< 11.5` requires `ψ(x) < 1.0488 x`, near Rosser–Schoenfeld zeta-zero territory).
- **`Δ_n` prime-cancellation probe:** `0` bits of cancellation on `R_0^6` (`N = 60`) and squared Legendre–Rodrigues (`n = 4`, `N = 21`). Stop polishing unweighted 1-variable `ℤ[x, 12/x]`.

### 4.2 Growing Trains (`{L, H8, H9}`) Closure & Schreier Obstruction
- Pure-dyadic `{L, H8, H9}` coverings are closed (`0/304` BFS; Campaign #30 `collatz_gt_pure_dyadic_capstone`).
- **`commutator_translation` (`w ↦ w + 57 · 2⁻¹⁰`, Campaign #33):** `⟨T_H8, T_H9⟩` forms a single SCC of size `N` for all `gcd(N, 114) = 1`; thus any mod-19 cover touching `x ≢ 10 (mod 19)` requires `≥ 18` states (`40 = 9 + 31` realizable 2-state variable-clock pairs, including `47/76 < 2/3`).

### 4.3 Harness v6 Socratic Ping-Pong Kills (Zero Hype Referee Notes)
- **Track P (`v6_perelman_adelic_entropy`) — `KILL`:**
  - Local/multi-bit adelic energies `Ψ(n)` killed by stealth-fuel preimages `n_k = (2^{k+2} - 5)/3 ↦ 2^k - 1` (`k = 5` is `27 → 41 → 31`).
  - Finite-horizon conjugate potentials `Ψ_T` hit an exact depth-`T` no-go theorem; fixed Benford free energy `W_t` fails monotonicity.
  - Moving-reference `π_t(1) → ∞` is equivalent to `∑_{basin(1)} 1/x = ∞` (stronger than Krasikov–Lagarias); `2^M(ρ_{+1} - 1)/M` upper bound is at least as hard as ruling out exponentially divergent orbits.
  - Two-step spectral gap ordering `ρ_{+1} < ρ_{S20}, ρ_{N92}` (`Θ((√3/4)^M)`) is a non-dynamical artifact that **reverses** on `S92_5` (`92 → 5`, ratio `15/46 < 1`).
- **Track F (`v6_frey_translation`) — 3 Refutations + 1 Caveat:**
  - `min R_{ij} < 1` (noncommuting-arc gap) **refuted** by `e17` (`n=17, L=27`) and bidirectional `e41` (`n=41, L=65`).
  - `q q∨ ∣ D ⇒ q = 1` (opposite-lap pairing) **refuted** by infinite cyclotomic family `e880` (`n=880, L=1540`, `H = 3260 ∈ ℤ`, 191-digit `q, q∨ > 1`).
  - `H < min{∑m(e), ∑m(e^rev)}` **refuted** already at `n=5, L=8` (`[1,1,2,1,3]`).
  - Mutated local two-sided CRT seam-defect `D` reconstructs exact `x_i` once `Q_i > (3/2) x_max`, so it cannot exclude high-entropy cycles without an a priori `x_max` bound.
- **Track S (`v6_structure_randomness`) — 3 Kills (Turn 3 Live):**
  - `27/17` conditional `B mod 5 = (0, 13, 3, 6, 12)` is small-sample coincidence (`64.6%`); fixed-`p` transfer-matrix bias decays exponentially (`-1.83% → -0.25%`).
  - `62%` `E_4` excess on `27/17` `binary_Raney_up` (`868,808` vs `536,928`) is `97.8%` trivial integer coordinate swaps (`E4_Z = 861,136`) and persists unchanged on zero-hitting matched moduli (`q' = 5,123,813`).
  - Doubling-invariant labels with thinning dyadic boundaries fail (`odd_part ≡ 1 mod 4`), and `3n - 1` basin impurity stays flat at `0.666` across `mod 1, 3, 9, 27, 81, 5, 7, 16, 64, 256`.
  - **Open window passed to Turn 3:** ceiling-locked `I_top(L, O)` vs unbalanced blow-up, forward–backward closure defect `Δ(x) = v_2(Dx - B(w_L(x))) - L`, and growing-prime threshold `p_*(L)`.

### 4.4 Harness v7 & v8 Verified Kills (2026-12-29 → 2026-12-30)
- **`v7_overlapping_window_gluing` — `KILL`:**
  - Exact `(H, L)` seam equations (`3^s H_i - 2^{m_R} H_{i+s} = κ_{i,s}^{(d)}`) are diagonally affine-conjugate to `2^{e_i} x_{i+1} = 3 x_i + d`; cyclic elimination yields determinant `2^{(s/g)L} - 3^{(s/g)O}` and collapses identically to `D | B_i^{(d)}` (`5,319` seam pairs + `333` chain eliminations).
  - Exact `+1 ↔ -1` reflection `κ^{(-)} = 2^{m_R} - 3^s - κ^{(+)}` (`H_i ↦ -1 - H_i`) plus twin `3n - 1` Global-Min Raney ceiling `3 |D| x_min ≤ O · 3^O` (`3n-1_5`: `15 ≤ 18`; `3n-1_17`: `7,089 ≤ 15,309`).
  - Non-wrapping chains with `μ_merged < X_ceil` are vacuously satisfiable (`e306`: `87/87` at `w=4`, `2/2` at `w=9`). Anchoring local CRT + seam-defect at `X_ceil` still passes interior-minimum open `3n+1` orbits (`Open_879->911`, `Open_1071->1079`) until full-lap wraparound `k = ⌊O/2⌋`.
- **`v8_gln_mechanism_scout` (`constantterm/gln`) — `0/9 NON-TRANSFERABLE / KILL`:**
  - All 9 direct transfers from staged `gln` files (`ChargedBits`, `CostComplexityMeasures`, `NonTreeFunctional`, `WittVanishing`, `Tiling`, `HadamardValuedLattices`, `Effective abc`, `FormsAsCovers`, `DiagonalArgument`) fail Collatz cycle/descent/merging tests.
  - Primitive `abc` triples erase word-dependent `D | B` integrality (`101010` and `111000` collapse to the same `27 + 37 = 64`), and every finite binary residue class intersects all three `3n - 1` basins (`{1, 5, 17}`).
- **`v8_collatz_frontier_audit` (`anotb` `K = 3` & `Level/Descent` Fixed-Cutoff Walls):**
  - Banthia's `K = 4` (`54,604`) single-suffix architecture cannot reach `K = 3` (`≤ 256` bits): even deleting the `98.3%` terms (`33,902 + 19,797`) leaves `771 + 120 + 14 = 905 > 256`, and `531` marks require `L ≤ 1,097` while the header alone is `4,763`. Conditional paper refinements inside `interval.tex` reach `54,598` (`-6` bits) or `54,596` (`-8` bits with block witnesses).
  - `Level/Descent`'s generic `fixed_cutoff` (`(B+1) A^{312} ≤ (2^{41} X)^{312}`) gives `99.99%` at `2^{16,938}` and `99.9999%` at `2^{19,011}`, while exact `100%` (`o(X)`) below ANY fixed cutoff remains open (equivalent to full Collatz via `meet_above`). The parity/record layer is `BLIND` on `3n - 1` (`43·2 - 27·3 = 5 > 0`, `43·7 - 27·11 = 4 > 0`).

### 4.5 Harness v9 Verified Closures & Track B Pilot #1 Kills (2026-12-30)
- **`v9_anotb_deep_patch_check` (`54,604 → 54,598`) — `NO_GO_UPSTREAM_LOCKED`:**
  - Arithmetic clears `54,600 / 54,598 / 54,596` (and `54,602` from mass alone), with `24,576` bits of small-cutoff slack (`30,022`). However, `54,604` is baked into `pack` and `last_after_cut` in `D37RidgeScore.lean:38–41`; zero-touch top-level patching is impossible without reopening upstream `local` / `pairs` / `sources` proofs under Lean `4.35.0-rc2` + Mathlib.
- **`v9_intuition_cstar_seed` (Track B Pilot #1 targeting `c_* > 0`) — `0/3 SURVIVES` (`3/3 KILL`):**
  - `OddCore-Renewal` (`Φ_{1a} = k_{j+1} - a_j - L_2(m_j)`) — **`KILL`:** breaks on `z = 27` (`Φ_{1a} = +1`) and 2-adic lifts `z = 2^{1198} - 1` (`k_1 = 17, Φ_{1a} = +13`).
  - `Base3-Carry-Surplus` (`e_s = s_3(z) - s_3(x_s) + s·Φ_{2a}`) — **`KILL`:** exact ternary identity breaking on `3n - 1` (`+2 ∑ v_3`), but Cantor seeds `z = 3^m - 1` force `Φ_{2a}(z, 1) = 1 - m` (`-79` at `m = 80`).
  - `NegAttractor-Shadow` (`Q_s = (|D_s| z + d B_s)/2^s` on `D_s < 0`) — **`KILL`:** separates `3n - 1` (`1, 5, 17`), but diverging `5n + 1` at `z = 7` satisfies `Q_s ≥ 1` on `200/200` steps and `3n + 1` climbs (`27, 703, Open_879`) collapse `Φ_{3b}` to `2^{-58}..2^{-106}`.
- **Positive Track A closure (`collatz_gt_n40643_complete`, Campaign #36 `[PASS]`):** Formally closed both Principia `n-40643f668c` follow-ups (Next Step 1: `T2` is a degree-4 delayed fixed positive schedule `P(Z) = 1536 + 128 Z + 32 Z^2 + 8 Z^3 + 3 Z^4`, `D = 1016`, degree `≤ 3` impossible; Next Step 2: `19/24` arbitrary padded `{8, 9}` and `25/72` alternating `(8, 9)`). Explicitly sign-blind (`+1 ↔ -1`) host transport theorems.

### 4.6 Track B v4 (Harness v7.1–v7.2, 20-World Guillotine) & Campaign #37 (Dec 31, 2026)

- **Harness v7.1–v7.2 upgrade:** `guillotine.py` expanded `16 → 20` worlds (`neg_3n1_z_minus5`, `unaligned_10e12_3n1`, `non_collatz_3n5_z19`, `scale_10e100_3n1`), automatically killing `cand_f1_carry_vs_borrow.py` (18-world check) and `cand_g2b_switched_lyapunov.py` (20-world check). Added `pair_lab.py` (two-orbit coalescence & `B(x+y)` `𝔽_2` rank) and `coupled_engine.py` (12-dim / 72-dim exact-`Fraction` coupled search + 200-start blind OOS + `2^64` reflection gauntlet). Mutation ledger now holds **20 entries**.
- **`G1` (`v12_trackb_v4_pair_coalescence`, `P1`/`P2` `KILL`):** Both pair-coalescence and difference-coupling fail unaligned `10^{12}` stress (`P1`: `19/50` `3n+1` fail, `23/50` `3n-1` blind; `P2`: `3n-1_large_10e12_pairs` inside `3n+1` convex hull). Exact structural law established: under `u = 2^K - (x+h)`, `T_+^t(x+h) - T_+^t(x) == T_-^t(u+h) - T_-^t(u)` identically as an integer whenever parities match (`938/938` steps, `84/84` simultaneous `10^{12}` merges at the exact same step). In `3n-1`, `B(x+y)` has full `𝔽_2` rank and zero column collisions across `12×24`, `16×32`, `24×48`.
- **`G2` (`v12_trackb_v4_coupled_positivity`, `G2a`/`G2b` Stage-3 Red Flags):** `G2a` (12-dim rational hyperplane) passed `18/18` guillotine but overfit small cycles (`0/100` blind OOS `-1_break`). `G2b` (2-regime parity-switched `ds3` Lyapunov, stripping `|x|%3` switching) passed `18/18` + `100/100` blind OOS at `10^{12}`, yet hostile audit caught hidden base-3 LSB digit-wave reliance: collapses to `74/100` (`+1`) / `83/100` (`-1_break`) at `10^{100}` (`332`-bit starts) and blindly accepts genuine cycles `3n+5_19`, `3n+7_7`, `3n+13_{13,131,211}`. Dropping base-3 (`B0-noB3`) crashes `-1_break` to `0/100`.
- **Wave 2 (`v12_trackb_v4_wave2_global_d1`, `W2a` `KILL`, `W2b` Tautology Red Flag):** `W2a` (cycle mode) breaks `10/12` hostile worlds but is blind on `3n+5_{19,23}`, `3n+13_{131,211}`, and closed `S20`/`N92` (while `all(2b-3a==1)` tautologically reconstructs `(3, 1)`). `W2b` (dynamic-horizon orbit arrival) clears `20/20` guillotine solely by restating finite-horizon Collatz stopping-time/no-cycle arrival, staying blind on `19/20` `3n-1`, `17/20` `3n+5`, `20/20` `3n+7`, and `15/20` `3n+13` at `10^{100}` (`H=1412`) and failing genuine `3n+1` at `z = 2^{1000}-1`.
- **External frontier (`AxiomMath/CollatzPositiveDensity` & Principia Dec 31):** `AxiomMath/CollatzPositiveDensity` (`c2e1f71`, Lean `v4.35.0-rc2` + Mathlib, 1,050 files, 148,873 lines, `0` `sorry` outside Challenge, `0` `native_decide`) is completely sign-blind (`z ↦ -z` on `ℤ/3^kℤ`). Principia Dec 31 (`n-acd704b503`, `n-02047132db`) reports `anotb` moved to `release/38053` and `ND-B` (`𝔽_2[t]` control map), while `n-40643f668c` remains unclosed on Principia ahead of our Campaign #36.
- **Positive Track A closure (`collatz_density1_collatz_bridge`, Campaign #37 `[PASS]`):** Pure `import Init` Lean 4.37.1 (`11/11` theorems, `0` errors, `0` warnings, `0` Codex calls): LTE `v_3(4^c-1)`, repunit surjectivity mod `3^q`, non-periodic seed existence, inverse-Syracuse `DistinctSources` & integer `Charge` bound, unconditional density-1-implies-Collatz bridge, and explicit `3n-1` 3-basin disjointness refutation.
