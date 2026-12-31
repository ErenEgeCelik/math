# Harness v7 — Dual-Track Architecture (Track A Portfolio + Track B Intuition)

Effective: 2026-12-30  
Supersedes single-track ad-hoc dispatch while keeping `HARNESS_V5.md` effort/safety rules and `DEAD_ENDS_AND_LITMUS.md` mandatory.

## Model & Effort Policy (STRICT)
- **Effort ceiling:** `medium` and `high` ONLY. **NO `xhigh`, NO `max`, NO `ultra`.**
- **Codex CLI (`math_harness/codex_worker.py`):** `gpt-6.3-astra` (`medium`/`high`) and `gpt-6.2-sol` (`medium`/`high`).
- **Gemini subagents:** `Gemini Neon (High)` ONLY. **NO `Helium`, NO `Neon XHigh`.** (`browser` = `flash` read-only.)
- **External push safety:** NEVER push to third-party repos or open public PRs without explicit user approval.

---

## Track A — `portfolio` (External-Target Closure Harness)

**Purpose:** Turn real, externally linked open questions into high-signal, independently reproducible Lean proofs and PR-ready artifacts.

### Entry Gate (ALL required before opening a task)
1. **External Anchor:** Must link to a concrete external open question or record (e.g., Principia `Next Step`, `anotb` live Lean bound, Palomar / Erdős open sub-problem). Self-invented toy lemmas are rejected.
2. **Reproduce-Before-Optimizing:** Clone/stage exact upstream sources and reproduce the headline bound to the last integer digit BEFORE optimizing.
3. **Clear Exit Criterion:** Binary/numeric deliverable decidable in 1–2 focused iterations (theorem proved, counterexample found, or exact upstream wall documented).

### Pipeline
1. **Exact Falsifier (`Python -B`, pure stdlib, zero floats)** → `verify.py` exits `0`.
2. **Cross-Family Blind Critic** (`Gemini Neon High ↔ Codex gpt-6.3-astra high` read-only) → checks hypotheses, edge cases, hidden circularity, and `3n - 1` scope.
3. **Frozen Pure Core Lean 4.37.1** (or exact upstream toolchain for external PR patches) → `harness_gate.py` `[PASS]`, `0 sorry`, `0 native_decide`, standard 3 axioms only.
4. **Standardized `PROOF_CARD.md`** (from `PROOF_CARD_TEMPLATE.md`) → 30-second one-command reproduction, exact `1-Sentence Referee Critique`, explicit `Not excluded:`.

---

## Track B — `intuition` (Intuitive-Structure Discovery Harness)

**Purpose:** Rapidly generate, mutate, and ruthlessly kill candidate 1–2 sentence mathematical objects / coordinate changes aiming at the **real Collatz walls** (`+1` vs `-1` asymmetry, `99.901% → 100%` fixed-cutoff descent, `c_* > 0`, global `D | B_i` obstructions) — **zero Lean until an object survives Stage 2 & Stage 3.**

### Executable Tooling (`math_harness/track_b/`, pure stdlib, zero floats)
- **`guillotine.py`** — 16-world hostile litmus guillotine (`11` legacy controls + `pure_ones_2k_minus_1`, `shadow_8r_minus_5`, `cantor_3m_minus_1`, `Open_879->911` / `Open_1071->1079`, `unbalanced_e306`) with `cycle`, `orbit`, and `auto` modes.
- **`anomaly_lab.py`** — Counterexample-driven `+1` vs `-1` twin anomaly comparator (`--compare-twins`, `--eval-feature`).
- **`mutation_ledger.py`** — Auto-injected post-mortem constraint ledger (`log/mutation_constraints.jsonl`, seeded `MC-01`..`MC-08`).
- **`run_track_b.py`** — One-command runner combining `guillotine.py` + idempotent ledger recording.
- **`morphism_template.md`** — 1-page template for small-mechanism cross-domain translation (`Lucas/Digits`, etc.).

### 3-Stage Funnel
1. **Stage 1 — Seed / Morphism & 3-Sentence Object (`morphism_template.md`):**
   - Run `python3 -B math_harness/track_b/mutation_ledger.py --prompt-block` and `anomaly_lab.py --compare-twins` FIRST.
   - Compress seed into:
     - *New object / coordinate* (≤ 3 sentences),
     - *Exact integer/rational observable* `Φ(x, w)` (zero floats),
     - *Explicit clearance of all active `MC-*` constraints*.
2. **Stage 2 — 60-Second 16-World Hostile Litmus Guillotine (`run_track_b.py`):**
   - Run `python3 -B math_harness/track_b/run_track_b.py --eval-script <cand.py> --id <id> --family <fam> --mode auto --record`.
   - **Auto-KILL rule:** Any failure on the 16 hostile worlds immediately logs `KILL` + exact witness into `log/mutation_constraints.jsonl`. No further tokens spent!
3. **Stage 3 — Dual-Family Socratic Mutation (`Gemini Neon High ↔ Codex gpt-6.3-astra high`):**
   - Only `SURVIVES_TO_STAGE3` objects enter a capped 2-turn adversarial ping-pong: Prover gives exact proof sketch; Critic attacks with the hardest counterexample (unbalanced amplitude, non-periodic tail, sign reflection).
   - **Graduation:** An object that survives Stage 3 graduates directly into **Track A** as a new Lean 4.37.1 campaign!

---

## Mandatory Output Contract (Both Tracks)
- Zero hype adjectives ("şaşırtıcı keşif", "büyük buluş", "devrimsel zafer").
- Every report ends with:
  - `## 1-Sentence Referee Critique`
  - `## Not excluded:`
