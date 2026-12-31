# Track B — Small-Mechanism Morphism Template

> Translate a **small, working mechanism** from an external paper/repo (`Principia`, `constantterm/gln`, `openai/math`, `Palomar`) — NOT an entire heavyweight theorem — into a falsifiable zero-float Collatz observable and feed it straight into the 16-world guillotine.

## 1. External Seed (Exact Source)
- **Source & Location:** `<repo/paper URL, commit/note ID, exact file & lines>`
- **Core Small Mechanism (≤ 2 sentences):** `<what exact finite/algebraic/combinatorial trick works there?>`

## 2. Candidate Collatz Object (≤ 3 Sentences)
- **Coordinate / Observable `Φ`:** `<exact integer or rational formula — zero floats>`
- **Target Wall:** `cycle (D | B)` | `descent (c_* > 0 / 99.901% -> 100%)` | `basin merging (+1 vs -1)`
- **Why `+1` ≠ `-1`:** `<exact mechanism intended to break sign reflection>`

## 3. Pre-Flight Mutation Constraint Check
Run `python3 -B math_harness/track_b/mutation_ledger.py --prompt-block` and confirm explicitly how `Φ` avoids every active `MC-*` constraint (`MC-01`..`MC-08` plus any later additions).

## 4. Guillotine Plugin Spec
Implement `<candidate.py>` exposing pure-stdlib exact `int`/`Fraction` functions:
- `check_cycle(world: dict) -> tuple[bool, str]` (Cycle mode: `True` = rejects false/open world, `False` = blind)
- and/or `check_orbit(seed: dict) -> tuple[bool, str]` (Orbit/Descent mode: `True` = invariant holds on seed, `False` = invariant fails/breaks; guillotine enforces `must_hold` vs `must_break`!)
- optional `feature(x: int, sign: int, steps: int) -> Fraction` for `anomaly_lab.py --eval-feature`.

Run:
```sh
python3 -B math_harness/track_b/run_track_b.py \
  --eval-script <candidate.py> --id <id> --family <fam> --mode auto --record
```

## 5. Post-Mortem Rule (Mandatory)
- On `KILL`: cite exact failing world + exact integer witness, and propose 1 concrete constraint (auto-recorded by `--record`) for the next mutation round.
- On `SURVIVES_TO_STAGE3`: escalate to a capped 2-turn `Gemini Neon High ↔ Codex gpt-6.3-astra high` adversarial critique before writing ANY Lean.
- End every report with `## 1-Sentence Referee Critique` and `## Not excluded:`.
