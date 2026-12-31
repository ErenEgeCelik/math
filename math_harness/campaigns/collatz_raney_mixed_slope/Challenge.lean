/- Frozen standalone challenge for Campaign #32 (collatz_raney_mixed_slope).
   Pure core `import Init`. 10 target theorems cleared by blind critic audit:
   - Exact `B` append recurrence and `{1, 2}`-tile closed-form upper bound
   - Global-Max Raney cyclic shift, forward contracting forcing, and backward ceiling
   - Zero-`x_min` mixed-slope exclusions: `A_5 ∪ A_7` (cyclic gap ≥ 2) and
     strictly-critical-slope `T_{17,27} ∪ T_{12,19}` (max expanding burst r ≤ 2)
   - Exact `+1` vs `-1` `S_7` cycle-survival dichotomy
   - Both sharp phase-transition obstruction witnesses (`A_5 ∪ A_7` no `A_7^2`, `T_{17,27} ∪ T_{12,19}` at r = 3) -/
import Init

namespace RaneyMixedSlope

abbrev Word := List Nat

def E (w : Word) : Nat := w.sum

def B : Word → Nat
  | [] => 0
  | e :: t => 3 ^ t.length + 2 ^ e * B t

def OddPos (x : Nat) : Prop := 0 < x ∧ x % 2 = 1

def Valid (w : Word) : Prop := w ≠ [] ∧ ∀ e ∈ w, 0 < e

def Walk (d : Int) : Word → Nat → Nat → Prop
  | [], x, y => x = y
  | e :: t, x, y => ∃ z : Nat, OddPos z ∧
      3 * (x : Int) + d = (2 : Int) ^ e * (z : Int) ∧ Walk d t z y

def Cycle (d : Int) (w : Word) : Prop :=
  Valid w ∧ ∃ x : Nat, OddPos x ∧ Walk d w x x

/-- A tile in `{1, 2}^k` of total exponent sum `eSum`. -/
def Tile12 (k eSum : Nat) (T : Word) : Prop :=
  T.length = k ∧ E T = eSum ∧ ∀ e ∈ T, e = 1 ∨ e = 2

/-- An unrestricted positive-exponent tile of length `k` and sum `eSum`. -/
def TilePos (k eSum : Nat) (T : Word) : Prop :=
  T.length = k ∧ E T = eSum ∧ ∀ e ∈ T, 0 < e

abbrev A5 := Tile12 5 8
abbrev A7 := Tile12 7 11
abbrev T17 := Tile12 17 27
abbrev T12 := Tile12 12 19
abbrev S7 := TilePos 7 11

def TileWalk (d : Int) : List Word → Nat → Nat → Prop
  | [], x, y => x = y
  | T :: rest, x, y => ∃ z, OddPos z ∧ Walk d T x z ∧ TileWalk d rest z y

def TileWalkBounded (d : Int) (M : Nat) : List Word → Nat → Nat → Prop
  | [], x, y => x = y ∧ x ≤ M
  | T :: rest, x, y => x ≤ M ∧ ∃ z, OddPos z ∧ Walk d T x z ∧ TileWalkBounded d M rest z y

def NoCyclicPair (P : Word → Prop) (ts : List Word) : Prop :=
  ∀ u v T1 T2 rest, ts = u ++ v → v ++ u = T1 :: T2 :: rest → ¬ (P T1 ∧ P T2)

def NoCyclicABA (P Q : Word → Prop) (ts : List Word) : Prop :=
  ∀ u v T1 T2 T3 rest, ts = u ++ v → v ++ u = T1 :: T2 :: T3 :: rest → ¬ (P T1 ∧ Q T2 ∧ P T3)

def NoCyclicTriple (P : Word → Prop) (ts : List Word) : Prop :=
  ∀ u v T1 T2 T3 rest, ts = u ++ v → v ++ u = T1 :: T2 :: T3 :: rest → ¬ (P T1 ∧ P T2 ∧ P T3)

theorem B_append : ∀ u v : Word, B (u ++ v) = 3 ^ v.length * B u + 2 ^ E u * B v := by
  sorry

/-- Exact closed-form upper bound on `B(T)` for every tile `T ∈ {1, 2}^k` of sum `E`. -/
theorem B_le_max_12 :
    ∀ T : Word, (∀ e ∈ T, e = 1 ∨ e = 2) →
      B T + 3 ^ T.length + 2 ^ E T ≤ 2 * 4 ^ (E T - T.length) * 3 ^ (2 * T.length - E T) := by
  sorry

/-- Global-Max Cyclic Shift Lemma: every cyclic tile walk has a cyclic rotation `rs`
    starting and ending at its global tile-boundary maximum `M`. -/
theorem tile_cycle_rotate_max {d : Int} {ts : List Word} {x : Nat}
    (hx : OddPos x) (hc : TileWalk d ts x x) :
    ∃ u v M, ts = u ++ v ∧ OddPos M ∧ TileWalkBounded d M (v ++ u) M M := by
  sorry

/-- Forward Global-Max Raney Lemma for `3n + 1`:
    At the global tile-boundary maximum `M`, EVERY non-empty forward tile prefix `p`
    (with `p.flatten ≠ []`) is strictly contracting (`3^{|p|} < 2^{E(p)}`).
    Strictly uses `+1 > 0` (`B > 0`), and fails for `3n - 1`. -/
theorem raney_forward_contracting {rs p q : List Word} {M : Nat}
    (hM : OddPos M) (hb : TileWalkBounded 1 M rs M M)
    (hsplit : rs = p ++ q) (hne : p.flatten ≠ []) :
    3 ^ p.flatten.length < 2 ^ E p.flatten := by
  sorry

/-- Backward Global-Max Raney Lemma for `3n + 1`:
    For EVERY tile suffix `v` ending at the global tile-boundary maximum `M`,
    there exists an odd `z ≤ M` with `Walk 1 v.flatten z M`, giving
    `(2^{E(v)} - 3^{|v|}) * M ≤ B(v)`. -/
theorem raney_backward_bound {rs u v : List Word} {M : Nat}
    (hM : OddPos M) (hb : TileWalkBounded 1 M rs M M) (hsplit : rs = u ++ v) :
    ∃ z, OddPos z ∧ z ≤ M ∧ Walk 1 v.flatten z M ∧
      2 ^ E v.flatten * M ≤ 3 ^ v.flatten.length * M + B v.flatten := by
  sorry

/-- **Zero-`x_min` Mixed-Slope Theorem A (`no_A5_A7_gap2_cycle`):**
    No positive `3n + 1` cycle exists over any non-empty cyclic tile sequence `ts`
    in `A_5 ∪ A_7` with cyclic gap ≥ 2 between `A_7` tiles (no `A_7^2` and no `A_7 A_5 A_7`). -/
theorem no_A5_A7_gap2_cycle (ts : List Word)
    (hne : ts ≠ [])
    (hmem : ∀ T ∈ ts, A5 T ∨ A7 T)
    (hno2 : NoCyclicPair A7 ts)
    (hnoABA : NoCyclicABA A7 A5 ts) :
    ¬ Cycle 1 ts.flatten := by
  sorry

/-- **Zero-`x_min` Strictly-Critical-Slope Mixed-Slope Theorem B (`no_T17_T12_burst2_cycle`):**
    Every tile in `T_{17,27} ∪ T_{12,19}` has slope strictly `< 8/5`.
    With ZERO `x_min` assumption and ZERO spacing constraint (pure max burst `r ≤ 2`,
    i.e., `NoCyclicTriple T12 ts`), NO positive `3n + 1` cycle exists! -/
theorem no_T17_T12_burst2_cycle (ts : List Word)
    (hne : ts ≠ [])
    (hmem : ∀ T ∈ ts, T17 T ∨ T12 T)
    (hno3 : NoCyclicTriple T12 ts) :
    ¬ Cycle 1 ts.flatten := by
  sorry

/-- Exact `+1` vs `-1` cycle-survival dichotomy on `S_7 = TilePos 7 11`:
    `3n - 1` HAS an exact positive cycle (`x = 17`, `[1, 1, 1, 2, 1, 1, 4]`),
    whereas `3n + 1` forbids EVERY `S_7` cycle (`3^7 > 2^11`). -/
theorem sign_asymmetry_S7_3n_minus_1_vs_3n_plus_1 :
    (∃ w, S7 w ∧ Cycle (-1) w) ∧ (∀ w, S7 w → ¬ Cycle 1 w) := by
  sorry

/-- Honest Phase-Transition Obstruction #1 (`A_5 ∪ A_7` with NO `A_7^2`, without gap ≥ 2):
    Exact 4-boundary odd-to-odd local-max window `14785643 --A5--> 14034811 --A7--> 14987371 --A5--> 14226295`
    with all other boundaries strictly `< 14987371`. Proves `NoCyclicPair A7` alone does not suffice. -/
theorem A5_A7_no_A7sq_obstruction_witness :
    let T5 : Word := [1, 2, 2, 1, 2]
    let T7 : Word := [1, 2, 1, 2, 2, 1, 2]
    A5 T5 ∧ A7 T7 ∧
    Walk 1 T5 14785643 14034811 ∧
    Walk 1 T7 14034811 14987371 ∧
    Walk 1 T5 14987371 14226295 ∧
    14785643 < 14987371 ∧ 14034811 < 14987371 ∧ 14226295 < 14987371 := by
  sorry

/-- Honest Phase-Transition Obstruction #2 (`T_{17,27} ∪ T_{12,19}` at `r = 3`):
    Exact 6-boundary odd-to-odd local-max window `x_0 --T17--> x_1 --T12--> x_2 --T12--> x_3 --T12--> x_max --T17--> x_5`
    with all other 5 tile boundaries strictly `< x_max`. Proves `r ≤ 2` (`NoCyclicTriple T12`)
    is the exact sharp burst phase transition for `T_{17,27} ∪ T_{12,19}`. -/
theorem T17_T12_r3_phase_transition_witness :
    let T17w : Word := [2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1]
    let T12w : Word := [2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1]
    let x0 := 3301729825066168839250243270818617
    let x1 := 3176822720401037705587574942284601
    let x2 := 3220164953904433973875363187604281
    let x3 := 3264098516975262251873582625930041
    let x4 := 3308631477279377644344231842626361
    let x5 := 3183463277539533566900865199167725
    T17 T17w ∧ T12 T12w ∧
    Walk 1 T17w x0 x1 ∧ Walk 1 T12w x1 x2 ∧ Walk 1 T12w x2 x3 ∧
    Walk 1 T12w x3 x4 ∧ Walk 1 T17w x4 x5 ∧
    x0 < x4 ∧ x1 < x4 ∧ x2 < x4 ∧ x3 < x4 ∧ x5 < x4 := by
  sorry

end RaneyMixedSlope
