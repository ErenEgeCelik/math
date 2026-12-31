/- Frozen standalone challenge for Campaign #34 (collatz_raney_multitile_e3). -/
import Init

namespace RaneyE3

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

def Tile12 (k eSum : Nat) (T : Word) : Prop :=
  T.length = k ∧ E T = eSum ∧ ∀ e ∈ T, e = 1 ∨ e = 2

def Tile123 (k eSum : Nat) (T : Word) : Prop :=
  T.length = k ∧ E T = eSum ∧ ∀ e ∈ T, e = 1 ∨ e = 2 ∨ e = 3

abbrev T17 := Tile12 17 27

abbrev T12 := Tile12 12 19

abbrev T17_123 := Tile123 17 27

abbrev T12_123 := Tile123 12 19

abbrev C8_123 := Tile123 8 13

abbrev E4_123 := Tile123 4 6

abbrev A7_123 := Tile123 7 11

def F123 (k eSum : Nat) : Nat :=
  let d := eSum - k
  let c := d / 2
  if d % 2 = 0 then 6 * 8 ^ c * 3 ^ (k - c)
  else 28 * 8 ^ c * 3 ^ (k - c - 1)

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

def NoCyclicQuad (P : Word → Prop) (ts : List Word) : Prop :=
  ∀ u v T1 T2 T3 T4 rest, ts = u ++ v → v ++ u = T1 :: T2 :: T3 :: T4 :: rest →
    ¬ (P T1 ∧ P T2 ∧ P T3 ∧ P T4)

theorem B_append : ∀ u v : Word, B (u ++ v) = 3 ^ v.length * B u + 2 ^ E u * B v := by
  sorry

theorem B_le_max_12 :
    ∀ T : Word, (∀ e ∈ T, e = 1 ∨ e = 2) →
      B T + 3 ^ T.length + 2 ^ E T ≤ 2 * 4 ^ (E T - T.length) * 3 ^ (2 * T.length - E T) := by
  sorry

theorem B_le_max_123 :
    ∀ T : Word, (∀ e ∈ T, e = 1 ∨ e = 2 ∨ e = 3) →
      5 * B T + 3 ^ T.length + 5 * 2 ^ E T ≤ F123 T.length (E T) := by
  sorry

theorem tile_cycle_rotate_max {d : Int} {ts : List Word} {x : Nat}
    (hx : OddPos x) (hc : TileWalk d ts x x) :
    ∃ u v M, ts = u ++ v ∧ OddPos M ∧ TileWalkBounded d M (v ++ u) M M := by
  sorry

theorem raney_forward_contracting {rs p q : List Word} {M : Nat}
    (hM : OddPos M) (hb : TileWalkBounded 1 M rs M M)
    (hsplit : rs = p ++ q) (hne : p.flatten ≠ []) :
    3 ^ p.flatten.length < 2 ^ E p.flatten := by
  sorry

theorem raney_backward_bound {rs u v : List Word} {M : Nat}
    (hM : OddPos M) (hb : TileWalkBounded 1 M rs M M) (hsplit : rs = u ++ v) :
    ∃ z, OddPos z ∧ z ≤ M ∧ Walk 1 v.flatten z M ∧
      2 ^ E v.flatten * M ≤ 3 ^ v.flatten.length * M + B v.flatten := by
  sorry

theorem raney_periodic_two_tile {rs : List Word} {M : Nat}
    (hne : rs ≠ []) (hM : OddPos M) (hb : TileWalkBounded 1 M rs M M) :
    ∃ T0 T1 z1 z2, T0 ∈ rs ∧ T1 ∈ rs ∧ OddPos z1 ∧ OddPos z2 ∧
      Walk 1 T0 M z1 ∧ Walk 1 T1 z1 z2 ∧
      (T0 ≠ [] → 3 ^ T0.length < 2 ^ E T0) ∧
      ((T0 ++ T1) ≠ [] → 3 ^ (T0 ++ T1).length < 2 ^ E (T0 ++ T1)) := by
  sorry

theorem raney_periodic_three_tile {rs : List Word} {M : Nat}
    (hne : rs ≠ []) (hM : OddPos M) (hb : TileWalkBounded 1 M rs M M) :
    ∃ T0 T1 T2 z1 z2 z3, T0 ∈ rs ∧ T1 ∈ rs ∧ T2 ∈ rs ∧
      OddPos z1 ∧ OddPos z2 ∧ OddPos z3 ∧
      Walk 1 T0 M z1 ∧ Walk 1 T1 z1 z2 ∧ Walk 1 T2 z2 z3 ∧
      (T0 ≠ [] → 3 ^ T0.length < 2 ^ E T0) ∧
      ((T0 ++ T1) ≠ [] → 3 ^ (T0 ++ T1).length < 2 ^ E (T0 ++ T1)) ∧
      ((T0 ++ T1 ++ T2) ≠ [] → 3 ^ (T0 ++ T1 ++ T2).length < 2 ^ E (T0 ++ T1 ++ T2)) := by
  sorry

theorem no_T17_twoTile_walk_le_57181 :
    ∀ {T0 T1 : Word} {x z1 z2 : Nat},
      T17 T0 → (T17 T1 ∨ T12 T1) → OddPos x → x ≤ 57181 →
      Walk 1 T0 x z1 → Walk 1 T1 z1 z2 → False := by
  sorry

theorem no_T17_T12_cycle_of_ceiling_57181 (ts : List Word)
    (hne : ts ≠ [])
    (hmem : ∀ T ∈ ts, T17 T ∨ T12 T)
    (hceil : ∀ u v, ts = u ++ v →
      ∃ pre suf, v ++ u = pre ++ suf ∧
        3 ^ suf.flatten.length < 2 ^ E suf.flatten ∧
        B suf.flatten < 57182 * (2 ^ E suf.flatten - 3 ^ suf.flatten.length)) :
    ¬ Cycle 1 ts.flatten := by
  sorry

theorem no_T17_T12_123_burst2_cycle (ts : List Word)
    (hne : ts ≠ [])
    (hmem : ∀ T ∈ ts, T17_123 T ∨ T12_123 T)
    (hno3 : NoCyclicTriple T12_123 ts) :
    ¬ Cycle 1 ts.flatten := by
  sorry

theorem sign_asymmetry_C8_E4_123 :
    (∃ T, E4_123 T ∧ Cycle (-1) T) ∧
    (∀ ts : List Word, ts ≠ [] →
      (∀ T ∈ ts, C8_123 T ∨ E4_123 T) →
      NoCyclicPair E4_123 ts → NoCyclicABA E4_123 C8_123 ts →
      ¬ Cycle 1 ts.flatten) := by
  sorry

theorem no_C8_A7_123_burst3_cycle (ts : List Word)
    (hne : ts ≠ [])
    (hmem : ∀ T ∈ ts, C8_123 T ∨ A7_123 T)
    (hno4 : NoCyclicQuad A7_123 ts) :
    ¬ Cycle 1 ts.flatten := by
  sorry

theorem T17_T12_123_r3_e3_phase_transition_witness :
    let T17w : Word := [3, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 1, 1]
    let T12w : Word := [3, 1, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2]
    let x0 := 4046843444573439903412349259071133
    let x1 := 3893748090175505687276833053897149
    let x2 := 3946871526319429241089033956520381
    let x3 := 4000719739568183508517450895094205
    let x4 := 4055302618247709297084851496009373
    let x5 := 3901887246480852015332528554092689
    T17_123 T17w ∧ T12_123 T12w ∧ (3 ∈ T17w) ∧ (3 ∈ T12w) ∧
    Walk 1 T17w x0 x1 ∧ Walk 1 T12w x1 x2 ∧ Walk 1 T12w x2 x3 ∧
    Walk 1 T12w x3 x4 ∧ Walk 1 T17w x4 x5 ∧
    x0 < x4 ∧ x1 < x4 ∧ x2 < x4 ∧ x3 < x4 ∧ x5 < x4 := by
  sorry

theorem C8_A7_123_r4_e3_phase_transition_witness :
    let C8w : Word := [3, 1, 1, 2, 1, 2, 1, 2]
    let A7w : Word := [3, 1, 1, 2, 1, 1, 2]
    let x0 := 767539364049063817661
    let x1 := 614724825137439905725
    let x2 := 656446871374795446205
    let x3 := 701000638523768379325
    let x4 := 748578318579824924605
    let x5 := 799385147819373588925
    let x6 := 640230219097034926387
    C8_123 C8w ∧ A7_123 A7w ∧ (3 ∈ C8w) ∧ (3 ∈ A7w) ∧
    Walk 1 C8w x0 x1 ∧ Walk 1 A7w x1 x2 ∧ Walk 1 A7w x2 x3 ∧
    Walk 1 A7w x3 x4 ∧ Walk 1 A7w x4 x5 ∧ Walk 1 C8w x5 x6 ∧
    x0 < x5 ∧ x1 < x5 ∧ x2 < x5 ∧ x3 < x5 ∧ x4 < x5 ∧ x6 < x5 := by
  sorry

end RaneyE3
