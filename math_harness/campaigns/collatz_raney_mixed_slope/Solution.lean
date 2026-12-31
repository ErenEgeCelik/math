/- Verified standalone solution for Campaign #32 (collatz_raney_mixed_slope).
   Pure core `import Init`. All 10 target theorems proved end-to-end. -/
import Init

namespace RaneyMixedSlope

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1000000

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

-- ============================================================================
-- 1. Basic Algebraic Identities for `Walk`, `E`, `B`
-- ============================================================================

private theorem E_append (u v : Word) : E (u ++ v) = E u + E v := by
  simp [E, List.sum_append]

private theorem B_append_aux : ∀ u v : Word, B (u ++ v) = 3 ^ v.length * B u + 2 ^ E u * B v
  | [], v => by simp [B, E]
  | e :: u, v => by
      have ih := B_append_aux u v
      simp only [List.cons_append, B, E, List.sum_cons, List.length_append, ih]
      rw [Nat.pow_add, Nat.pow_add]
      grind

theorem B_append : ∀ u v : Word, B (u ++ v) = 3 ^ v.length * B u + 2 ^ E u * B v :=
  B_append_aux

private theorem B_pos_of_ne_nil : ∀ {w : Word}, w ≠ [] → 0 < B w
  | [], h => False.elim (h rfl)
  | _ :: t, _ => by
      simp only [B]
      have h3 : 0 < 3 ^ t.length := Nat.pow_pos (by decide)
      omega

private theorem walk_append_split {d : Int} :
    ∀ u v x y, OddPos x → Walk d (u ++ v) x y →
      ∃ z, OddPos z ∧ Walk d u x z ∧ Walk d v z y
  | [], _, x, y, hx, h => ⟨x, hx, rfl, h⟩
  | e :: u, v, x, y, _, ⟨z1, hz1, hstep, hrest⟩ => by
      obtain ⟨z, hz, hu, hv⟩ := walk_append_split u v z1 y hz1 hrest
      exact ⟨z, hz, ⟨z1, hz1, hstep, hu⟩, hv⟩

private theorem walk_append_intro {d : Int} :
    ∀ u v x z y, Walk d u x z → Walk d v z y → Walk d (u ++ v) x y
  | [], _, x, _, _, h1, h2 => by simpa [Walk] using h1.symm ▸ h2
  | e :: u, v, x, z, y, ⟨z1, hz1, hstep, hrest⟩, hv =>
      ⟨z1, hz1, hstep, walk_append_intro u v z1 z y hrest hv⟩

private theorem step1_nat {x z e : Nat} (h : 3 * (x : Int) + 1 = (2 : Int) ^ e * (z : Int)) :
    3 * x + 1 = 2 ^ e * z := by
  have hcast : ((3 * x + 1 : Nat) : Int) = ((2 ^ e * z : Nat) : Int) := by
    simpa [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] using h
  exact Int.ofNat.inj hcast

private theorem walk1_eq :
    ∀ w x y, Walk 1 w x y → 2 ^ E w * y = 3 ^ w.length * x + B w
  | [], x, y, h => by simp [Walk, E, B] at h ⊢; omega
  | e :: t, x, y, ⟨z, _, hstep, hrest⟩ => by
      have ih := walk1_eq t z y hrest
      have hs := step1_nat hstep
      simp only [E, List.sum_cons, List.length_cons, B] at ih ⊢
      rw [Nat.pow_add, Nat.mul_assoc, ih, Nat.mul_add, ← Nat.mul_assoc,
          Nat.mul_comm (2 ^ e) (3 ^ t.length), Nat.mul_assoc, ← hs,
          Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (3 ^ t.length) 3]
      omega

private theorem len_le_sum_12 :
    ∀ T : Word, (∀ e ∈ T, e = 1 ∨ e = 2) → T.length ≤ E T ∧ E T ≤ 2 * T.length
  | [], _ => by simp [E]
  | e :: t, h => by
      have he : e = 1 ∨ e = 2 := h e (List.mem_cons_self ..)
      have ih := len_le_sum_12 t (fun a ha => h a (List.mem_cons_of_mem e ha))
      simp only [List.length_cons, E, List.sum_cons] at ih ⊢
      omega

private theorem B_le_max_12_aux :
    ∀ T : Word, (∀ e ∈ T, e = 1 ∨ e = 2) →
      B T + 3 ^ T.length + 2 ^ E T ≤ 2 * 4 ^ (E T - T.length) * 3 ^ (2 * T.length - E T)
  | [], _ => by decide
  | e :: t, h => by
      have he : e = 1 ∨ e = 2 := h e (List.mem_cons_self ..)
      have ht : ∀ a ∈ t, a = 1 ∨ a = 2 := fun a ha => h a (List.mem_cons_of_mem e ha)
      have ih := B_le_max_12_aux t ht
      have ⟨hle, hge⟩ := len_le_sum_12 t ht
      rcases he with rfl | rfl
      · have h1 : E (1 :: t) - (1 :: t).length = E t - t.length := by
          simp only [E, List.sum_cons, List.length_cons]; omega
        have h2 : 2 * (1 :: t).length - E (1 :: t) = (2 * t.length - E t) + 1 := by
          simp only [E, List.sum_cons, List.length_cons] at hle hge ⊢; omega
        have h34 : 3 ^ (E t - t.length) ≤ 4 ^ (E t - t.length) := Nat.pow_le_pow_left (by decide) _
        have h3k : 3 ^ t.length ≤ 4 ^ (E t - t.length) * 3 ^ (2 * t.length - E t) := by
          have hadd : (E t - t.length) + (2 * t.length - E t) = t.length := by omega
          calc 3 ^ t.length = 3 ^ ((E t - t.length) + (2 * t.length - E t)) := by rw [hadd]
            _ = 3 ^ (E t - t.length) * 3 ^ (2 * t.length - E t) := Nat.pow_add _ _ _
            _ ≤ 4 ^ (E t - t.length) * 3 ^ (2 * t.length - E t) := Nat.mul_le_mul_right _ h34
        rw [h1, h2]
        have hL : B (1 :: t) + 3 ^ (1 :: t).length + 2 ^ E (1 :: t) =
            2 * (B t + 3 ^ t.length + 2 ^ E t) + 2 * 3 ^ t.length := by
          simp only [B, E, List.sum_cons, List.length_cons, Nat.pow_succ, Nat.pow_add]
          omega
        have hR : 2 * 4 ^ (E t - t.length) * 3 ^ ((2 * t.length - E t) + 1) =
            2 * (2 * 4 ^ (E t - t.length) * 3 ^ (2 * t.length - E t)) +
            2 * (4 ^ (E t - t.length) * 3 ^ (2 * t.length - E t)) := by
          rw [Nat.pow_succ]; grind
        rw [hL, hR]; omega
      · have h1 : E (2 :: t) - (2 :: t).length = (E t - t.length) + 1 := by
          simp only [E, List.sum_cons, List.length_cons] at hle hge ⊢; omega
        have h2 : 2 * (2 :: t).length - E (2 :: t) = 2 * t.length - E t := by
          simp only [E, List.sum_cons, List.length_cons]; omega
        rw [h1, h2]
        have hL : B (2 :: t) + 3 ^ (2 :: t).length + 2 ^ E (2 :: t) =
            4 * (B t + 3 ^ t.length + 2 ^ E t) := by
          simp only [B, E, List.sum_cons, List.length_cons, Nat.pow_succ, Nat.pow_add]
          omega
        have hR : 2 * 4 ^ ((E t - t.length) + 1) * 3 ^ (2 * t.length - E t) =
            4 * (2 * 4 ^ (E t - t.length) * 3 ^ (2 * t.length - E t)) := by
          rw [Nat.pow_succ]; grind
        rw [hL, hR]; omega

/-- Exact closed-form upper bound on `B(T)` for every tile `T ∈ {1, 2}^k` of sum `E`. -/
theorem B_le_max_12 :
    ∀ T : Word, (∀ e ∈ T, e = 1 ∨ e = 2) →
      B T + 3 ^ T.length + 2 ^ E T ≤ 2 * 4 ^ (E T - T.length) * 3 ^ (2 * T.length - E T) :=
  B_le_max_12_aux

private theorem B_bound_A5 {T : Word} (h : A5 T) : B T ≤ 653 := by
  have hb := B_le_max_12 T h.2.2
  rw [h.1, h.2.1] at hb; omega

private theorem B_bound_A7 {T : Word} (h : A7 T) : B T ≤ 9589 := by
  have hb := B_le_max_12 T h.2.2
  rw [h.1, h.2.1] at hb; omega

private theorem B_bound_T17 {T : Word} (h : T17 T) : B T ≤ 4323113533 := by
  have hb := B_le_max_12 T h.2.2
  rw [h.1, h.2.1] at hb; omega

private theorem B_bound_T12 {T : Word} (h : T12 T) : B T ≤ 6906895 := by
  have hb := B_le_max_12 T h.2.2
  rw [h.1, h.2.1] at hb; omega

-- ============================================================================
-- 2. Global-Max Raney Cyclic Shift Framework on Arbitrary Tile Lists
-- ============================================================================

def TileWalk (d : Int) : List Word → Nat → Nat → Prop
  | [], x, y => x = y
  | T :: rest, x, y => ∃ z, OddPos z ∧ Walk d T x z ∧ TileWalk d rest z y

def TileWalkBounded (d : Int) (M : Nat) : List Word → Nat → Nat → Prop
  | [], x, y => x = y ∧ x ≤ M
  | T :: rest, x, y => x ≤ M ∧ ∃ z, OddPos z ∧ Walk d T x z ∧ TileWalkBounded d M rest z y

private theorem tileWalk_of_walk_flatten {d : Int} :
    ∀ ts x y, OddPos x → Walk d ts.flatten x y → TileWalk d ts x y
  | [], x, y, _, h => h
  | T :: rest, x, y, hx, h => by
      simp only [List.flatten_cons] at h
      obtain ⟨z, hz, hT, hrest⟩ := walk_append_split T rest.flatten x y hx h
      exact ⟨z, hz, hT, tileWalk_of_walk_flatten rest z y hz hrest⟩

private theorem tileWalkBounded_mono {d : Int} {M1 M2 : Nat} (hle : M1 ≤ M2) :
    ∀ {ts x y}, TileWalkBounded d M1 ts x y → TileWalkBounded d M2 ts x y
  | [], _, _, ⟨hxy, hx⟩ => ⟨hxy, Nat.le_trans hx hle⟩
  | _ :: _, _, _, ⟨hx, z, hz, hT, hrest⟩ =>
      ⟨Nat.le_trans hx hle, z, hz, hT, tileWalkBounded_mono hle hrest⟩

private theorem tileWalkBounded_append_intro {d : Int} {M : Nat} :
    ∀ {ts1 ts2 x z y},
      TileWalkBounded d M ts1 x z → TileWalkBounded d M ts2 z y →
      TileWalkBounded d M (ts1 ++ ts2) x y
  | [], _, _, _, _, ⟨hxz, _⟩, h2 => by simpa [hxz] using h2
  | _ :: _, _, _, _, _, ⟨hx, z1, hz1, hT, hrest⟩, h2 =>
      ⟨hx, z1, hz1, hT, tileWalkBounded_append_intro hrest h2⟩

private theorem tileWalkBounded_append_split {d : Int} {M : Nat} :
    ∀ ts1 ts2 x y, OddPos x → TileWalkBounded d M (ts1 ++ ts2) x y →
      ∃ z, OddPos z ∧ z ≤ M ∧ TileWalkBounded d M ts1 x z ∧ TileWalkBounded d M ts2 z y
  | [], _, x, y, hx, h => by
      have hxM : x ≤ M := by
        cases ‹List Word› with
        | nil => exact h.2
        | cons _ _ => exact h.1
      exact ⟨x, hx, hxM, ⟨rfl, hxM⟩, h⟩
  | T :: ts1, ts2, x, y, _, ⟨hxM, z1, hz1, hT, hrest⟩ => by
      obtain ⟨z, hz, hzM, h1, h2⟩ := tileWalkBounded_append_split ts1 ts2 z1 y hz1 hrest
      exact ⟨z, hz, hzM, ⟨hxM, z1, hz1, hT, h1⟩, h2⟩

private theorem walk_flatten_of_tileWalkBounded {d : Int} {M : Nat} :
    ∀ {ts x y}, TileWalkBounded d M ts x y → Walk d ts.flatten x y
  | [], _, _, ⟨hxy, _⟩ => hxy
  | T :: _, x, y, ⟨_, z, _, hT, hrest⟩ => by
      simp only [List.flatten_cons]
      exact walk_append_intro T _ x z y hT (walk_flatten_of_tileWalkBounded hrest)

/-- Every finite `TileWalk` splits at a global tile-boundary maximum `M`. -/
private theorem tileWalk_split_max {d : Int} :
    ∀ {ts x y}, OddPos x → TileWalk d ts x y →
      ∃ ts1 ts2 M, ts = ts1 ++ ts2 ∧ OddPos M ∧
        TileWalkBounded d M ts1 x M ∧ TileWalkBounded d M ts2 M y
  | [], x, y, hx, hxy => ⟨[], [], x, rfl, hx, ⟨rfl, Nat.le_refl x⟩, ⟨hxy, Nat.le_refl x⟩⟩
  | T :: rest, x, y, hx, ⟨z, hz, hT, hrest⟩ => by
      obtain ⟨r1, r2, M', hEq, hM', hr1, hr2⟩ := tileWalk_split_max hz hrest
      by_cases hxM : x ≤ M'
      · refine ⟨T :: r1, r2, M', by simp [hEq], hM', ⟨hxM, z, hz, hT, hr1⟩, hr2⟩
      · have hle : M' ≤ x := by omega
        have hall : TileWalkBounded d x rest z y := by
          rw [hEq]
          exact tileWalkBounded_append_intro (tileWalkBounded_mono hle hr1) (tileWalkBounded_mono hle hr2)
        exact ⟨[], T :: rest, x, rfl, hx, ⟨rfl, Nat.le_refl x⟩, ⟨Nat.le_refl x, z, hz, hT, hall⟩⟩

/-- Global-Max Cyclic Shift Lemma: every cyclic tile walk has a cyclic rotation `rs`
    starting and ending at its global tile-boundary maximum `M`. -/
theorem tile_cycle_rotate_max {d : Int} {ts : List Word} {x : Nat}
    (hx : OddPos x) (hc : TileWalk d ts x x) :
    ∃ u v M, ts = u ++ v ∧ OddPos M ∧ TileWalkBounded d M (v ++ u) M M := by
  obtain ⟨u, v, M, hEq, hM, hu, hv⟩ := tileWalk_split_max hx hc
  exact ⟨u, v, M, hEq, hM, tileWalkBounded_append_intro hv hu⟩

/-- Forward Global-Max Raney Lemma for `3n + 1`:
    At the global tile-boundary maximum `M`, EVERY non-empty forward tile prefix `p`
    (with `p.flatten ≠ []`) is strictly contracting (`3^{|p|} < 2^{E(p)}`).
    Strictly uses `+1 > 0` (`B > 0`), and fails for `3n - 1`. -/
theorem raney_forward_contracting {rs p q : List Word} {M : Nat}
    (hM : OddPos M) (hb : TileWalkBounded 1 M rs M M)
    (hsplit : rs = p ++ q) (hne : p.flatten ≠ []) :
    3 ^ p.flatten.length < 2 ^ E p.flatten := by
  rw [hsplit] at hb
  obtain ⟨z, _, hzM, hp, _⟩ := tileWalkBounded_append_split p q M M hM hb
  have hw := walk_flatten_of_tileWalkBounded hp
  have heq := walk1_eq p.flatten M z hw
  have hB : 0 < B p.flatten := B_pos_of_ne_nil hne
  have h1 : 3 ^ p.flatten.length * M < 2 ^ E p.flatten * M := by
    calc 3 ^ p.flatten.length * M
        < 3 ^ p.flatten.length * M + B p.flatten := by omega
      _ = 2 ^ E p.flatten * z := heq.symm
      _ ≤ 2 ^ E p.flatten * M := Nat.mul_le_mul_left _ hzM
  exact Nat.lt_of_mul_lt_mul_right h1

/-- Backward Global-Max Raney Lemma for `3n + 1`:
    For EVERY tile suffix `v` ending at the global tile-boundary maximum `M`,
    there exists an odd `z ≤ M` with `Walk 1 v.flatten z M`, giving
    `(2^{E(v)} - 3^{|v|}) * M ≤ B(v)`. -/
theorem raney_backward_bound {rs u v : List Word} {M : Nat}
    (hM : OddPos M) (hb : TileWalkBounded 1 M rs M M) (hsplit : rs = u ++ v) :
    ∃ z, OddPos z ∧ z ≤ M ∧ Walk 1 v.flatten z M ∧
      2 ^ E v.flatten * M ≤ 3 ^ v.flatten.length * M + B v.flatten := by
  rw [hsplit] at hb
  obtain ⟨z, hz, hzM, _, hv⟩ := tileWalkBounded_append_split u v M M hM hb
  have hw := walk_flatten_of_tileWalkBounded hv
  have heq := walk1_eq v.flatten z M hw
  have hle : 2 ^ E v.flatten * M ≤ 3 ^ v.flatten.length * M + B v.flatten := by
    rw [heq]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hzM) _
  exact ⟨z, hz, hzM, hw, hle⟩

-- ============================================================================
-- 3. Deterministic Syracuse Checkers (2-Adic Residue Forcing for Small x)
-- ============================================================================

def checkTile12Aux (targetE : Nat) : Nat → Nat → Nat → Bool
  | 0, s, _ => decide (s = targetE)
  | n + 1, s, x =>
      let v := 3 * x + 1
      if v % 4 = 2 then checkTile12Aux targetE n (s + 1) (v / 2)
      else if v % 8 = 4 then checkTile12Aux targetE n (s + 2) (v / 4)
      else false

def allNoTile12 (k targetE : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => (!checkTile12Aux targetE k 0 (2 * n + 1)) && allNoTile12 k targetE n

private theorem checkTile12Aux_of_walk (targetE : Nat) :
    ∀ {T : Word} {s x y : Nat},
      (∀ e ∈ T, e = 1 ∨ e = 2) → Walk 1 T x y → s + E T = targetE →
      checkTile12Aux targetE T.length s x = true
  | [], s, _, _, _, _, hsum => by
      simp [E] at hsum; simp [checkTile12Aux, hsum]
  | e :: t, s, x, y, h12, ⟨z, hz, hstep, hrest⟩, hsum => by
      have he : e = 1 ∨ e = 2 := h12 e (List.mem_cons_self ..)
      have ht : ∀ a ∈ t, a = 1 ∨ a = 2 := fun a ha => h12 a (List.mem_cons_of_mem e ha)
      have hs := step1_nat hstep
      have hzodd : z % 2 = 1 := hz.2
      have hsum' : s + e + E t = targetE := by
        simpa [E, List.sum_cons, Nat.add_assoc] using hsum
      rcases he with rfl | rfl
      · have hmod4 : (3 * x + 1) % 4 = 2 := by omega
        have hdiv2 : (3 * x + 1) / 2 = z := by omega
        simp only [List.length_cons, checkTile12Aux, hmod4, ↓reduceIte, hdiv2]
        exact checkTile12Aux_of_walk targetE ht hrest hsum'
      · have hmod4 : ¬ ((3 * x + 1) % 4 = 2) := by omega
        have hmod8 : (3 * x + 1) % 8 = 4 := by omega
        have hdiv4 : (3 * x + 1) / 4 = z := by omega
        simp only [List.length_cons, checkTile12Aux, hmod4, ↓reduceIte, hmod8, hdiv4]
        exact checkTile12Aux_of_walk targetE ht hrest hsum'

private theorem allNoTile12_sound {k targetE : Nat} :
    ∀ {N n : Nat}, allNoTile12 k targetE N = true → n < N →
      checkTile12Aux targetE k 0 (2 * n + 1) = false
  | 0, _, _, hn => by omega
  | N + 1, n, hall, hn => by
      simp only [allNoTile12, Bool.and_eq_true, Bool.not_eq_true'] at hall
      by_cases hEq : n = N
      · subst hEq; exact hall.1
      · exact allNoTile12_sound hall.2 (by omega)

private theorem no_A5_walk_le_50 :
    ∀ {T : Word} {x y : Nat}, A5 T → OddPos x → x ≤ 50 → ¬ Walk 1 T x y := by
  intro T x y hT hx hle hw
  have hcheck : checkTile12Aux 8 5 0 x = true := by
    have h1 := checkTile12Aux_of_walk 8 hT.2.2 hw (by rw [hT.2.1])
    simpa [hT.1] using h1
  have hfalse : checkTile12Aux 8 5 0 (2 * (x / 2) + 1) = false :=
    allNoTile12_sound (N := 26) (by decide) (by omega)
  have hxEq : 2 * (x / 2) + 1 = x := by have := hx.2; omega
  rw [hxEq, hcheck] at hfalse
  exact Bool.noConfusion hfalse

private theorem no_T17_walk_le_5231 :
    ∀ {T : Word} {x y : Nat}, T17 T → OddPos x → x ≤ 5231 → ¬ Walk 1 T x y := by
  intro T x y hT hx hle hw
  have hcheck : checkTile12Aux 27 17 0 x = true := by
    have h1 := checkTile12Aux_of_walk 27 hT.2.2 hw (by rw [hT.2.1])
    simpa [hT.1] using h1
  have hfalse : checkTile12Aux 27 17 0 (2 * (x / 2) + 1) = false :=
    allNoTile12_sound (N := 2616) (by decide) (by omega)
  have hxEq : 2 * (x / 2) + 1 = x := by have := hx.2; omega
  rw [hxEq, hcheck] at hfalse
  exact Bool.noConfusion hfalse

-- ============================================================================
-- 4. Cyclic Forbidden-Factor Predicates (Rotation-Invariant)
-- ============================================================================

def NoCyclicPair (P : Word → Prop) (ts : List Word) : Prop :=
  ∀ u v T1 T2 rest, ts = u ++ v → v ++ u = T1 :: T2 :: rest → ¬ (P T1 ∧ P T2)

def NoCyclicABA (P Q : Word → Prop) (ts : List Word) : Prop :=
  ∀ u v T1 T2 T3 rest, ts = u ++ v → v ++ u = T1 :: T2 :: T3 :: rest → ¬ (P T1 ∧ Q T2 ∧ P T3)

def NoCyclicTriple (P : Word → Prop) (ts : List Word) : Prop :=
  ∀ u v T1 T2 T3 rest, ts = u ++ v → v ++ u = T1 :: T2 :: T3 :: rest → ¬ (P T1 ∧ P T2 ∧ P T3)

private theorem rot_rot_is_rot {α : Type} {ts rs a b : List α}
    (h1 : ∃ u v, ts = u ++ v ∧ rs = v ++ u) (h2 : rs = a ++ b) :
    ∃ u' v', ts = u' ++ v' ∧ b ++ a = v' ++ u' := by
  obtain ⟨u, v, rfl, hrs⟩ := h1
  have hEq : v ++ u = a ++ b := hrs.symm.trans h2
  by_cases hav : a.length ≤ v.length
  · let d := v.drop a.length
    have hv : v = a ++ d := by
      have ht : v.take a.length = a := by
        have htake := congrArg (List.take a.length) hEq
        rw [List.take_append_of_le_length hav, List.take_left] at htake
        exact htake
      calc v = v.take a.length ++ d := (List.take_append_drop a.length v).symm
        _ = a ++ d := by rw [ht]
    have hb : b = d ++ u := by
      have hdrop := congrArg (List.drop a.length) hEq
      rw [List.drop_append_of_le_length hav, List.drop_left] at hdrop
      exact hdrop.symm
    refine ⟨u ++ a, d, ?_, ?_⟩
    · rw [List.append_assoc, ← hv]
    · rw [hb, List.append_assoc]
  · have hva : v.length ≤ a.length := by omega
    let t := u.take (a.length - v.length)
    have ha : a = v ++ t := by
      have htake := congrArg (List.take a.length) hEq
      rw [List.take_append, List.take_left, List.take_of_length_le hva] at htake
      exact htake.symm
    have hu : u = t ++ b := by
      have hdrop := congrArg (List.drop a.length) hEq
      rw [List.drop_append, List.drop_eq_nil_of_le hva, List.nil_append, List.drop_left] at hdrop
      calc u = t ++ u.drop (a.length - v.length) :=
            (List.take_append_drop (a.length - v.length) u).symm
        _ = t ++ b := by rw [hdrop]
    refine ⟨t, b ++ v, ?_, ?_⟩
    · rw [← List.append_assoc, ← hu]
    · rw [List.append_assoc, ← ha]

-- ============================================================================
-- 5. Crown-Jewel Theorem A: Zero-x_min Exclusion of `A_5 ∪ A_7` (Gap ≥ 2)
-- ============================================================================

/-- **Zero-`x_min` Mixed-Slope Theorem A (`no_A5_A7_gap2_cycle`):**
    No positive `3n + 1` cycle exists over any non-empty cyclic tile sequence `ts`
    in `A_5 ∪ A_7` with cyclic gap ≥ 2 between `A_7` tiles (no `A_7^2` and no `A_7 A_5 A_7`). -/
theorem no_A5_A7_gap2_cycle (ts : List Word)
    (hne : ts ≠ [])
    (hmem : ∀ T ∈ ts, A5 T ∨ A7 T)
    (hno2 : NoCyclicPair A7 ts)
    (hnoABA : NoCyclicABA A7 A5 ts) :
    ¬ Cycle 1 ts.flatten := by
  intro ⟨_, x, hx, hwalk⟩
  have htw : TileWalk 1 ts x x := tileWalk_of_walk_flatten ts x x hx hwalk
  obtain ⟨u, v, M, htsEq, hM, hb⟩ := tile_cycle_rotate_max hx htw
  let rs := v ++ u
  change TileWalkBounded 1 M rs M M at hb
  have hrot_rs : ∃ u0 v0, ts = u0 ++ v0 ∧ rs = v0 ++ u0 := ⟨u, v, htsEq, rfl⟩
  have hrs_ne : rs ≠ [] := by
    intro hr0
    have hlen : ts.length = rs.length := by simp [rs, htsEq, Nat.add_comm]
    rw [hr0] at hlen
    exact hne (List.eq_nil_of_length_eq_zero hlen)
  have hrmem : ∀ T ∈ rs, A5 T ∨ A7 T := by
    intro T hT
    apply hmem T
    rw [htsEq]
    simp only [rs, List.mem_append] at hT ⊢
    exact hT.symm
  -- Step 1: Forward Global-Max Raney forces first tile `T0` of `rs` to be in `A5`.
  cases hrs : rs with
  | nil => exact hrs_ne hrs
  | cons T0 tail =>
      have hT0_mem : A5 T0 ∨ A7 T0 := hrmem T0 (by rw [hrs]; exact List.mem_cons_self ..)
      have hT0_A5 : A5 T0 := by
        rcases hT0_mem with h5 | h7
        · exact h5
        · have hflat : ([T0] : List Word).flatten ≠ [] := by
            simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
            intro h0; have := h7.1; rw [h0] at this; exact absurd this (by decide)
          have hcon := raney_forward_contracting hM hb (p := [T0]) (q := tail) (by simp [hrs]) hflat
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hcon
          rw [h7.1, h7.2.1] at hcon
          exact absurd hcon (by decide)
      -- Step 2: Analyze the suffix of `rs` via `rs.reverse`.
      cases hrev : rs.reverse with
      | nil =>
          have h0 : rs = [] := by simpa using congrArg List.reverse hrev
          exact hrs_ne h0
      | cons Tn rev1 =>
          have hrs1 : rs = rev1.reverse ++ [Tn] := by
            have := congrArg List.reverse hrev
            simpa [List.reverse_cons] using this
          have hTn_mem : A5 Tn ∨ A7 Tn := hrmem Tn (by rw [hrs1]; simp)
          rcases hTn_mem with hTn5 | hTn7
          · -- Last tile is in `A5` => `M ≤ 50`, contradicted by forward `T0 ∈ A5`!
            obtain ⟨_, _, _, _, hle⟩ := raney_backward_bound hM hb hrs1
            simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hle
            rw [hTn5.1, hTn5.2.1] at hle
            have hB5 := B_bound_A5 hTn5
            have hM50 : M ≤ 50 := by omega
            -- Forward `T0 ∈ A5` walk from `M ≤ 50` contradicts `no_A5_walk_le_50`!
            rw [hrs] at hb
            obtain ⟨_, z1, _, hT0w, _⟩ := hb
            exact no_A5_walk_le_50 hT0_A5 hM hM50 hT0w
          · -- Last tile is in `A7`. Split `rev1`.
            cases rev1 with
            | nil =>
                -- `rs = [Tn]`, so `T0 = Tn`, contradicting `A5 T0` and `A7 Tn`!
                rw [hrs] at hrs1
                simp only [List.reverse_nil, List.nil_append, List.cons.injEq] at hrs1
                have hlen5 := hT0_A5.1; have hlen7 := hTn7.1; rw [hrs1.1] at hlen5; omega
            | cons Tnm1 rev2 =>
                have hrs2 : rs = rev2.reverse ++ [Tnm1, Tn] := by
                  simpa [List.reverse_cons, List.append_assoc] using hrs1
                have hTnm1_mem : A5 Tnm1 ∨ A7 Tnm1 := hrmem Tnm1 (by rw [hrs2]; simp)
                have hTnm1_A5 : A5 Tnm1 := by
                  rcases hTnm1_mem with h5 | h7
                  · exact h5
                  · obtain ⟨u', v', hts', hrot'⟩ :=
                      rot_rot_is_rot ⟨u, v, htsEq, rfl⟩ hrs2
                    exact False.elim (hno2 u' v' Tnm1 Tn rev2.reverse hts'
                      (by simpa [List.cons_append] using hrot'.symm) ⟨h7, hTn7⟩)
                cases rev2 with
                | nil =>
                    -- `rs = [Tnm1, Tn] ∈ A5 A7` has `k = 12, E = 19` (expanding!), contradicts Forward Raney!
                    have hrs_eq2 : rs = [Tnm1, Tn] := by simpa using hrs2
                    have hflat : rs.flatten ≠ [] := by
                      rw [hrs_eq2]; simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
                      intro h0
                      have hlen : Tnm1.length + Tn.length = 0 := by
                        have := congrArg List.length h0; simpa using this
                      rw [hTnm1_A5.1, hTn7.1] at hlen; omega
                    have hcon := raney_forward_contracting hM hb (p := rs) (q := []) (by simp) hflat
                    rw [hrs_eq2] at hcon
                    simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
                      List.length_append, E_append] at hcon
                    rw [hTnm1_A5.1, hTnm1_A5.2.1, hTn7.1, hTn7.2.1] at hcon
                    exact absurd hcon (by decide)
                | cons Tnm2 rev3 =>
                    have hrs3 : rs = rev3.reverse ++ [Tnm2, Tnm1, Tn] := by
                      simpa [List.reverse_cons, List.append_assoc] using hrs2
                    have hTnm2_mem : A5 Tnm2 ∨ A7 Tnm2 := hrmem Tnm2 (by rw [hrs3]; simp)
                    have hTnm2_A5 : A5 Tnm2 := by
                      rcases hTnm2_mem with h5 | h7
                      · exact h5
                      · obtain ⟨u', v', hts', hrot'⟩ :=
                          rot_rot_is_rot ⟨u, v, htsEq, rfl⟩ hrs3
                        exact False.elim (hnoABA u' v' Tnm2 Tnm1 Tn rev3.reverse hts'
                          (by simpa [List.cons_append] using hrot'.symm) ⟨h7, hTnm1_A5, hTn7⟩)
                    -- Now suffix `[Tnm2, Tnm1, Tn] ∈ A5 A5 A7 ⊆ T17`!
                    obtain ⟨z, hz, hzM, hvw, hle⟩ := raney_backward_bound hM hb hrs3
                    let V := ([Tnm2, Tnm1, Tn] : List Word).flatten
                    have hV_eq : V = Tnm2 ++ (Tnm1 ++ Tn) := by simp [V]
                    have hV_T17 : T17 V := by
                      refine ⟨?_, ?_, ?_⟩
                      · rw [hV_eq, List.length_append, List.length_append,
                            hTnm2_A5.1, hTnm1_A5.1, hTn7.1]
                      · rw [hV_eq, E_append, E_append, hTnm2_A5.2.1, hTnm1_A5.2.1, hTn7.2.1]
                      · intro e he
                        rw [hV_eq, List.mem_append, List.mem_append] at he
                        rcases he with h1 | h2 | h3
                        · exact hTnm2_A5.2.2 e h1
                        · exact hTnm1_A5.2.2 e h2
                        · exact hTn7.2.2 e h3
                    have hBV : B V ≤ 1341052093 := by
                      rw [hV_eq, B_append, B_append]
                      rw [List.length_append, hTnm1_A5.1, hTn7.1, hTnm2_A5.2.1, hTnm1_A5.2.1]
                      have b1 := B_bound_A5 hTnm2_A5
                      have b2 := B_bound_A5 hTnm1_A5
                      have b3 := B_bound_A7 hTn7
                      omega
                    change 2 ^ E V * M ≤ 3 ^ V.length * M + B V at hle
                    rw [hV_T17.1, hV_T17.2.1] at hle
                    have hM264 : M ≤ 264 := by omega
                    have hz5231 : z ≤ 5231 := by omega
                    exact no_T17_walk_le_5231 hV_T17 hz hz5231 hvw

-- ============================================================================
-- 6. Crown-Jewel Theorem B: Zero-x_min Exclusion of `T_{17,27} ∪ T_{12,19}`
--    with Max Expanding Burst `r ≤ 2` (NO `T_{12,19}^3`, ZERO Spacing Needed!)
-- ============================================================================

/-- **Zero-`x_min` Strictly-Critical-Slope Mixed-Slope Theorem B (`no_T17_T12_burst2_cycle`):**
    Every tile in `T_{17,27} ∪ T_{12,19}` has slope strictly `< 8/5`.
    With ZERO `x_min` assumption and ZERO spacing constraint (pure max burst `r ≤ 2`,
    i.e., `NoCyclicTriple T12 ts`), NO positive `3n + 1` cycle exists! -/
theorem no_T17_T12_burst2_cycle (ts : List Word)
    (hne : ts ≠ [])
    (hmem : ∀ T ∈ ts, T17 T ∨ T12 T)
    (hno3 : NoCyclicTriple T12 ts) :
    ¬ Cycle 1 ts.flatten := by
  intro ⟨_, x, hx, hwalk⟩
  have htw : TileWalk 1 ts x x := tileWalk_of_walk_flatten ts x x hx hwalk
  obtain ⟨u, v, M, htsEq, hM, hb⟩ := tile_cycle_rotate_max hx htw
  let rs := v ++ u
  change TileWalkBounded 1 M rs M M at hb
  have hrot_rs : ∃ u0 v0, ts = u0 ++ v0 ∧ rs = v0 ++ u0 := ⟨u, v, htsEq, rfl⟩
  have hrs_ne : rs ≠ [] := by
    intro hr0
    have hlen : ts.length = rs.length := by simp [rs, htsEq, Nat.add_comm]
    rw [hr0] at hlen
    exact hne (List.eq_nil_of_length_eq_zero hlen)
  have hrmem : ∀ T ∈ rs, T17 T ∨ T12 T := by
    intro T hT
    apply hmem T
    rw [htsEq]
    simp only [rs, List.mem_append] at hT ⊢
    exact hT.symm
  -- Step 1: Forward Global-Max Raney forces `T0 ∈ T17`, giving `Walk 1 T0 M z1`.
  cases hrs : rs with
  | nil => exact hrs_ne hrs
  | cons T0 tail =>
      have hT0_mem : T17 T0 ∨ T12 T0 := hrmem T0 (by rw [hrs]; exact List.mem_cons_self ..)
      have hT0_T17 : T17 T0 := by
        rcases hT0_mem with h17 | h12
        · exact h17
        · have hflat : ([T0] : List Word).flatten ≠ [] := by
            simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
            intro h0; have := h12.1; rw [h0] at this; exact absurd this (by decide)
          have hcon := raney_forward_contracting hM hb (p := [T0]) (q := tail) (by simp [hrs]) hflat
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hcon
          rw [h12.1, h12.2.1] at hcon
          exact absurd hcon (by decide)
      have hT0_walk : ∃ z1, Walk 1 T0 M z1 := by
        have hb' := hb; rw [hrs] at hb'
        obtain ⟨_, z1, _, hT0w, _⟩ := hb'
        exact ⟨z1, hT0w⟩
      -- Step 2: Backward Global-Max Raney proves `M ≤ 5231` in all cases!
      have hM_le : M ≤ 5231 := by
        cases hrev : rs.reverse with
        | nil =>
            have h0 : rs = [] := by simpa using congrArg List.reverse hrev
            exact False.elim (hrs_ne h0)
        | cons Tn rev1 =>
            have hrs1 : rs = rev1.reverse ++ [Tn] := by
              have := congrArg List.reverse hrev
              simpa [List.reverse_cons] using this
            have hTn_mem : T17 Tn ∨ T12 Tn := hrmem Tn (by rw [hrs1]; simp)
            rcases hTn_mem with hTn17 | hTn12
            · -- Case 0: last tile `Tn ∈ T17` => `M ≤ 851 ≤ 5231`.
              obtain ⟨_, _, _, _, hle⟩ := raney_backward_bound hM hb hrs1
              simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hle
              rw [hTn17.1, hTn17.2.1] at hle
              have hb17 := B_bound_T17 hTn17
              omega
            · cases rev1 with
              | nil =>
                  rw [hrs] at hrs1
                  simp only [List.reverse_nil, List.nil_append, List.cons.injEq] at hrs1
                  have hlen17 := hT0_T17.1; have hlen12 := hTn12.1; rw [hrs1.1] at hlen17; omega
              | cons Tnm1 rev2 =>
                  have hrs2 : rs = rev2.reverse ++ [Tnm1, Tn] := by
                    simpa [List.reverse_cons, List.append_assoc] using hrs1
                  have hTnm1_mem : T17 Tnm1 ∨ T12 Tnm1 := hrmem Tnm1 (by rw [hrs2]; simp)
                  rcases hTnm1_mem with hTnm1_17 | hTnm1_12
                  · -- Case 1: last 2 tiles `[Tnm1, Tn] ∈ T17 T12` => `M ≤ 1854 ≤ 5231`.
                    obtain ⟨_, _, _, _, hle⟩ := raney_backward_bound hM hb hrs2
                    simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
                      List.length_append, E_append] at hle
                    rw [hTnm1_17.1, hTnm1_17.2.1, hTn12.1, hTn12.2.1] at hle
                    have hB2 : B (Tnm1 ++ Tn) ≤ 3224507533525613 := by
                      rw [B_append, hTn12.1, hTnm1_17.2.1]
                      have b1 := B_bound_T17 hTnm1_17
                      have b2 := B_bound_T12 hTn12
                      omega
                    omega
                  · cases rev2 with
                    | nil =>
                        -- `rs = [Tnm1, Tn]`, so `T0 = Tnm1`, contradicting `T17 T0` and `T12 Tnm1`!
                        rw [hrs] at hrs2
                        simp only [List.reverse_nil, List.nil_append, List.cons.injEq] at hrs2
                        have hlen17 := hT0_T17.1; have hlen12 := hTnm1_12.1; rw [hrs2.1] at hlen17; omega
                    | cons Tnm2 rev3 =>
                        have hrs3 : rs = rev3.reverse ++ [Tnm2, Tnm1, Tn] := by
                          simpa [List.reverse_cons, List.append_assoc] using hrs2
                        have hTnm2_mem : T17 Tnm2 ∨ T12 Tnm2 := hrmem Tnm2 (by rw [hrs3]; simp)
                        rcases hTnm2_mem with hTnm2_17 | hTnm2_12
                        · -- Case 2: last 3 tiles `[Tnm2, Tnm1, Tn] ∈ T17 T12^2` => `M ≤ 5231`.
                          obtain ⟨_, _, _, _, hle⟩ := raney_backward_bound hM hb hrs3
                          simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
                            List.length_append, E_append] at hle
                          rw [hTnm2_17.1, hTnm2_17.2.1, hTnm1_12.1, hTnm1_12.2.1, hTn12.1, hTn12.2.1] at hle
                          have hB3 : B (Tnm2 ++ (Tnm1 ++ Tn)) ≤ 2199665035441371891613 := by
                            rw [B_append, B_append, List.length_append,
                                hTnm1_12.1, hTn12.1, hTnm2_17.2.1, hTnm1_12.2.1]
                            have b1 := B_bound_T17 hTnm2_17
                            have b2 := B_bound_T12 hTnm1_12
                            have b3 := B_bound_T12 hTn12
                            omega
                          omega
                        · -- `T12^3` contradicts `NoCyclicTriple T12 ts`!
                          obtain ⟨u', v', hts', hrot'⟩ :=
                            rot_rot_is_rot ⟨u, v, htsEq, rfl⟩ hrs3
                          exact False.elim (hno3 u' v' Tnm2 Tnm1 Tn rev3.reverse hts'
                            (by simpa [List.cons_append] using hrot'.symm)
                            ⟨hTnm2_12, hTnm1_12, hTn12⟩)
      -- Step 3: `M ≤ 5231` with `Walk 1 T0 M z1` (`T17 T0`) contradicts `no_T17_walk_le_5231`!
      obtain ⟨z1, hT0w⟩ := hT0_walk
      exact no_T17_walk_le_5231 hT0_T17 hM hM_le hT0w

-- ============================================================================
-- 7. Exact Sign-Asymmetry (+1 vs -1) and Phase-Transition Obstruction Witnesses
-- ============================================================================

/-- Exact `+1` vs `-1` cycle-survival dichotomy on `S_7 = TilePos 7 11`:
    `3n - 1` HAS an exact positive cycle (`x = 17`, `[1, 1, 1, 2, 1, 1, 4]`),
    whereas `3n + 1` forbids EVERY `S_7` cycle (`3^7 > 2^11`). -/
theorem sign_asymmetry_S7_3n_minus_1_vs_3n_plus_1 :
    (∃ w, S7 w ∧ Cycle (-1) w) ∧ (∀ w, S7 w → ¬ Cycle 1 w) := by
  constructor
  · refine ⟨[1, 1, 1, 2, 1, 1, 4], ?_, ?_⟩
    · refine ⟨rfl, rfl, ?_⟩
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · refine ⟨⟨by decide, ?_⟩, 17, ⟨by decide, by decide⟩, ?_⟩
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · refine ⟨25, ⟨by decide, by decide⟩, by decide,
                37, ⟨by decide, by decide⟩, by decide,
                55, ⟨by decide, by decide⟩, by decide,
                41, ⟨by decide, by decide⟩, by decide,
                61, ⟨by decide, by decide⟩, by decide,
                91, ⟨by decide, by decide⟩, by decide,
                17, ⟨by decide, by decide⟩, by decide, rfl⟩
  · intro w hw ⟨_, x, hx, hwalk⟩
    have heq := walk1_eq w x x hwalk
    have hB : 0 < B w := B_pos_of_ne_nil (by intro h0; have := hw.1; rw [h0] at this; exact absurd this (by decide))
    rw [hw.1, hw.2.1] at heq
    have hxpos : 0 < x := hx.1
    omega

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
  refine ⟨⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩, ?_, ?_, ?_, by decide, by decide, by decide⟩
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · refine ⟨22178465, ⟨by decide, by decide⟩, by decide,
            16633849, ⟨by decide, by decide⟩, by decide,
            12475387, ⟨by decide, by decide⟩, by decide,
            18713081, ⟨by decide, by decide⟩, by decide,
            14034811, ⟨by decide, by decide⟩, by decide, rfl⟩
  · refine ⟨21052217, ⟨by decide, by decide⟩, by decide,
            15789163, ⟨by decide, by decide⟩, by decide,
            23683745, ⟨by decide, by decide⟩, by decide,
            17762809, ⟨by decide, by decide⟩, by decide,
            13322107, ⟨by decide, by decide⟩, by decide,
            19983161, ⟨by decide, by decide⟩, by decide,
            14987371, ⟨by decide, by decide⟩, by decide, rfl⟩
  · refine ⟨22481057, ⟨by decide, by decide⟩, by decide,
            16860793, ⟨by decide, by decide⟩, by decide,
            12645595, ⟨by decide, by decide⟩, by decide,
            18968393, ⟨by decide, by decide⟩, by decide,
            14226295, ⟨by decide, by decide⟩, by decide, rfl⟩

/-- Boolean exact `3n + 1` walk verifier (sound for `Walk 1`). -/
def checkExactWalk1 : Word → Nat → Nat → Bool
  | [], x, y => decide (x = y)
  | e :: t, x, y =>
      let v := 3 * x + 1
      let d := 2 ^ e
      if v % d = 0 then
        let z := v / d
        decide (0 < z ∧ z % 2 = 1) && checkExactWalk1 t z y
      else false

private theorem walk1_of_checkExactWalk1 :
    ∀ {w : Word} {x y : Nat}, checkExactWalk1 w x y = true → Walk 1 w x y
  | [], x, y, h => by simpa [checkExactWalk1, Walk] using h
  | e :: t, x, y, h => by
      simp only [checkExactWalk1] at h
      split at h
      · rename_i hmod
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        refine ⟨(3 * x + 1) / 2 ^ e, h.1, ?_, walk1_of_checkExactWalk1 h.2⟩
        have hnat : 3 * x + 1 = 2 ^ e * ((3 * x + 1) / 2 ^ e) := by
          have := Nat.div_add_mod (3 * x + 1) (2 ^ e)
          omega
        have hcast := congrArg (fun n : Nat => (n : Int)) hnat
        simpa [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] using hcast
      · exact Bool.noConfusion h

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
  refine ⟨⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩,
    walk1_of_checkExactWalk1 (by decide),
    walk1_of_checkExactWalk1 (by decide),
    walk1_of_checkExactWalk1 (by decide),
    walk1_of_checkExactWalk1 (by decide),
    walk1_of_checkExactWalk1 (by decide),
    by decide, by decide, by decide, by decide, by decide⟩
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end RaneyMixedSlope
