/- Periodic Raney windows for mixed-slope Syracuse cycles. -/
import Init

namespace RaneyE3

set_option maxHeartbeats 4000000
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

/-- A tile in `{1, 2, 3}^k` of total exponent sum `eSum`. -/
def Tile123 (k eSum : Nat) (T : Word) : Prop :=
  T.length = k ∧ E T = eSum ∧ ∀ e ∈ T, e = 1 ∨ e = 2 ∨ e = 3

abbrev T17 := Tile12 17 27
abbrev T12 := Tile12 12 19
abbrev A5 := Tile12 5 8
abbrev A7 := Tile12 7 11

abbrev T17_123 := Tile123 17 27
abbrev T12_123 := Tile123 12 19
abbrev C8_123 := Tile123 8 13
abbrev E4_123 := Tile123 4 6
abbrev A7_123 := Tile123 7 11

-- ============================================================================
-- 1. Basic Algebraic Identities & Closed-Form `B_max` Bounds (`Tile12` & `Tile123`)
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

theorem B_le_max_12 :
    ∀ T : Word, (∀ e ∈ T, e = 1 ∨ e = 2) →
      B T + 3 ^ T.length + 2 ^ E T ≤ 2 * 4 ^ (E T - T.length) * 3 ^ (2 * T.length - E T) :=
  B_le_max_12_aux

/-- Exact closed-form upper bound functional `F123 k E` for `5 * B(T) + 3^k + 5 * 2^E`
    over all `T ∈ {1, 2, 3}^k` with sum `E`, with candidate maximizer `[3]^c [2]^b [1]^a`. -/
def F123 (k eSum : Nat) : Nat :=
  let d := eSum - k
  let c := d / 2
  if d % 2 = 0 then 6 * 8 ^ c * 3 ^ (k - c)
  else 28 * 8 ^ c * 3 ^ (k - c - 1)

private theorem len_le_sum_123 :
    ∀ T : Word, (∀ e ∈ T, e = 1 ∨ e = 2 ∨ e = 3) → T.length ≤ E T ∧ E T ≤ 3 * T.length
  | [], _ => by simp [E]
  | e :: t, h => by
      have he : e = 1 ∨ e = 2 ∨ e = 3 := h e (List.mem_cons_self ..)
      have ih := len_le_sum_123 t (fun a ha => h a (List.mem_cons_of_mem e ha))
      simp only [List.length_cons, E, List.sum_cons] at ih ⊢
      omega

private theorem F123_step (k eSum e : Nat) (hle : k ≤ eSum) (hge : eSum ≤ 3 * k)
    (he : e = 1 ∨ e = 2 ∨ e = 3) :
    2 ^ e * F123 k eSum + (8 - 2 ^ e) * 3 ^ k ≤ F123 (k + 1) (eSum + e) := by
  let d := eSum - k
  let c := d / 2
  have hc_le : c ≤ k := by omega
  have h38 : 3 ^ c ≤ 8 ^ c := Nat.pow_le_pow_left (by decide) c
  by_cases hpar : d % 2 = 0
  · have hFk : F123 k eSum = 6 * (8 ^ c * 3 ^ (k - c)) := by
      unfold F123; simp only [d, c, hpar, ↓reduceIte, Nat.mul_assoc]
    have h3k : 3 ^ k ≤ 8 ^ c * 3 ^ (k - c) := by
      have hadd : c + (k - c) = k := by omega
      calc 3 ^ k = 3 ^ (c + (k - c)) := by rw [hadd]
        _ = 3 ^ c * 3 ^ (k - c) := Nat.pow_add _ _ _
        _ ≤ 8 ^ c * 3 ^ (k - c) := Nat.mul_le_mul_right _ h38
    rcases he with rfl | rfl | rfl
    · have hFn : F123 (k + 1) (eSum + 1) = 18 * (8 ^ c * 3 ^ (k - c)) := by
        unfold F123
        have hd1 : eSum + 1 - (k + 1) = d := by omega
        have hk1 : k + 1 - c = (k - c) + 1 := by omega
        rw [hd1, ite_eq_left hpar]; change 6 * 8 ^ c * 3 ^ (k + 1 - c) = _
        rw [hk1, Nat.pow_succ]; grind
      rw [hFk, hFn]; change 2 * (6 * (8 ^ c * 3 ^ (k - c))) + 6 * 3 ^ k ≤ _; omega
    · have hFn : F123 (k + 1) (eSum + 2) = 28 * (8 ^ c * 3 ^ (k - c)) := by
        unfold F123
        have hd2 : eSum + 2 - (k + 1) = d + 1 := by omega
        have hm2 : ¬ ((d + 1) % 2 = 0) := by omega
        have hc2 : (d + 1) / 2 = c := by omega
        have hk2 : k + 1 - c - 1 = k - c := by omega
        rw [hd2, ite_eq_right hm2, hc2, hk2, Nat.mul_assoc]
      rw [hFk, hFn]; change 4 * (6 * (8 ^ c * 3 ^ (k - c))) + 4 * 3 ^ k ≤ _; omega
    · have hFn : F123 (k + 1) (eSum + 3) = 48 * (8 ^ c * 3 ^ (k - c)) := by
        unfold F123
        have hd3 : eSum + 3 - (k + 1) = d + 2 := by omega
        have hm3 : (d + 2) % 2 = 0 := by omega
        have hc3 : (d + 2) / 2 = c + 1 := by omega
        have hk3 : k + 1 - (c + 1) = k - c := by omega
        rw [hd3, ite_eq_left hm3, hc3, hk3, Nat.pow_succ]; grind
      rw [hFk, hFn]; change 8 * (6 * (8 ^ c * 3 ^ (k - c))) + 0 * 3 ^ k ≤ _; omega
  · have hc_lt : c + 1 ≤ k := by omega
    have hFk : F123 k eSum = 28 * (8 ^ c * 3 ^ (k - c - 1)) := by
      unfold F123; simp only [d, c, hpar, ↓reduceIte, Nat.mul_assoc]
    have h3k : 3 ^ k ≤ 3 * (8 ^ c * 3 ^ (k - c - 1)) := by
      have hadd : (c + 1) + (k - c - 1) = k := by omega
      calc 3 ^ k = 3 ^ ((c + 1) + (k - c - 1)) := by rw [hadd]
        _ = 3 ^ (c + 1) * 3 ^ (k - c - 1) := Nat.pow_add _ _ _
        _ = 3 * (3 ^ c * 3 ^ (k - c - 1)) := by rw [Nat.pow_succ]; grind
        _ ≤ 3 * (8 ^ c * 3 ^ (k - c - 1)) :=
            Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ h38)
    rcases he with rfl | rfl | rfl
    · have hFn : F123 (k + 1) (eSum + 1) = 84 * (8 ^ c * 3 ^ (k - c - 1)) := by
        unfold F123
        have hd1 : eSum + 1 - (k + 1) = d := by omega
        have hk1 : k + 1 - c - 1 = (k - c - 1) + 1 := by omega
        rw [hd1, ite_eq_right hpar]; change 28 * 8 ^ c * 3 ^ (k + 1 - c - 1) = _
        rw [hk1, Nat.pow_succ]; grind
      rw [hFk, hFn]; change 2 * (28 * (8 ^ c * 3 ^ (k - c - 1))) + 6 * 3 ^ k ≤ _; omega
    · have hFn : F123 (k + 1) (eSum + 2) = 144 * (8 ^ c * 3 ^ (k - c - 1)) := by
        unfold F123
        have hd2 : eSum + 2 - (k + 1) = d + 1 := by omega
        have hm2 : (d + 1) % 2 = 0 := by omega
        have hc2 : (d + 1) / 2 = c + 1 := by omega
        have hk2 : k + 1 - (c + 1) = (k - c - 1) + 1 := by omega
        rw [hd2, ite_eq_left hm2, hc2, hk2, Nat.pow_succ, Nat.pow_succ]; grind
      rw [hFk, hFn]; change 4 * (28 * (8 ^ c * 3 ^ (k - c - 1))) + 4 * 3 ^ k ≤ _; omega
    · have hFn : F123 (k + 1) (eSum + 3) = 224 * (8 ^ c * 3 ^ (k - c - 1)) := by
        unfold F123
        have hd3 : eSum + 3 - (k + 1) = d + 2 := by omega
        have hm3 : ¬ ((d + 2) % 2 = 0) := by omega
        have hc3 : (d + 2) / 2 = c + 1 := by omega
        have hk3 : k + 1 - (c + 1) - 1 = k - c - 1 := by omega
        rw [hd3, ite_eq_right hm3, hc3, hk3, Nat.pow_succ]; grind
      rw [hFk, hFn]; change 8 * (28 * (8 ^ c * 3 ^ (k - c - 1))) + 0 * 3 ^ k ≤ _; omega

private theorem B_le_max_123_aux :
    ∀ T : Word, (∀ e ∈ T, e = 1 ∨ e = 2 ∨ e = 3) →
      5 * B T + 3 ^ T.length + 5 * 2 ^ E T ≤ F123 T.length (E T)
  | [], _ => by decide
  | e :: t, h => by
      have he : e = 1 ∨ e = 2 ∨ e = 3 := h e (List.mem_cons_self ..)
      have ht : ∀ a ∈ t, a = 1 ∨ a = 2 ∨ a = 3 := fun a ha => h a (List.mem_cons_of_mem e ha)
      have ih := B_le_max_123_aux t ht
      have ⟨hle, hge⟩ := len_le_sum_123 t ht
      have hstep := F123_step t.length (E t) e hle hge he
      have h2le8 : 2 ^ e ≤ 8 := by rcases he with rfl | rfl | rfl <;> decide
      have hL : 5 * B (e :: t) + 3 ^ (e :: t).length + 5 * 2 ^ E (e :: t) =
          2 ^ e * (5 * B t + 3 ^ t.length + 5 * 2 ^ E t) + (8 - 2 ^ e) * 3 ^ t.length := by
        simp only [B, E, List.sum_cons, List.length_cons, Nat.pow_succ, Nat.pow_add]
        rcases he with rfl | rfl | rfl <;> omega
      have hE : E (e :: t) = E t + e := by simp [E, List.sum_cons, Nat.add_comm]
      have hlen : (e :: t).length = t.length + 1 := rfl
      rw [hL, hE, hlen]
      have hmul : 2 ^ e * (5 * B t + 3 ^ t.length + 5 * 2 ^ E t) ≤ 2 ^ e * F123 t.length (E t) :=
        Nat.mul_le_mul_left _ ih
      omega

/-- **Exact Closed-Form `B_max` Theorem for `e ∈ {1, 2, 3}` Tiles (`B_le_max_123`):**
    For EVERY tile `T ∈ {1, 2, 3}^k` with sum `E`,
    `5 * B(T) + 3^k + 5 * 2^E ≤ F123 k E` (attained at `[3]^c [2]^b [1]^a`). -/
theorem B_le_max_123 :
    ∀ T : Word, (∀ e ∈ T, e = 1 ∨ e = 2 ∨ e = 3) →
      5 * B T + 3 ^ T.length + 5 * 2 ^ E T ≤ F123 T.length (E T) :=
  B_le_max_123_aux

private theorem B_bound_T17 {T : Word} (h : T17 T) : B T ≤ 4323113533 := by
  have hb := B_le_max_12 T h.2.2; rw [h.1, h.2.1] at hb; omega

private theorem B_bound_T12 {T : Word} (h : T12 T) : B T ≤ 6906895 := by
  have hb := B_le_max_12 T h.2.2; rw [h.1, h.2.1] at hb; omega

private theorem B_bound_T17_123 {T : Word} (h : T17_123 T) : B T ≤ 20737064665 := by
  have hb := B_le_max_123 T h.2.2; rw [h.1, h.2.1] at hb
  have hF : F123 17 27 = 104485552128 := by decide
  rw [hF] at hb; omega

private theorem B_bound_T12_123 {T : Word} (h : T12_123 T) : B T ≤ 18181123 := by
  have hb := B_le_max_123 T h.2.2; rw [h.1, h.2.1] at hb
  have hF : F123 12 19 = 94058496 := by decide
  rw [hF] at hb; omega

private theorem B_bound_C8_123 {T : Word} (h : C8_123 T) : B T ≤ 77587 := by
  have hb := B_le_max_123 T h.2.2; rw [h.1, h.2.1] at hb
  have hF : F123 8 13 = 435456 := by decide
  rw [hF] at hb; omega

private theorem B_bound_E4_123 {T : Word} (h : E4_123 T) : B T ≤ 179 := by
  have hb := B_le_max_123 T h.2.2; rw [h.1, h.2.1] at hb
  have hF : F123 4 6 = 1296 := by decide
  rw [hF] at hb; omega

private theorem B_bound_A7_123 {T : Word} (h : A7_123 T) : B T ≤ 16177 := by
  have hb := B_le_max_123 T h.2.2; rw [h.1, h.2.1] at hb
  have hF : F123 7 11 = 93312 := by decide
  rw [hF] at hb; omega

-- ============================================================================
-- 2. Periodic-Unrolling Multi-Tile Global-Max Raney Framework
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

theorem tile_cycle_rotate_max {d : Int} {ts : List Word} {x : Nat}
    (hx : OddPos x) (hc : TileWalk d ts x x) :
    ∃ u v M, ts = u ++ v ∧ OddPos M ∧ TileWalkBounded d M (v ++ u) M M := by
  obtain ⟨u, v, M, hEq, hM, hu, hv⟩ := tileWalk_split_max hx hc
  exact ⟨u, v, M, hEq, hM, tileWalkBounded_append_intro hv hu⟩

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

/-- **Periodic Unrolling Multi-Tile Forward Raney Lemma (`raney_periodic_two_tile` / `three_tile`):**
    Unrolling `TileWalkBounded 1 M rs M M` into `rs ++ rs` and `rs ++ rs ++ rs` eliminates
    all cycle-length edge cases (`|rs| = 1, 2`): each cycle yields a 2-tile and 3-tile
    forward walk starting at `M` whose prefixes are strictly contracting when nonempty. -/
theorem raney_periodic_two_tile {rs : List Word} {M : Nat}
    (hne : rs ≠ []) (hM : OddPos M) (hb : TileWalkBounded 1 M rs M M) :
    ∃ T0 T1 z1 z2, T0 ∈ rs ∧ T1 ∈ rs ∧ OddPos z1 ∧ OddPos z2 ∧
      Walk 1 T0 M z1 ∧ Walk 1 T1 z1 z2 ∧
      (T0 ≠ [] → 3 ^ T0.length < 2 ^ E T0) ∧
      ((T0 ++ T1) ≠ [] → 3 ^ (T0 ++ T1).length < 2 ^ E (T0 ++ T1)) := by
  have hb2 : TileWalkBounded 1 M (rs ++ rs) M M := tileWalkBounded_append_intro hb hb
  cases hrs : rs with
  | nil => exact False.elim (hne hrs)
  | cons T0 tail =>
      have h2eq : rs ++ rs = T0 :: (tail ++ T0 :: tail) := by simp [hrs]
      cases htail : tail ++ T0 :: tail with
      | nil => exact False.elim (by simp [List.append_eq_nil_iff] at htail)
      | cons T1 rest =>
          have hmem0 : T0 ∈ T0 :: tail := List.mem_cons_self ..
          have hmem1 : T1 ∈ T0 :: tail := by
            have h1 : T1 ∈ tail ++ T0 :: tail := by rw [htail]; exact List.mem_cons_self ..
            rw [List.mem_append] at h1
            rcases h1 with h1a | h1b
            · exact List.mem_cons_of_mem T0 h1a
            · exact h1b
          have hsplit1 : rs ++ rs = [T0] ++ (T1 :: rest) := by rw [h2eq, htail]; rfl
          have hsplit2 : rs ++ rs = [T0, T1] ++ rest := by rw [h2eq, htail]; rfl
          have hb2' := hb2
          rw [hsplit2] at hb2'
          obtain ⟨_, z1, hz1, hW0, _, z2, hz2, hW1, _⟩ := hb2'
          refine ⟨T0, T1, z1, z2, hmem0, hmem1, hz1, hz2, hW0, hW1, ?_, ?_⟩
          · intro h0
            have hc := raney_forward_contracting hM hb2 hsplit1 (by simpa using h0)
            simpa using hc
          · intro h01
            have hc := raney_forward_contracting hM hb2 hsplit2 (by simpa using h01)
            simpa using hc

theorem raney_periodic_three_tile {rs : List Word} {M : Nat}
    (hne : rs ≠ []) (hM : OddPos M) (hb : TileWalkBounded 1 M rs M M) :
    ∃ T0 T1 T2 z1 z2 z3, T0 ∈ rs ∧ T1 ∈ rs ∧ T2 ∈ rs ∧
      OddPos z1 ∧ OddPos z2 ∧ OddPos z3 ∧
      Walk 1 T0 M z1 ∧ Walk 1 T1 z1 z2 ∧ Walk 1 T2 z2 z3 ∧
      (T0 ≠ [] → 3 ^ T0.length < 2 ^ E T0) ∧
      ((T0 ++ T1) ≠ [] → 3 ^ (T0 ++ T1).length < 2 ^ E (T0 ++ T1)) ∧
      ((T0 ++ T1 ++ T2) ≠ [] → 3 ^ (T0 ++ T1 ++ T2).length < 2 ^ E (T0 ++ T1 ++ T2)) := by
  have hb3 : TileWalkBounded 1 M (rs ++ (rs ++ rs)) M M :=
    tileWalkBounded_append_intro hb (tileWalkBounded_append_intro hb hb)
  cases hrs : rs with
  | nil => exact False.elim (hne hrs)
  | cons T0 tail =>
      have h3eq : rs ++ (rs ++ rs) = T0 :: (tail ++ (T0 :: tail ++ T0 :: tail)) := by simp [hrs]
      cases h1 : tail ++ (T0 :: tail ++ T0 :: tail) with
      | nil => exact False.elim (by simp [List.append_eq_nil_iff] at h1)
      | cons T1 rest1 =>
          cases h2 : rest1 with
          | nil =>
              -- The two complete copies have length at least two.
              have hlen := congrArg List.length h1
              rw [h2] at hlen
              simp only [List.length_append, List.length_cons, List.length_nil] at hlen
              omega
          | cons T2 rest2 =>
              have hmem_in : ∀ X, X ∈ tail ++ (T0 :: tail ++ T0 :: tail) → X ∈ T0 :: tail := by
                intro X hX
                simp only [List.mem_append, List.mem_cons] at hX ⊢
                rcases hX with ha | (hb | hc) | (hd | he)
                · exact Or.inr ha
                · exact Or.inl hb
                · exact Or.inr hc
                · exact Or.inl hd
                · exact Or.inr he
              have hmem0 : T0 ∈ T0 :: tail := List.mem_cons_self ..
              have hmem1 : T1 ∈ T0 :: tail := hmem_in T1 (by rw [h1]; exact List.mem_cons_self ..)
              have hmem2 : T2 ∈ T0 :: tail := hmem_in T2 (by rw [h1, h2]; exact List.mem_cons_of_mem T1 (List.mem_cons_self ..))
              have hsplit1 : rs ++ (rs ++ rs) = [T0] ++ (T1 :: T2 :: rest2) := by rw [h3eq, h1, h2]; rfl
              have hsplit2 : rs ++ (rs ++ rs) = [T0, T1] ++ (T2 :: rest2) := by rw [h3eq, h1, h2]; rfl
              have hsplit3 : rs ++ (rs ++ rs) = [T0, T1, T2] ++ rest2 := by rw [h3eq, h1, h2]; rfl
              have hb3' := hb3
              rw [hsplit3] at hb3'
              obtain ⟨_, z1, hz1, hW0, _, z2, hz2, hW1, _, z3, hz3, hW2, _⟩ := hb3'
              refine ⟨T0, T1, T2, z1, z2, z3, hmem0, hmem1, hmem2, hz1, hz2, hz3, hW0, hW1, hW2, ?_, ?_, ?_⟩
              · intro h0
                have hc := raney_forward_contracting hM hb3 hsplit1 (by simpa using h0)
                simpa using hc
              · intro h01
                have hc := raney_forward_contracting hM hb3 hsplit2 (by simpa using h01)
                simpa using hc
              · intro h012
                have hc := raney_forward_contracting hM hb3 hsplit3 (by simpa [List.append_assoc] using h012)
                simpa [List.append_assoc] using hc

-- ============================================================================
-- 3. Fast Binary-Splitting Deterministic Syracuse Checkers (`Tile12` & `Tile123`)
-- ============================================================================

def allFalsePow2 (P : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => !P lo
  | d + 1, lo => allFalsePow2 P d lo && allFalsePow2 P d (lo + 2 ^ d)

private theorem allFalsePow2_sound {P : Nat → Bool} :
    ∀ {d lo n : Nat}, allFalsePow2 P d lo = true → lo ≤ n → n < lo + 2 ^ d → P n = false
  | 0, lo, n, h, h1, h2 => by
      have hEq : n = lo := by omega
      subst hEq; simpa [allFalsePow2] using h
  | d + 1, lo, n, h, h1, h2 => by
      simp only [allFalsePow2, Bool.and_eq_true] at h
      by_cases hmid : n < lo + 2 ^ d
      · exact allFalsePow2_sound h.1 h1 hmid
      · exact allFalsePow2_sound h.2 (by omega) (by rw [Nat.pow_succ] at h2; omega)

def runTile12 (targetE : Nat) : Nat → Nat → Nat → Option Nat
  | 0, s, x => if s = targetE then some x else none
  | n + 1, s, x =>
      if x % 4 = 3 then runTile12 targetE n (s + 1) ((3 * x + 1) / 2)
      else if x % 8 = 1 then runTile12 targetE n (s + 2) ((3 * x + 1) / 4)
      else none

def runTile123 (targetE : Nat) : Nat → Nat → Nat → Option Nat
  | 0, s, x => if s = targetE then some x else none
  | n + 1, s, x =>
      if x % 4 = 3 then runTile123 targetE n (s + 1) ((3 * x + 1) / 2)
      else if x % 8 = 1 then runTile123 targetE n (s + 2) ((3 * x + 1) / 4)
      else if x % 16 = 13 then runTile123 targetE n (s + 3) ((3 * x + 1) / 8)
      else none

private theorem runTile12_of_walk (targetE : Nat) :
    ∀ {T : Word} {s x y : Nat},
      (∀ e ∈ T, e = 1 ∨ e = 2) → Walk 1 T x y → s + E T = targetE →
      runTile12 targetE T.length s x = some y
  | [], s, x, y, _, hw, hsum => by
      simp [Walk] at hw; simp [E] at hsum; simp [runTile12, hw, hsum]
  | e :: t, s, x, y, h12, ⟨z, hz, hstep, hrest⟩, hsum => by
      have he : e = 1 ∨ e = 2 := h12 e (List.mem_cons_self ..)
      have ht : ∀ a ∈ t, a = 1 ∨ a = 2 := fun a ha => h12 a (List.mem_cons_of_mem e ha)
      have hs := step1_nat hstep
      have hzodd : z % 2 = 1 := hz.2
      have hsum' : s + e + E t = targetE := by simpa [E, List.sum_cons, Nat.add_assoc] using hsum
      rcases he with rfl | rfl
      · have hmod4 : x % 4 = 3 := by omega
        have hdiv2 : (3 * x + 1) / 2 = z := by omega
        simp only [List.length_cons, runTile12, hmod4, ↓reduceIte, hdiv2]
        exact runTile12_of_walk targetE ht hrest hsum'
      · have hmod4 : ¬ (x % 4 = 3) := by omega
        have hmod8 : x % 8 = 1 := by omega
        have hdiv4 : (3 * x + 1) / 4 = z := by omega
        simp only [List.length_cons, runTile12, hmod4, ↓reduceIte, hmod8, hdiv4]
        exact runTile12_of_walk targetE ht hrest hsum'

private theorem runTile123_of_walk (targetE : Nat) :
    ∀ {T : Word} {s x y : Nat},
      (∀ e ∈ T, e = 1 ∨ e = 2 ∨ e = 3) → Walk 1 T x y → s + E T = targetE →
      runTile123 targetE T.length s x = some y
  | [], s, x, y, _, hw, hsum => by
      simp [Walk] at hw; simp [E] at hsum; simp [runTile123, hw, hsum]
  | e :: t, s, x, y, h123, ⟨z, hz, hstep, hrest⟩, hsum => by
      have he : e = 1 ∨ e = 2 ∨ e = 3 := h123 e (List.mem_cons_self ..)
      have ht : ∀ a ∈ t, a = 1 ∨ a = 2 ∨ a = 3 := fun a ha => h123 a (List.mem_cons_of_mem e ha)
      have hs := step1_nat hstep
      have hzodd : z % 2 = 1 := hz.2
      have hsum' : s + e + E t = targetE := by simpa [E, List.sum_cons, Nat.add_assoc] using hsum
      rcases he with rfl | rfl | rfl
      · have hmod4 : x % 4 = 3 := by omega
        have hdiv2 : (3 * x + 1) / 2 = z := by omega
        simp only [List.length_cons, runTile123, hmod4, ↓reduceIte, hdiv2]
        exact runTile123_of_walk targetE ht hrest hsum'
      · have hmod4 : ¬ (x % 4 = 3) := by omega
        have hmod8 : x % 8 = 1 := by omega
        have hdiv4 : (3 * x + 1) / 4 = z := by omega
        simp only [List.length_cons, runTile123, hmod4, ↓reduceIte, hmod8, hdiv4]
        exact runTile123_of_walk targetE ht hrest hsum'
      · have hmod4 : ¬ (x % 4 = 3) := by omega
        have hmod8 : ¬ (x % 8 = 1) := by omega
        have hmod16 : x % 16 = 13 := by omega
        have hdiv8 : (3 * x + 1) / 8 = z := by omega
        simp only [List.length_cons, runTile123, hmod4, ↓reduceIte, hmod8, hmod16, hdiv8]
        exact runTile123_of_walk targetE ht hrest hsum'

-- ============================================================================
-- 4. Cyclic Forbidden-Factor Predicates (Rotation-Invariant)
-- ============================================================================

def NoCyclicPair (P : Word → Prop) (ts : List Word) : Prop :=
  ∀ u v T1 T2 rest, ts = u ++ v → v ++ u = T1 :: T2 :: rest → ¬ (P T1 ∧ P T2)

def NoCyclicABA (P Q : Word → Prop) (ts : List Word) : Prop :=
  ∀ u v T1 T2 T3 rest, ts = u ++ v → v ++ u = T1 :: T2 :: T3 :: rest → ¬ (P T1 ∧ Q T2 ∧ P T3)

def NoCyclicTriple (P : Word → Prop) (ts : List Word) : Prop :=
  ∀ u v T1 T2 T3 rest, ts = u ++ v → v ++ u = T1 :: T2 :: T3 :: rest → ¬ (P T1 ∧ P T2 ∧ P T3)

def NoCyclicQuad (P : Word → Prop) (ts : List Word) : Prop :=
  ∀ u v T1 T2 T3 T4 rest, ts = u ++ v → v ++ u = T1 :: T2 :: T3 :: T4 :: rest →
    ¬ (P T1 ∧ P T2 ∧ P T3 ∧ P T4)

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
-- 5. Two-tile bound for the binary alphabet at the R7 threshold
-- ============================================================================

def hasTwoTileT17T12 (x : Nat) : Bool :=
  match runTile12 27 17 0 x with
  | none => false
  | some y1 => (runTile12 27 17 0 y1).isSome || (runTile12 19 12 0 y1).isSome

/-- **2-Tile Forward 2-Adic Floor Clearing the `r = 11` Wall (`no_T17_twoTile_walk_le_57181`):**
    No odd integers `x ≤ 57,181` (matching `X_max(T_{17}^4 T_{12}^{11}) = 57,181`)
    start a 2-tile walk `T_0 T_1` with `T_0 ∈ T_{17,27}` and `T_1 ∈ T_{17,27} ∪ T_{12,19}`. -/
theorem no_T17_twoTile_walk_le_57181 :
    ∀ {T0 T1 : Word} {x z1 z2 : Nat},
      T17 T0 → (T17 T1 ∨ T12 T1) → OddPos x → x ≤ 57181 →
      Walk 1 T0 x z1 → Walk 1 T1 z1 z2 → False := by
  intro T0 T1 x z1 z2 h0 h1 hx hle hw0 hw1
  have hr0 : runTile12 27 17 0 x = some z1 := by
    have := runTile12_of_walk 27 h0.2.2 hw0 (by rw [h0.2.1])
    simpa [h0.1] using this
  have htrue : hasTwoTileT17T12 x = true := by
    simp only [hasTwoTileT17T12, hr0]
    rcases h1 with h17 | h12
    · have hr1 : runTile12 27 17 0 z1 = some z2 := by
        have := runTile12_of_walk 27 h17.2.2 hw1 (by rw [h17.2.1])
        simpa [h17.1] using this
      simp [hr1]
    · have hr1 : runTile12 19 12 0 z1 = some z2 := by
        have := runTile12_of_walk 19 h12.2.2 hw1 (by rw [h12.2.1])
        simpa [h12.1] using this
      simp [hr1]
  have hfalse : (if 2 * (x / 2) + 1 ≤ 57181 then hasTwoTileT17T12 (2 * (x / 2) + 1) else false) = false :=
    allFalsePow2_sound (P := fun k => if 2 * k + 1 ≤ 57181 then hasTwoTileT17T12 (2 * k + 1) else false)
      (d := 15) (lo := 0) (n := x / 2) (by decide +kernel) (by omega) (by omega)
  have hxEq : 2 * (x / 2) + 1 = x := by have := hx.2; omega
  rw [hxEq, ite_eq_left hle, htrue] at hfalse
  exact Bool.noConfusion hfalse

/-- Every rotation must have a contracting suffix with ceiling at most 57,181. -/
theorem no_T17_T12_cycle_of_ceiling_57181 (ts : List Word)
    (hne : ts ≠ [])
    (hmem : ∀ T ∈ ts, T17 T ∨ T12 T)
    (hceil : ∀ u v, ts = u ++ v →
      ∃ pre suf, v ++ u = pre ++ suf ∧
        3 ^ suf.flatten.length < 2 ^ E suf.flatten ∧
        B suf.flatten < 57182 * (2 ^ E suf.flatten - 3 ^ suf.flatten.length)) :
    ¬ Cycle 1 ts.flatten := by
  intro ⟨_, x, hx, hwalk⟩
  have htw : TileWalk 1 ts x x := tileWalk_of_walk_flatten ts x x hx hwalk
  obtain ⟨u, v, M, htsEq, hM, hb⟩ := tile_cycle_rotate_max hx htw
  let rs := v ++ u
  change TileWalkBounded 1 M rs M M at hb
  have hrs_ne : rs ≠ [] := by
    intro hr0
    have hlen : ts.length = rs.length := by simp [rs, htsEq, Nat.add_comm]
    rw [hr0] at hlen
    exact hne (List.eq_nil_of_length_eq_zero hlen)
  have hrmem : ∀ T ∈ rs, T17 T ∨ T12 T := by
    intro T hT; apply hmem T; rw [htsEq]
    simp only [rs, List.mem_append] at hT ⊢; exact hT.symm
  -- Step 1: Backward ceiling gives `M ≤ 57181`
  obtain ⟨pre, suf, hsplit, hcon, hB⟩ := hceil u v htsEq
  obtain ⟨_, _, _, _, hle⟩ := raney_backward_bound hM hb hsplit
  have hMle : M ≤ 57181 := by
    have hmul : (2 ^ E suf.flatten - 3 ^ suf.flatten.length) * M ≤ B suf.flatten := by
      rw [Nat.sub_mul]; omega
    by_cases hok : M ≤ 57181
    · exact hok
    · have h57182 : 57182 ≤ M := by omega
      have h1 : 57182 * (2 ^ E suf.flatten - 3 ^ suf.flatten.length) ≤
          (2 ^ E suf.flatten - 3 ^ suf.flatten.length) * M := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ h57182
      omega
  -- Step 2: Periodic 2-tile forward Raney forces `T0 ∈ T17` and `T1 ∈ T17 ∨ T12` from `M`
  obtain ⟨T0, T1, z1, z2, hmem0, hmem1, _, _, hW0, hW1, hcon0, _⟩ :=
    raney_periodic_two_tile hrs_ne hM hb
  have hT0_17 : T17 T0 := by
    rcases hrmem T0 hmem0 with h17 | h12
    · exact h17
    · have hne0 : T0 ≠ [] := by intro h0; have := h12.1; rw [h0] at this; exact absurd this (by decide)
      have hc := hcon0 hne0
      rw [h12.1, h12.2.1] at hc
      exact absurd hc (by decide)
  exact no_T17_twoTile_walk_le_57181 hT0_17 (hrmem T1 hmem1) hM hMle hW0 hW1

-- ============================================================================
-- 6. Three-tile exclusion for T17 and T12 over the ternary alphabet
-- ============================================================================

def hasThreeTileT17T12_123 (x : Nat) : Bool :=
  match runTile123 27 17 0 x with
  | none => false
  | some y1 =>
      let b1 := match runTile123 27 17 0 y1 with
        | none => false
        | some y2 => (runTile123 27 17 0 y2).isSome || (runTile123 19 12 0 y2).isSome
      let b2 := match runTile123 19 12 0 y1 with
        | none => false
        | some y2 => (runTile123 27 17 0 y2).isSome || (runTile123 19 12 0 y2).isSome
      b1 || b2

private theorem no_T17_123_threeTile_walk_le_20055 :
    ∀ {T0 T1 T2 : Word} {x z1 z2 z3 : Nat},
      T17_123 T0 → (T17_123 T1 ∨ T12_123 T1) → (T17_123 T2 ∨ T12_123 T2) →
      OddPos x → x ≤ 20055 →
      Walk 1 T0 x z1 → Walk 1 T1 z1 z2 → Walk 1 T2 z2 z3 → False := by
  intro T0 T1 T2 x z1 z2 z3 h0 h1 h2 hx hle hw0 hw1 hw2
  have hr0 : runTile123 27 17 0 x = some z1 := by
    have := runTile123_of_walk 27 h0.2.2 hw0 (by rw [h0.2.1]); simpa [h0.1] using this
  have h2ok : ((runTile123 27 17 0 z2).isSome || (runTile123 19 12 0 z2).isSome) = true := by
    rcases h2 with h17 | h12
    · have hr2 : runTile123 27 17 0 z2 = some z3 := by
        have := runTile123_of_walk 27 h17.2.2 hw2 (by rw [h17.2.1]); simpa [h17.1] using this
      simp [hr2]
    · have hr2 : runTile123 19 12 0 z2 = some z3 := by
        have := runTile123_of_walk 19 h12.2.2 hw2 (by rw [h12.2.1]); simpa [h12.1] using this
      simp [hr2]
  have htrue : hasThreeTileT17T12_123 x = true := by
    unfold hasThreeTileT17T12_123
    rw [hr0]
    rcases h1 with h17 | h12
    · have hr1 : runTile123 27 17 0 z1 = some z2 := by
        have := runTile123_of_walk 27 h17.2.2 hw1 (by rw [h17.2.1]); simpa [h17.1] using this
      dsimp only; rw [hr1]; dsimp only; simp only [h2ok, Bool.true_or]
    · have hr1 : runTile123 19 12 0 z1 = some z2 := by
        have := runTile123_of_walk 19 h12.2.2 hw1 (by rw [h12.2.1]); simpa [h12.1] using this
      dsimp only; rw [hr1]; dsimp only; simp only [h2ok, Bool.or_true]
  have hfalse : (if 2 * (x / 2) + 1 ≤ 20055 then hasThreeTileT17T12_123 (2 * (x / 2) + 1) else false) = false :=
    allFalsePow2_sound (P := fun k => if 2 * k + 1 ≤ 20055 then hasThreeTileT17T12_123 (2 * k + 1) else false)
      (d := 14) (lo := 0) (n := x / 2) (by decide +kernel) (by omega) (by omega)
  have hxEq : 2 * (x / 2) + 1 = x := by have := hx.2; omega
  rw [hxEq, ite_eq_left hle, htrue] at hfalse
  exact Bool.noConfusion hfalse

/-- Three forward tiles exclude all starts up to the backward bound of 20,055. -/
theorem no_T17_T12_123_burst2_cycle (ts : List Word)
    (hne : ts ≠ [])
    (hmem : ∀ T ∈ ts, T17_123 T ∨ T12_123 T)
    (hno3 : NoCyclicTriple T12_123 ts) :
    ¬ Cycle 1 ts.flatten := by
  intro ⟨_, x, hx, hwalk⟩
  have htw : TileWalk 1 ts x x := tileWalk_of_walk_flatten ts x x hx hwalk
  obtain ⟨u, v, M, htsEq, hM, hb⟩ := tile_cycle_rotate_max hx htw
  let rs := v ++ u
  change TileWalkBounded 1 M rs M M at hb
  have hrs_ne : rs ≠ [] := by
    intro hr0
    have hlen : ts.length = rs.length := by simp [rs, htsEq, Nat.add_comm]
    rw [hr0] at hlen; exact hne (List.eq_nil_of_length_eq_zero hlen)
  have hrmem : ∀ T ∈ rs, T17_123 T ∨ T12_123 T := by
    intro T hT; apply hmem T; rw [htsEq]
    simp only [rs, List.mem_append] at hT ⊢; exact hT.symm
  -- Step 1: Periodic 3-tile forward Raney forces `T0 ∈ T17_123` and `T1, T2 ∈ T17_123 ∨ T12_123`
  obtain ⟨T0, T1, T2, z1, z2, z3, hmem0, hmem1, hmem2, _, _, _, hW0, hW1, hW2, hcon0, _, _⟩ :=
    raney_periodic_three_tile hrs_ne hM hb
  have hT0_17 : T17_123 T0 := by
    rcases hrmem T0 hmem0 with h17 | h12
    · exact h17
    · have hne0 : T0 ≠ [] := by intro h0; have := h12.1; rw [h0] at this; exact absurd this (by decide)
      have hc := hcon0 hne0
      rw [h12.1, h12.2.1] at hc
      exact absurd hc (by decide)
  -- Step 2: Backward Raney forces `M ≤ 20,055 ≤ 32,767` in all cases.
  have hM_le : M ≤ 20055 := by
    cases hrev : rs.reverse with
    | nil =>
        have h0 : rs = [] := by simpa using congrArg List.reverse hrev
        exact False.elim (hrs_ne h0)
    | cons Tn rev1 =>
        have hrs1 : rs = rev1.reverse ++ [Tn] := by
          have := congrArg List.reverse hrev
          simpa [List.reverse_cons] using this
        have hTn_mem : T17_123 Tn ∨ T12_123 Tn := hrmem Tn (by rw [hrs1]; simp)
        rcases hTn_mem with hTn17 | hTn12
        · obtain ⟨_, _, _, _, hle⟩ := raney_backward_bound hM hb hrs1
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hle
          rw [hTn17.1, hTn17.2.1] at hle
          have hb17 := B_bound_T17_123 hTn17
          omega
        · cases rev1 with
          | nil =>
              have hrs_eq : rs = [Tn] := by simpa using hrs1
              have hflat : rs.flatten ≠ [] := by
                rw [hrs_eq]; simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
                intro h0; have := hTn12.1; rw [h0] at this; exact absurd this (by decide)
              have hc := raney_forward_contracting hM hb (p := rs) (q := []) (by simp) hflat
              rw [hrs_eq] at hc
              simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hc
              rw [hTn12.1, hTn12.2.1] at hc
              exact absurd hc (by decide)
          | cons Tnm1 rev2 =>
              have hrs2 : rs = rev2.reverse ++ [Tnm1, Tn] := by
                simpa [List.reverse_cons, List.append_assoc] using hrs1
              have hTnm1_mem : T17_123 Tnm1 ∨ T12_123 Tnm1 := hrmem Tnm1 (by rw [hrs2]; simp)
              rcases hTnm1_mem with hTnm1_17 | hTnm1_12
              · obtain ⟨_, _, _, _, hle⟩ := raney_backward_bound hM hb hrs2
                simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
                  List.length_append, E_append] at hle
                rw [hTnm1_17.1, hTnm1_17.2.1, hTn12.1, hTn12.2.1] at hle
                have hB2 : B (Tnm1 ++ Tn) ≤ 13460755404180809 := by
                  rw [B_append, hTn12.1, hTnm1_17.2.1]
                  have b1 := B_bound_T17_123 hTnm1_17
                  have b2 := B_bound_T12_123 hTn12
                  omega
                omega
              · cases rev2 with
                | nil =>
                    have hrs_eq : rs = [Tnm1, Tn] := by simpa using hrs2
                    have hflat : rs.flatten ≠ [] := by
                      rw [hrs_eq]; simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
                      intro h0; have := congrArg List.length h0
                      simp only [List.length_append, List.length_nil] at this
                      rw [hTnm1_12.1, hTn12.1] at this; omega
                    have hc := raney_forward_contracting hM hb (p := rs) (q := []) (by simp) hflat
                    rw [hrs_eq] at hc
                    simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
                      List.length_append, E_append] at hc
                    rw [hTnm1_12.1, hTnm1_12.2.1, hTn12.1, hTn12.2.1] at hc
                    exact absurd hc (by decide)
                | cons Tnm2 rev3 =>
                    have hrs3 : rs = rev3.reverse ++ [Tnm2, Tnm1, Tn] := by
                      simpa [List.reverse_cons, List.append_assoc] using hrs2
                    have hTnm2_mem : T17_123 Tnm2 ∨ T12_123 Tnm2 := hrmem Tnm2 (by rw [hrs3]; simp)
                    rcases hTnm2_mem with hTnm2_17 | hTnm2_12
                    · obtain ⟨_, _, _, _, hle⟩ := raney_backward_bound hM hb hrs3
                      simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
                        List.length_append, E_append] at hle
                      rw [hTnm2_17.1, hTnm2_17.2.1, hTnm1_12.1, hTnm1_12.2.1, hTn12.1, hTn12.2.1] at hle
                      have hB3 : B (Tnm2 ++ (Tnm1 ++ Tn)) ≤ 8432980106002896352441 := by
                        rw [B_append, B_append, List.length_append,
                            hTnm1_12.1, hTn12.1, hTnm2_17.2.1, hTnm1_12.2.1]
                        have b1 := B_bound_T17_123 hTnm2_17
                        have b2 := B_bound_T12_123 hTnm1_12
                        have b3 := B_bound_T12_123 hTn12
                        omega
                      omega
                    · obtain ⟨u', v', hts', hrot'⟩ := rot_rot_is_rot ⟨u, v, htsEq, rfl⟩ hrs3
                      exact False.elim (hno3 u' v' Tnm2 Tnm1 Tn rev3.reverse hts'
                        (by simpa [List.cons_append] using hrot'.symm)
                        ⟨hTnm2_12, hTnm1_12, hTn12⟩)
  exact no_T17_123_threeTile_walk_le_20055 hT0_17 (hrmem T1 hmem1) (hrmem T2 hmem2)
    hM hM_le hW0 hW1 hW2

-- ============================================================================
-- 7. Exact `+1` vs `-1` Mixed-Slope `e ∈ {1, 2, 3}` Dichotomy
--    on `C_8^{(1,2,3)} ∪ E_4^{(1,2,3)}` (`Tile123 8 13 ∪ Tile123 4 6`)
-- ============================================================================

def hasTwoTileC8_123 (x : Nat) : Bool :=
  match runTile123 13 8 0 x with
  | none => false
  | some y1 => (runTile123 13 8 0 y1).isSome

private theorem no_C8_123_twoTile_walk_le_255 :
    ∀ {T0 T1 : Word} {x z1 z2 : Nat},
      C8_123 T0 → C8_123 T1 → OddPos x → x ≤ 255 →
      Walk 1 T0 x z1 → Walk 1 T1 z1 z2 → False := by
  intro T0 T1 x z1 z2 h0 h1 hx hle hw0 hw1
  have hr0 : runTile123 13 8 0 x = some z1 := by
    have := runTile123_of_walk 13 h0.2.2 hw0 (by rw [h0.2.1]); simpa [h0.1] using this
  have hr1 : runTile123 13 8 0 z1 = some z2 := by
    have := runTile123_of_walk 13 h1.2.2 hw1 (by rw [h1.2.1]); simpa [h1.1] using this
  have htrue : hasTwoTileC8_123 x = true := by simp [hasTwoTileC8_123, hr0, hr1]
  have hfalse : hasTwoTileC8_123 (2 * (x / 2) + 1) = false :=
    allFalsePow2_sound (P := fun k => hasTwoTileC8_123 (2 * k + 1)) (d := 7) (lo := 0) (n := x / 2)
      (by decide +kernel) (by omega) (by omega)
  have hxEq : 2 * (x / 2) + 1 = x := by have := hx.2; omega
  rw [hxEq, htrue] at hfalse
  exact Bool.noConfusion hfalse

/-- The minus sign allows an E4 singleton. The plus sign excludes rotations
    avoiding E4 E4 and E4 C8 E4. Since C8 E4 expands, two initial C8 tiles are forced. -/
theorem sign_asymmetry_C8_E4_123 :
    (∃ T, E4_123 T ∧ Cycle (-1) T) ∧
    (∀ ts : List Word, ts ≠ [] →
      (∀ T ∈ ts, C8_123 T ∨ E4_123 T) →
      NoCyclicPair E4_123 ts → NoCyclicABA E4_123 C8_123 ts →
      ¬ Cycle 1 ts.flatten) := by
  constructor
  · refine ⟨[1, 2, 1, 2], ⟨rfl, rfl, ?_⟩, ⟨⟨by decide, ?_⟩, 5, ⟨by decide, by decide⟩, ?_⟩⟩
    · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> decide
    · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> decide
    · refine ⟨7, ⟨by decide, by decide⟩, by decide,
              5, ⟨by decide, by decide⟩, by decide,
              7, ⟨by decide, by decide⟩, by decide,
              5, ⟨by decide, by decide⟩, by decide, rfl⟩
  · intro ts hne hmem hno2 hnoABA ⟨_, x, hx, hwalk⟩
    have htw : TileWalk 1 ts x x := tileWalk_of_walk_flatten ts x x hx hwalk
    obtain ⟨u, v, M, htsEq, hM, hb⟩ := tile_cycle_rotate_max hx htw
    let rs := v ++ u
    change TileWalkBounded 1 M rs M M at hb
    have hrs_ne : rs ≠ [] := by
      intro hr0
      have hlen : ts.length = rs.length := by simp [rs, htsEq, Nat.add_comm]
      rw [hr0] at hlen; exact hne (List.eq_nil_of_length_eq_zero hlen)
    have hrmem : ∀ T ∈ rs, C8_123 T ∨ E4_123 T := by
      intro T hT; apply hmem T; rw [htsEq]
      simp only [rs, List.mem_append] at hT ⊢; exact hT.symm
    obtain ⟨T0, T1, z1, z2, hmem0, hmem1, _, _, hW0, hW1, hcon0, hcon01⟩ :=
      raney_periodic_two_tile hrs_ne hM hb
    have hT0_C8 : C8_123 T0 := by
      rcases hrmem T0 hmem0 with h8 | h4
      · exact h8
      · have hne0 : T0 ≠ [] := by intro h0; have := h4.1; rw [h0] at this; exact absurd this (by decide)
        have hc := hcon0 hne0; rw [h4.1, h4.2.1] at hc; exact absurd hc (by decide)
    have hT1_C8 : C8_123 T1 := by
      rcases hrmem T1 hmem1 with h8 | h4
      · exact h8
      · have hne01 : T0 ++ T1 ≠ [] := by
          intro h0; have := congrArg List.length h0
          simp only [List.length_append, List.length_nil] at this; rw [hT0_C8.1, h4.1] at this; omega
        have hc := hcon01 hne01
        simp only [List.length_append, E_append] at hc
        rw [hT0_C8.1, hT0_C8.2.1, h4.1, h4.2.1] at hc
        exact absurd hc (by decide)
    have hM_le : M ≤ 129 := by
      cases hrev : rs.reverse with
      | nil =>
          have h0 : rs = [] := by simpa using congrArg List.reverse hrev
          exact False.elim (hrs_ne h0)
      | cons Tn rev1 =>
          have hrs1 : rs = rev1.reverse ++ [Tn] := by
            have := congrArg List.reverse hrev; simpa [List.reverse_cons] using this
          rcases hrmem Tn (by rw [hrs1]; simp) with hTn8 | hTn4
          · obtain ⟨_, _, _, _, hle⟩ := raney_backward_bound hM hb hrs1
            simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hle
            rw [hTn8.1, hTn8.2.1] at hle
            have hb8 := B_bound_C8_123 hTn8
            omega
          · cases rev1 with
            | nil =>
                have hrs_eq : rs = [Tn] := by simpa using hrs1
                have hflat : rs.flatten ≠ [] := by
                  rw [hrs_eq]; simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
                  intro h0; have := hTn4.1; rw [h0] at this; exact absurd this (by decide)
                have hc := raney_forward_contracting hM hb (p := rs) (q := []) (by simp) hflat
                rw [hrs_eq] at hc; simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hc
                rw [hTn4.1, hTn4.2.1] at hc; exact absurd hc (by decide)
            | cons Tnm1 rev2 =>
                have hrs2 : rs = rev2.reverse ++ [Tnm1, Tn] := by
                  simpa [List.reverse_cons, List.append_assoc] using hrs1
                have hTnm1_8 : C8_123 Tnm1 := by
                  rcases hrmem Tnm1 (by rw [hrs2]; simp) with h8 | h4
                  · exact h8
                  · obtain ⟨u', v', hts', hrot'⟩ := rot_rot_is_rot ⟨u, v, htsEq, rfl⟩ hrs2
                    exact False.elim (hno2 u' v' Tnm1 Tn rev2.reverse hts'
                      (by simpa [List.cons_append] using hrot'.symm) ⟨h4, hTn4⟩)
                cases rev2 with
                | nil =>
                    have hrs_eq : rs = [Tnm1, Tn] := by simpa using hrs2
                    have hflat : rs.flatten ≠ [] := by
                      rw [hrs_eq]; simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
                      intro h0; have := congrArg List.length h0
                      simp only [List.length_append, List.length_nil] at this
                      rw [hTnm1_8.1, hTn4.1] at this; omega
                    have hc := raney_forward_contracting hM hb (p := rs) (q := []) (by simp) hflat
                    rw [hrs_eq] at hc
                    simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
                      List.length_append, E_append] at hc
                    rw [hTnm1_8.1, hTnm1_8.2.1, hTn4.1, hTn4.2.1] at hc
                    exact absurd hc (by decide)
                | cons Tnm2 rev3 =>
                    have hrs3 : rs = rev3.reverse ++ [Tnm2, Tnm1, Tn] := by
                      simpa [List.reverse_cons, List.append_assoc] using hrs2
                    have hTnm2_8 : C8_123 Tnm2 := by
                      rcases hrmem Tnm2 (by rw [hrs3]; simp) with h8 | h4
                      · exact h8
                      · obtain ⟨u', v', hts', hrot'⟩ := rot_rot_is_rot ⟨u, v, htsEq, rfl⟩ hrs3
                        exact False.elim (hnoABA u' v' Tnm2 Tnm1 Tn rev3.reverse hts'
                          (by simpa [List.cons_append] using hrot'.symm) ⟨h4, hTnm1_8, hTn4⟩)
                    obtain ⟨_, _, _, _, hle⟩ := raney_backward_bound hM hb hrs3
                    simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
                      List.length_append, E_append] at hle
                    rw [hTnm2_8.1, hTnm2_8.2.1, hTnm1_8.1, hTnm1_8.2.1, hTn4.1, hTn4.2.1] at hle
                    have hB3 : B (Tnm2 ++ (Tnm1 ++ Tn)) ≤ 104728408547 := by
                      rw [B_append, B_append, List.length_append,
                          hTnm1_8.1, hTn4.1, hTnm2_8.2.1, hTnm1_8.2.1]
                      have b1 := B_bound_C8_123 hTnm2_8
                      have b2 := B_bound_C8_123 hTnm1_8
                      have b3 := B_bound_E4_123 hTn4
                      omega
                    omega
    exact no_C8_123_twoTile_walk_le_255 hT0_C8 hT1_C8 hM (by omega) hW0 hW1

-- ============================================================================
-- 8. Zero-Spacing `r ≤ 3` `e ∈ {1, 2, 3}` Exclusion
--    `no_C8_A7_123_burst3_cycle` + Exact `e = 3` Phase-Transition Witnesses
-- ============================================================================

def hasThreeTileC8A7_123 (x : Nat) : Bool :=
  match runTile123 13 8 0 x with
  | none => false
  | some y1 =>
      let b1 := match runTile123 13 8 0 y1 with
        | none => false
        | some y2 => (runTile123 13 8 0 y2).isSome || (runTile123 11 7 0 y2).isSome
      let b2 := match runTile123 11 7 0 y1 with
        | none => false
        | some y2 => (runTile123 13 8 0 y2).isSome || (runTile123 11 7 0 y2).isSome
      b1 || b2

private theorem no_C8_A7_123_threeTile_walk_le_1492 :
    ∀ {T0 T1 T2 : Word} {x z1 z2 z3 : Nat},
      C8_123 T0 → (C8_123 T1 ∨ A7_123 T1) → (C8_123 T2 ∨ A7_123 T2) →
      OddPos x → x ≤ 1492 →
      Walk 1 T0 x z1 → Walk 1 T1 z1 z2 → Walk 1 T2 z2 z3 → False := by
  intro T0 T1 T2 x z1 z2 z3 h0 h1 h2 hx hle hw0 hw1 hw2
  have hr0 : runTile123 13 8 0 x = some z1 := by
    have := runTile123_of_walk 13 h0.2.2 hw0 (by rw [h0.2.1]); simpa [h0.1] using this
  have h2ok : ((runTile123 13 8 0 z2).isSome || (runTile123 11 7 0 z2).isSome) = true := by
    rcases h2 with h8 | h7
    · have hr2 : runTile123 13 8 0 z2 = some z3 := by
        have := runTile123_of_walk 13 h8.2.2 hw2 (by rw [h8.2.1]); simpa [h8.1] using this
      simp [hr2]
    · have hr2 : runTile123 11 7 0 z2 = some z3 := by
        have := runTile123_of_walk 11 h7.2.2 hw2 (by rw [h7.2.1]); simpa [h7.1] using this
      simp [hr2]
  have htrue : hasThreeTileC8A7_123 x = true := by
    unfold hasThreeTileC8A7_123
    rw [hr0]
    rcases h1 with h8 | h7
    · have hr1 : runTile123 13 8 0 z1 = some z2 := by
        have := runTile123_of_walk 13 h8.2.2 hw1 (by rw [h8.2.1]); simpa [h8.1] using this
      dsimp only; rw [hr1]; dsimp only; simp only [h2ok, Bool.true_or]
    · have hr1 : runTile123 11 7 0 z1 = some z2 := by
        have := runTile123_of_walk 11 h7.2.2 hw1 (by rw [h7.2.1]); simpa [h7.1] using this
      dsimp only; rw [hr1]; dsimp only; simp only [h2ok, Bool.or_true]
  have hfalse : (if 2 * (x / 2) + 1 ≤ 1492 then hasThreeTileC8A7_123 (2 * (x / 2) + 1) else false) = false :=
    allFalsePow2_sound (P := fun k => if 2 * k + 1 ≤ 1492 then hasThreeTileC8A7_123 (2 * k + 1) else false)
      (d := 10) (lo := 0) (n := x / 2) (by decide +kernel) (by omega) (by omega)
  have hxEq : 2 * (x / 2) + 1 = x := by have := hx.2; omega
  rw [hxEq, ite_eq_left hle, htrue] at hfalse
  exact Bool.noConfusion hfalse

/-- **Zero-Spacing `r ≤ 3` `e ∈ {1, 2, 3}` Mixed-Slope Exclusion (`no_C8_A7_123_burst3_cycle`):**
    No positive `3n + 1` cycle exists in `C_8^{(1,2,3)} ∪ A_7^{(1,2,3)}` with max expanding
    burst `r ≤ 3` (`NoCyclicQuad A7_123 ts`, no further spacing or lower bound on `x_min`, `X_max = 1,492 < 3,769`). -/
theorem no_C8_A7_123_burst3_cycle (ts : List Word)
    (hne : ts ≠ [])
    (hmem : ∀ T ∈ ts, C8_123 T ∨ A7_123 T)
    (hno4 : NoCyclicQuad A7_123 ts) :
    ¬ Cycle 1 ts.flatten := by
  intro ⟨_, x, hx, hwalk⟩
  have htw : TileWalk 1 ts x x := tileWalk_of_walk_flatten ts x x hx hwalk
  obtain ⟨u, v, M, htsEq, hM, hb⟩ := tile_cycle_rotate_max hx htw
  let rs := v ++ u
  change TileWalkBounded 1 M rs M M at hb
  have hrs_ne : rs ≠ [] := by
    intro hr0
    have hlen : ts.length = rs.length := by simp [rs, htsEq, Nat.add_comm]
    rw [hr0] at hlen; exact hne (List.eq_nil_of_length_eq_zero hlen)
  have hrmem : ∀ T ∈ rs, C8_123 T ∨ A7_123 T := by
    intro T hT; apply hmem T; rw [htsEq]
    simp only [rs, List.mem_append] at hT ⊢; exact hT.symm
  obtain ⟨T0, T1, T2, z1, z2, z3, hmem0, hmem1, hmem2, _, _, _, hW0, hW1, hW2, hcon0, _, _⟩ :=
    raney_periodic_three_tile hrs_ne hM hb
  have hT0_C8 : C8_123 T0 := by
    rcases hrmem T0 hmem0 with h8 | h7
    · exact h8
    · have hne0 : T0 ≠ [] := by intro h0; have := h7.1; rw [h0] at this; exact absurd this (by decide)
      have hc := hcon0 hne0; rw [h7.1, h7.2.1] at hc; exact absurd hc (by decide)
  have hM_le : M ≤ 1492 := by
    cases hrev : rs.reverse with
    | nil =>
        have h0 : rs = [] := by simpa using congrArg List.reverse hrev
        exact False.elim (hrs_ne h0)
    | cons Tn rev1 =>
        have hrs1 : rs = rev1.reverse ++ [Tn] := by
          have := congrArg List.reverse hrev; simpa [List.reverse_cons] using this
        rcases hrmem Tn (by rw [hrs1]; simp) with hTn8 | hTn7
        · obtain ⟨_, _, _, _, hle⟩ := raney_backward_bound hM hb hrs1
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hle
          rw [hTn8.1, hTn8.2.1] at hle; have b8 := B_bound_C8_123 hTn8; omega
        · cases rev1 with
          | nil =>
              have hrs_eq : rs = [Tn] := by simpa using hrs1
              have hflat : rs.flatten ≠ [] := by
                rw [hrs_eq]; simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
                intro h0; have := hTn7.1; rw [h0] at this; exact absurd this (by decide)
              have hc := raney_forward_contracting hM hb (p := rs) (q := []) (by simp) hflat
              rw [hrs_eq] at hc; simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hc
              rw [hTn7.1, hTn7.2.1] at hc; exact absurd hc (by decide)
          | cons Tnm1 rev2 =>
              have hrs2 : rs = rev2.reverse ++ [Tnm1, Tn] := by
                simpa [List.reverse_cons, List.append_assoc] using hrs1
              rcases hrmem Tnm1 (by rw [hrs2]; simp) with hTnm1_8 | hTnm1_7
              · obtain ⟨_, _, _, _, hle⟩ := raney_backward_bound hM hb hrs2
                simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
                  List.length_append, E_append] at hle
                rw [hTnm1_8.1, hTnm1_8.2.1, hTn7.1, hTn7.2.1] at hle
                have hB2 : B (Tnm1 ++ Tn) ≤ 302204753 := by
                  rw [B_append, hTn7.1, hTnm1_8.2.1]
                  have b1 := B_bound_C8_123 hTnm1_8; have b2 := B_bound_A7_123 hTn7; omega
                omega
              · cases rev2 with
                | nil =>
                    have hrs_eq : rs = [Tnm1, Tn] := by simpa using hrs2
                    have hflat : rs.flatten ≠ [] := by
                      rw [hrs_eq]; simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
                      intro h0; have := congrArg List.length h0
                      simp only [List.length_append, List.length_nil] at this
                      rw [hTnm1_7.1, hTn7.1] at this; omega
                    have hc := raney_forward_contracting hM hb (p := rs) (q := []) (by simp) hflat
                    rw [hrs_eq] at hc
                    simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
                      List.length_append, E_append] at hc
                    rw [hTnm1_7.1, hTnm1_7.2.1, hTn7.1, hTn7.2.1] at hc; exact absurd hc (by decide)
                | cons Tnm2 rev3 =>
                    have hrs3 : rs = rev3.reverse ++ [Tnm2, Tnm1, Tn] := by
                      simpa [List.reverse_cons, List.append_assoc] using hrs2
                    rcases hrmem Tnm2 (by rw [hrs3]; simp) with hTnm2_8 | hTnm2_7
                    · obtain ⟨_, _, _, _, hle⟩ := raney_backward_bound hM hb hrs3
                      simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
                        List.length_append, E_append] at hle
                      rw [hTnm2_8.1, hTnm2_8.2.1, hTnm1_7.1, hTnm1_7.2.1, hTn7.1, hTn7.2.1] at hle
                      have hB3 : B (Tnm2 ++ (Tnm1 ++ Tn)) ≤ 932326818043 := by
                        rw [B_append, B_append, List.length_append,
                            hTnm1_7.1, hTn7.1, hTnm2_8.2.1, hTnm1_7.2.1]
                        have b1 := B_bound_C8_123 hTnm2_8
                        have b2 := B_bound_A7_123 hTnm1_7
                        have b3 := B_bound_A7_123 hTn7
                        omega
                      omega
                    · cases rev3 with
                      | nil =>
                          have hrs_eq : rs = [Tnm2, Tnm1, Tn] := by simpa using hrs3
                          have hflat : rs.flatten ≠ [] := by
                            rw [hrs_eq]; simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
                            intro h0; have := congrArg List.length h0
                            simp only [List.length_append, List.length_nil] at this
                            rw [hTnm2_7.1, hTnm1_7.1, hTn7.1] at this; omega
                          have hc := raney_forward_contracting hM hb (p := rs) (q := []) (by simp) hflat
                          rw [hrs_eq] at hc
                          simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
                            List.length_append, E_append] at hc
                          rw [hTnm2_7.1, hTnm2_7.2.1, hTnm1_7.1, hTnm1_7.2.1, hTn7.1, hTn7.2.1] at hc
                          exact absurd hc (by decide)
                      | cons Tnm3 rev4 =>
                          have hrs4 : rs = rev4.reverse ++ [Tnm3, Tnm2, Tnm1, Tn] := by
                            simpa [List.reverse_cons, List.append_assoc] using hrs3
                          rcases hrmem Tnm3 (by rw [hrs4]; simp) with hTnm3_8 | hTnm3_7
                          · obtain ⟨_, _, _, _, hle⟩ := raney_backward_bound hM hb hrs4
                            simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
                              List.length_append, E_append] at hle
                            rw [hTnm3_8.1, hTnm3_8.2.1, hTnm2_7.1, hTnm2_7.2.1,
                                hTnm1_7.1, hTnm1_7.2.1, hTn7.1, hTn7.2.1] at hle
                            have hB4 : B (Tnm3 ++ (Tnm2 ++ (Tnm1 ++ Tn))) ≤ 2594836238639177 := by
                              rw [B_append, B_append, B_append, List.length_append, List.length_append,
                                  hTnm2_7.1, hTnm1_7.1, hTn7.1,
                                  hTnm3_8.2.1, hTnm2_7.2.1, hTnm1_7.2.1]
                              have b1 := B_bound_C8_123 hTnm3_8
                              have b2 := B_bound_A7_123 hTnm2_7
                              have b3 := B_bound_A7_123 hTnm1_7
                              have b4 := B_bound_A7_123 hTn7
                              omega
                            omega
                          · obtain ⟨u', v', hts', hrot'⟩ := rot_rot_is_rot ⟨u, v, htsEq, rfl⟩ hrs4
                            exact False.elim (hno4 u' v' Tnm3 Tnm2 Tnm1 Tn rev4.reverse hts'
                              (by simpa [List.cons_append] using hrot'.symm)
                              ⟨hTnm3_7, hTnm2_7, hTnm1_7, hTn7⟩)
  exact no_C8_A7_123_threeTile_walk_le_1492 hT0_C8 (hrmem T1 hmem1) (hrmem T2 hmem2)
    hM hM_le hW0 hW1 hW2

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
          have := Nat.div_add_mod (3 * x + 1) (2 ^ e); omega
        have hcast := congrArg (fun n : Nat => (n : Int)) hnat
        simpa [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] using hcast
      · exact Bool.noConfusion h

/-- A local maximum at burst length three. This window does not assert closure. -/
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
  refine ⟨⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩, by decide, by decide,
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

/-- A local maximum at burst length four. This window does not assert closure. -/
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
  refine ⟨⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩, by decide, by decide,
    walk1_of_checkExactWalk1 (by decide),
    walk1_of_checkExactWalk1 (by decide),
    walk1_of_checkExactWalk1 (by decide),
    walk1_of_checkExactWalk1 (by decide),
    walk1_of_checkExactWalk1 (by decide),
    walk1_of_checkExactWalk1 (by decide),
    by decide, by decide, by decide, by decide, by decide, by decide⟩
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end RaneyE3

#print axioms RaneyE3.B_append
#print axioms RaneyE3.B_le_max_12
#print axioms RaneyE3.B_le_max_123
#print axioms RaneyE3.tile_cycle_rotate_max
#print axioms RaneyE3.raney_forward_contracting
#print axioms RaneyE3.raney_backward_bound
#print axioms RaneyE3.raney_periodic_two_tile
#print axioms RaneyE3.raney_periodic_three_tile
#print axioms RaneyE3.no_T17_twoTile_walk_le_57181
#print axioms RaneyE3.no_T17_T12_cycle_of_ceiling_57181
#print axioms RaneyE3.no_T17_T12_123_burst2_cycle
#print axioms RaneyE3.sign_asymmetry_C8_E4_123
#print axioms RaneyE3.no_C8_A7_123_burst3_cycle
#print axioms RaneyE3.T17_T12_123_r3_e3_phase_transition_witness
#print axioms RaneyE3.C8_A7_123_r4_e3_phase_transition_witness
