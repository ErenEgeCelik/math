import Init

namespace GtN40643

def betaW : List Nat → Nat
  | [] => 0
  | e :: w => e + betaW w

def dateAt (w : List Nat) (i : Nat) : Nat :=
  betaW (w.take i)

def OddN (x : Nat) : Prop := x % 2 = 1

def syrStep (x e z : Nat) : Prop :=
  OddN x ∧ 0 < e ∧ OddN z ∧ 3 * x + 1 = 2 ^ e * z

def Run (x : Nat) : List Nat → Nat → Prop
  | [], z => x = z ∧ OddN x
  | e :: w, z => ∃ u, syrStep x e u ∧ Run u w z

def Lock (p c x y : Nat) : Prop :=
  c * (y + 1) = p * (x + 1)

def orbitAt (x : Nat) : List Nat → Nat → Nat
  | [], _ => x
  | _, 0 => x
  | e :: w, i + 1 => orbitAt ((3 * x + 1) / 2 ^ e) w i

def rawAt (x : Nat) (w : List Nat) (i : Nat) : Nat :=
  2 ^ dateAt w i * orbitAt x w i

def t2Host : List Nat → List Nat
  | [] => []
  | s :: rest => List.replicate s 1 ++ [1, 1, 1, 8, 1] ++ t2Host rest

def t2Visitor : List Nat → List Nat
  | [] => []
  | s :: rest => List.replicate s 1 ++ [3, 2, 2, 2, 3] ++ t2Visitor rest

def host89 : List (Bool × Nat) → List Nat
  | [] => []
  | (b, s) :: rest => List.replicate s 1 ++ [1, 1, 1, if b then 9 else 8, 1] ++ host89 rest

def vis19 : List (Bool × Nat) → List Nat
  | [] => []
  | (b, s) :: rest =>
      List.replicate s 1 ++ (if b then [2, 2, 3, 3, 3] else [2, 2, 3, 1, 4]) ++ vis19 rest

def altHostAux : Bool → List Nat → List Nat
  | _, [] => []
  | false, s :: rest => List.replicate s 1 ++ [1, 1, 1, 8, 1, 1] ++ altHostAux true rest
  | true, s :: rest => List.replicate s 1 ++ [1, 1, 9, 1, 1, 1] ++ altHostAux false rest

def altVisAux : Bool → List Nat → List Nat
  | _, [] => []
  | false, s :: rest => List.replicate s 1 ++ [2, 2, 2, 1, 3, 2] ++ altVisAux true rest
  | true, s :: rest => List.replicate s 1 ++ [4, 2, 1, 1, 2, 5] ++ altVisAux false rest

def altHost (slacks : List Nat) : List Nat := altHostAux false slacks
def altVis (slacks : List Nat) : List Nat := altVisAux false slacks

def finalLag (n : Nat) : Nat := if n % 2 = 0 then 3 else 2
def finalDen (n : Nat) : Nat := if n % 2 = 0 then 72 else 36

/-! ## Elementary word, date, and Syracuse-run helpers -/

private def rW : List Nat → Nat
  | [] => 0
  | e :: w => 3 ^ w.length + 2 ^ e * rW w

private theorem betaW_append (a b : List Nat) : betaW (a ++ b) = betaW a + betaW b := by
  induction a with
  | nil => simp [betaW]
  | cons e a ih => simp [betaW, ih, Nat.add_assoc]

private theorem betaW_replicate_one (s : Nat) : betaW (List.replicate s 1) = s := by
  induction s with
  | zero => simp [betaW]
  | succ s ih => rw [List.replicate_succ, betaW, ih]; omega

private theorem dateAt_zero (w : List Nat) : dateAt w 0 = 0 := by
  simp [dateAt, betaW]

private theorem dateAt_append_left (a b : List Nat) (i : Nat) (hi : i ≤ a.length) :
    dateAt (a ++ b) i = dateAt a i := by
  simp [dateAt, List.take_append_of_le_length hi]

private theorem dateAt_append_right (a b : List Nat) (k : Nat) :
    dateAt (a ++ b) (a.length + k) = betaW a + dateAt b k := by
  unfold dateAt
  rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, betaW_append]

private theorem dateAt_replicate_one (s i : Nat) (hi : i ≤ s) :
    dateAt (List.replicate s 1) i = i := by
  simp [dateAt, List.take_replicate, Nat.min_eq_left hi, betaW_replicate_one]

private theorem dateAt_replicate_one_append (s : Nat) (b : List Nat) (i : Nat) (hi : i ≤ s) :
    dateAt (List.replicate s 1 ++ b) i = i := by
  rw [dateAt_append_left _ _ i (by simp [hi]), dateAt_replicate_one s i hi]

private theorem dateAt_replicate_one_append_add (s : Nat) (b : List Nat) (k : Nat) :
    dateAt (List.replicate s 1 ++ b) (s + k) = s + dateAt b k := by
  have h := dateAt_append_right (List.replicate s 1) b k
  simp [betaW_replicate_one] at h
  exact h

private theorem dateAt_succ {w : List Nat} {i : Nat} (hi : i < w.length) :
    dateAt w (i + 1) = dateAt w i + w[i] := by
  induction w generalizing i with
  | nil => simp at hi
  | cons e w ih =>
      cases i with
      | zero => simp [dateAt, betaW]
      | succ i =>
          have := ih (by simpa using hi)
          simp only [dateAt, List.take_succ_cons, betaW, List.getElem_cons_succ] at this ⊢
          omega

private theorem t2Host_length_eq (slacks : List Nat) :
    (t2Visitor slacks).length = (t2Host slacks).length := by
  induction slacks with
  | nil => rfl
  | cons s rest ih => simp [t2Host, t2Visitor, ih]

private theorem t2Host_startsWithOnes3 (slacks : List Nat) :
    t2Host slacks = [] ∨ ∃ r, t2Host slacks = 1 :: 1 :: 1 :: r := by
  cases slacks with
  | nil => left; rfl
  | cons s rest =>
      right
      cases s with
      | zero => exact ⟨8 :: 1 :: t2Host rest, by simp [t2Host]⟩
      | succ s1 =>
          cases s1 with
          | zero => exact ⟨1 :: 8 :: 1 :: t2Host rest, by simp [t2Host, List.replicate_succ]⟩
          | succ s2 =>
              cases s2 with
              | zero =>
                  exact ⟨1 :: 1 :: 8 :: 1 :: t2Host rest, by simp [t2Host, List.replicate_succ]⟩
              | succ s3 =>
                  exact ⟨List.replicate s3 1 ++ [1, 1, 1, 8, 1] ++ t2Host rest,
                    by simp [t2Host, List.replicate_succ]⟩

/-! ## T2 degree-4 date identity and divisibility by 127 -/

private theorem t2_stencil_step_eq (a0 a1 a2 a3 a4 b : Nat)
    (h :
      (a1 = a0 + 1 ∧ a2 = a0 + 2 ∧ a3 = a0 + 3 ∧ a4 = a0 + 4 ∧ b = a0 + 1) ∨
      (a1 = a0 + 1 ∧ a2 = a0 + 2 ∧ a3 = a0 + 3 ∧ a4 = a0 + 11 ∧ b = a0 + 3) ∨
      (a1 = a0 + 1 ∧ a2 = a0 + 2 ∧ a3 = a0 + 10 ∧ a4 = a0 + 11 ∧ b = a0 + 4) ∨
      (a1 = a0 + 1 ∧ a2 = a0 + 9 ∧ a3 = a0 + 10 ∧ a4 = a0 + 11 ∧ b = a0 + 5) ∨
      (a1 = a0 + 8 ∧ a2 = a0 + 9 ∧ a3 = a0 + 10 ∧ a4 = a0 + 11 ∧ b = a0 + 6)) :
    1536 * 2 ^ a0 + 128 * 2 ^ a1 + 32 * 2 ^ a2 + 8 * 2 ^ a3 + 3 * 2 ^ a4 = 1016 * 2 ^ b := by
  rcases h with ⟨h1, h2, h3, h4, hb⟩ | ⟨h1, h2, h3, h4, hb⟩ | ⟨h1, h2, h3, h4, hb⟩ |
    ⟨h1, h2, h3, h4, hb⟩ | ⟨h1, h2, h3, h4, hb⟩ <;>
    subst h1 <;> subst h2 <;> subst h3 <;> subst h4 <;> subst hb <;>
    simp only [Nat.pow_add] <;> omega

private theorem t2_gap_pattern (slacks : List Nat) (i : Nat)
    (hi : i + 4 ≤ (t2Host slacks).length) :
    let h := t2Host slacks
    let v := t2Visitor slacks
    let d0 := dateAt h i
    (dateAt h (i + 1) = d0 + 1 ∧ dateAt h (i + 2) = d0 + 2 ∧
      dateAt h (i + 3) = d0 + 3 ∧ dateAt h (i + 4) = d0 + 4 ∧ dateAt v (i + 1) = d0 + 1) ∨
    (dateAt h (i + 1) = d0 + 1 ∧ dateAt h (i + 2) = d0 + 2 ∧
      dateAt h (i + 3) = d0 + 3 ∧ dateAt h (i + 4) = d0 + 11 ∧ dateAt v (i + 1) = d0 + 3) ∨
    (dateAt h (i + 1) = d0 + 1 ∧ dateAt h (i + 2) = d0 + 2 ∧
      dateAt h (i + 3) = d0 + 10 ∧ dateAt h (i + 4) = d0 + 11 ∧ dateAt v (i + 1) = d0 + 4) ∨
    (dateAt h (i + 1) = d0 + 1 ∧ dateAt h (i + 2) = d0 + 9 ∧
      dateAt h (i + 3) = d0 + 10 ∧ dateAt h (i + 4) = d0 + 11 ∧ dateAt v (i + 1) = d0 + 5) ∨
    (dateAt h (i + 1) = d0 + 8 ∧ dateAt h (i + 2) = d0 + 9 ∧
      dateAt h (i + 3) = d0 + 10 ∧ dateAt h (i + 4) = d0 + 11 ∧ dateAt v (i + 1) = d0 + 6) := by
  induction slacks generalizing i with
  | nil => simp [t2Host] at hi
  | cons s rest ih =>
      have hH_eq : t2Host (s :: rest) = List.replicate s 1 ++ ([1, 1, 1, 8, 1] ++ t2Host rest) := by
        simp [t2Host, List.append_assoc]
      have hV_eq :
          t2Visitor (s :: rest) = List.replicate s 1 ++ ([3, 2, 2, 2, 3] ++ t2Visitor rest) := by
        simp [t2Visitor, List.append_assoc]
      have hlen : (t2Host (s :: rest)).length = s + 5 + (t2Host rest).length := by
        rw [hH_eq]; simp; omega
      have hdtH_le : ∀ j, j ≤ s + 3 → dateAt (t2Host (s :: rest)) j = j := by
        intro j hj
        rw [hH_eq]
        by_cases hjs : j ≤ s
        · exact dateAt_replicate_one_append s _ j hjs
        · have hk : j = s + (j - s) := by omega
          rw [hk, dateAt_replicate_one_append_add]
          have hcas : j - s = 1 ∨ j - s = 2 ∨ j - s = 3 := by omega
          rcases hcas with hc | hc | hc <;> rw [hc] <;> simp [dateAt, betaW]
      have hdtH_s4 : dateAt (t2Host (s :: rest)) (s + 4) = s + 11 := by
        rw [hH_eq, dateAt_replicate_one_append_add]; simp [dateAt, betaW]
      have hdtH_tail : ∀ k, dateAt (t2Host (s :: rest)) (s + 5 + k) = s + 12 + dateAt (t2Host rest) k := by
        intro k
        rw [hH_eq, show s + 5 + k = s + (5 + k) by omega, dateAt_replicate_one_append_add]
        have h5 := dateAt_append_right [1, 1, 1, 8, 1] (t2Host rest) k
        change dateAt ([1, 1, 1, 8, 1] ++ t2Host rest) (5 + k) = 12 + dateAt (t2Host rest) k at h5
        rw [h5]; omega
      have hdtV_le : ∀ j, j ≤ s → dateAt (t2Visitor (s :: rest)) j = j := by
        intro j hj; rw [hV_eq]; exact dateAt_replicate_one_append s _ j hj
      have hdtV_s1 : dateAt (t2Visitor (s :: rest)) (s + 1) = s + 3 := by
        rw [hV_eq, dateAt_replicate_one_append_add]; simp [dateAt, betaW]
      have hdtV_s2 : dateAt (t2Visitor (s :: rest)) (s + 2) = s + 5 := by
        rw [hV_eq, dateAt_replicate_one_append_add]; simp [dateAt, betaW]
      have hdtV_s3 : dateAt (t2Visitor (s :: rest)) (s + 3) = s + 7 := by
        rw [hV_eq, dateAt_replicate_one_append_add]; simp [dateAt, betaW]
      have hdtV_s4 : dateAt (t2Visitor (s :: rest)) (s + 4) = s + 9 := by
        rw [hV_eq, dateAt_replicate_one_append_add]; simp [dateAt, betaW]
      have hdtV_s5 : dateAt (t2Visitor (s :: rest)) (s + 5) = s + 12 := by
        rw [hV_eq, dateAt_replicate_one_append_add]; simp [dateAt, betaW]
      have hdtV_tail : ∀ k, dateAt (t2Visitor (s :: rest)) (s + 5 + k) = s + 12 + dateAt (t2Visitor rest) k := by
        intro k
        rw [hV_eq, show s + 5 + k = s + (5 + k) by omega, dateAt_replicate_one_append_add]
        have h5 := dateAt_append_right [3, 2, 2, 2, 3] (t2Visitor rest) k
        change dateAt ([3, 2, 2, 2, 3] ++ t2Visitor rest) (5 + k) = 12 + dateAt (t2Visitor rest) k at h5
        rw [h5]; omega
      by_cases h0 : i + 1 ≤ s
      · left
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hdtH_le i (by omega), hdtH_le (i + 1) (by omega)]
        · rw [hdtH_le i (by omega), hdtH_le (i + 2) (by omega)]
        · rw [hdtH_le i (by omega), hdtH_le (i + 3) (by omega)]
        · rw [hdtH_le i (by omega), hdtH_le (i + 4) (by omega)]
        · rw [hdtH_le i (by omega), hdtV_le (i + 1) (by omega)]
      · by_cases h1 : i = s
        · subst h1; right; left
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [hdtH_le i (by omega), hdtH_le (i + 1) (by omega)]
          · rw [hdtH_le i (by omega), hdtH_le (i + 2) (by omega)]
          · rw [hdtH_le i (by omega), hdtH_le (i + 3) (by omega)]
          · rw [hdtH_le i (by omega), hdtH_s4]
          · rw [hdtH_le i (by omega), hdtV_s1]
        · by_cases h2 : i = s + 1
          · subst h2; right; right; left
            have ht0 : dateAt (t2Host (s :: rest)) (s + 5) = s + 12 := by
              have h5 := hdtH_tail 0; simpa [dateAt_zero] using h5
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · rw [hdtH_le (s + 1) (by omega), hdtH_le (s + 2) (by omega)]
            · rw [hdtH_le (s + 1) (by omega), hdtH_le (s + 3) (by omega)]
            · rw [hdtH_le (s + 1) (by omega), show s + 1 + 3 = s + 4 by omega, hdtH_s4]
            · rw [hdtH_le (s + 1) (by omega), show s + 1 + 4 = s + 5 by omega, ht0]
            · rw [hdtH_le (s + 1) (by omega), show s + 1 + 1 = s + 2 by omega, hdtV_s2]
          · by_cases h3 : i = s + 2
            · subst h3
              have hrt : 1 ≤ (t2Host rest).length := by omega
              rcases t2Host_startsWithOnes3 rest with hnil | ⟨r, hr⟩
              · rw [hnil] at hrt; simp at hrt
              have ht0 : dateAt (t2Host (s :: rest)) (s + 5) = s + 12 := by
                have h5 := hdtH_tail 0; simpa [dateAt_zero] using h5
              have ht1 : dateAt (t2Host (s :: rest)) (s + 6) = s + 13 := by
                have h5 := hdtH_tail 1; simp [hr, dateAt, betaW] at h5; exact h5
              right; right; right; left
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · rw [hdtH_le (s + 2) (by omega), hdtH_le (s + 3) (by omega)]
              · rw [hdtH_le (s + 2) (by omega), show s + 2 + 2 = s + 4 by omega, hdtH_s4]
              · rw [hdtH_le (s + 2) (by omega), show s + 2 + 3 = s + 5 by omega, ht0]
              · rw [hdtH_le (s + 2) (by omega), show s + 2 + 4 = s + 6 by omega, ht1]
              · rw [hdtH_le (s + 2) (by omega), show s + 2 + 1 = s + 3 by omega, hdtV_s3]
            · by_cases h4 : i = s + 3
              · subst h4
                have hrt : 2 ≤ (t2Host rest).length := by omega
                rcases t2Host_startsWithOnes3 rest with hnil | ⟨r, hr⟩
                · rw [hnil] at hrt; simp at hrt
                have ht0 : dateAt (t2Host (s :: rest)) (s + 5) = s + 12 := by
                  have h5 := hdtH_tail 0; simpa [dateAt_zero] using h5
                have ht1 : dateAt (t2Host (s :: rest)) (s + 6) = s + 13 := by
                  have h5 := hdtH_tail 1; simp [hr, dateAt, betaW] at h5; exact h5
                have ht2 : dateAt (t2Host (s :: rest)) (s + 7) = s + 14 := by
                  have h5 := hdtH_tail 2; simp [hr, dateAt, betaW] at h5; exact h5
                right; right; right; right
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · rw [hdtH_le (s + 3) (by omega), hdtH_s4]
                · rw [hdtH_le (s + 3) (by omega), show s + 3 + 2 = s + 5 by omega, ht0]
                · rw [hdtH_le (s + 3) (by omega), show s + 3 + 3 = s + 6 by omega, ht1]
                · rw [hdtH_le (s + 3) (by omega), show s + 3 + 4 = s + 7 by omega, ht2]
                · rw [hdtH_le (s + 3) (by omega), show s + 3 + 1 = s + 4 by omega, hdtV_s4]
              · by_cases h5 : i = s + 4
                · subst h5
                  have hrt : 3 ≤ (t2Host rest).length := by omega
                  rcases t2Host_startsWithOnes3 rest with hnil | ⟨r, hr⟩
                  · rw [hnil] at hrt; simp at hrt
                  have ht0 : dateAt (t2Host (s :: rest)) (s + 5) = s + 12 := by
                    have h5' := hdtH_tail 0; simpa [dateAt_zero] using h5'
                  have ht1 : dateAt (t2Host (s :: rest)) (s + 6) = s + 13 := by
                    have h5' := hdtH_tail 1; simp [hr, dateAt, betaW] at h5'; exact h5'
                  have ht2 : dateAt (t2Host (s :: rest)) (s + 7) = s + 14 := by
                    have h5' := hdtH_tail 2; simp [hr, dateAt, betaW] at h5'; exact h5'
                  have ht3 : dateAt (t2Host (s :: rest)) (s + 8) = s + 15 := by
                    have h5' := hdtH_tail 3; simp [hr, dateAt, betaW] at h5'; exact h5'
                  left
                  refine ⟨?_, ?_, ?_, ?_, ?_⟩
                  · rw [hdtH_s4, show s + 4 + 1 = s + 5 by omega, ht0]
                  · rw [hdtH_s4, show s + 4 + 2 = s + 6 by omega, ht1]
                  · rw [hdtH_s4, show s + 4 + 3 = s + 7 by omega, ht2]
                  · rw [hdtH_s4, show s + 4 + 4 = s + 8 by omega, ht3]
                  · rw [hdtH_s4, show s + 4 + 1 = s + 5 by omega, hdtV_s5]
                · have hk : i = s + 5 + (i - (s + 5)) := by omega
                  have hi' : (i - (s + 5)) + 4 ≤ (t2Host rest).length := by omega
                  have hsub := ih (i - (s + 5)) hi'
                  dsimp at hsub ⊢
                  rw [hk,
                    show s + 5 + (i - (s + 5)) + 1 = s + 5 + (i - (s + 5) + 1) by omega,
                    show s + 5 + (i - (s + 5)) + 2 = s + 5 + (i - (s + 5) + 2) by omega,
                    show s + 5 + (i - (s + 5)) + 3 = s + 5 + (i - (s + 5) + 3) by omega,
                    show s + 5 + (i - (s + 5)) + 4 = s + 5 + (i - (s + 5) + 4) by omega,
                    hdtH_tail, hdtH_tail, hdtH_tail, hdtH_tail, hdtH_tail, hdtV_tail]
                  rcases hsub with ⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩ |
                    ⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩
                  · left; omega
                  · right; left; omega
                  · right; right; left; omega
                  · right; right; right; left; omega
                  · right; right; right; right; omega

theorem t2_schedule_date_identity (slacks : List Nat) (i : Nat)
    (hi : i + 4 ≤ (t2Host slacks).length) :
    1536 * 2 ^ dateAt (t2Host slacks) i
      + 128 * 2 ^ dateAt (t2Host slacks) (i + 1)
      + 32 * 2 ^ dateAt (t2Host slacks) (i + 2)
      + 8 * 2 ^ dateAt (t2Host slacks) (i + 3)
      + 3 * 2 ^ dateAt (t2Host slacks) (i + 4)
      = 1016 * 2 ^ dateAt (t2Visitor slacks) (i + 1) :=
  t2_stencil_step_eq _ _ _ _ _ _ (t2_gap_pattern slacks i hi)

theorem t2_schedule_div_127 (slacks : List Nat) (i : Nat)
    (hi : i + 4 ≤ (t2Host slacks).length) :
    127 ∣ 1536 * 2 ^ dateAt (t2Host slacks) i
      + 128 * 2 ^ dateAt (t2Host slacks) (i + 1)
      + 32 * 2 ^ dateAt (t2Host slacks) (i + 2)
      + 8 * 2 ^ dateAt (t2Host slacks) (i + 3)
      + 3 * 2 ^ dateAt (t2Host slacks) (i + 4) := by
  rw [t2_schedule_date_identity slacks i hi]
  exact ⟨8 * 2 ^ dateAt (t2Visitor slacks) (i + 1), by rw [← Nat.mul_assoc]⟩

/-! ## General Syracuse run algebra -/

private theorem pow2_pos (e : Nat) : 0 < 2 ^ e :=
  Nat.pow_pos (by decide : 0 < 2)

private theorem pow3_odd (m : Nat) : (3 ^ m) % 2 = 1 := by
  induction m with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ]; omega

private theorem run_odd_start {x z : Nat} {w : List Nat} (h : Run x w z) : OddN x := by
  cases w with
  | nil => exact h.2
  | cons _ _ => rcases h with ⟨_, hs, _⟩; exact hs.1

private theorem run_odd_end {x z : Nat} {w : List Nat} (h : Run x w z) : OddN z := by
  induction w generalizing x with
  | nil => rw [← h.1]; exact h.2
  | cons _ _ ih => rcases h with ⟨_, _, hr⟩; exact ih hr

private theorem run_pos_start {x z : Nat} {w : List Nat} (h : Run x w z) : 0 < x := by
  have := run_odd_start h; simp [OddN] at this; omega

private theorem run_pos_end {x z : Nat} {w : List Nat} (h : Run x w z) : 0 < z := by
  have := run_odd_end h; simp [OddN] at this; omega

private theorem run_append {x y z : Nat} {a b : List Nat}
    (ha : Run x a y) (hb : Run y b z) : Run x (a ++ b) z := by
  induction a generalizing x with
  | nil => rcases ha with ⟨rfl, _⟩; exact hb
  | cons _ _ ih => rcases ha with ⟨u, hs, hr⟩; exact ⟨u, hs, ih hr⟩

private theorem run_append_split {x z : Nat} {a b : List Nat}
    (h : Run x (a ++ b) z) : ∃ y, Run x a y ∧ Run y b z := by
  induction a generalizing x with
  | nil => exact ⟨x, ⟨rfl, run_odd_start h⟩, h⟩
  | cons _ _ ih =>
      rcases h with ⟨u, hs, hr⟩
      rcases ih hr with ⟨y, ha, hb⟩
      exact ⟨y, ⟨u, hs, ha⟩, hb⟩

private theorem wordEq {x z : Nat} {w : List Nat} (h : Run x w z) :
    3 ^ w.length * x + rW w = 2 ^ betaW w * z := by
  induction w generalizing x with
  | nil => simp [rW, betaW, h.1]
  | cons e w ih =>
      rcases h with ⟨u, hs, hr⟩
      have hstep := hs.2.2.2
      have hih := ih hr
      simp only [List.length_cons, rW, betaW, Nat.pow_succ, Nat.pow_add]
      calc
        3 ^ w.length * 3 * x + (3 ^ w.length + 2 ^ e * rW w)
            = 3 ^ w.length * (3 * x + 1) + 2 ^ e * rW w := by
                rw [Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
                omega
        _ = 3 ^ w.length * (2 ^ e * u) + 2 ^ e * rW w := by rw [hstep]
        _ = 2 ^ e * (3 ^ w.length * u + rW w) := by
                rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (3 ^ w.length) (2 ^ e), Nat.mul_assoc]
        _ = 2 ^ e * (2 ^ betaW w * z) := by rw [hih]
        _ = 2 ^ e * 2 ^ betaW w * z := by rw [Nat.mul_assoc]

private theorem dvd_of_odd_mul_dvd {a b : Nat} (ha : a % 2 = 1) (k : Nat)
    (hd : 2 ^ k ∣ a * b) : 2 ^ k ∣ b := by
  have hc : Nat.Coprime 2 a := by
    rw [Nat.Coprime, Nat.gcd_rec, ha, Nat.gcd_one_left]
  exact (hc.pow_left k).dvd_of_dvd_mul_left hd

private theorem run_of_wordEq {x z : Nat} {w : List Nat}
    (hx : OddN x) (hz : OddN z) (hw : ∀ e ∈ w, 0 < e)
    (heq : 3 ^ w.length * x + rW w = 2 ^ betaW w * z) : Run x w z := by
  induction w generalizing x with
  | nil =>
      simp [rW, betaW] at heq
      exact ⟨heq, hx⟩
  | cons e w ih =>
      have he_pos : 0 < e := hw e (List.mem_cons_self ..)
      have hw' : ∀ e' ∈ w, 0 < e' := fun e' hm => hw e' (List.mem_cons_of_mem _ hm)
      have hre0 : 3 ^ w.length * (3 * x + 1) + 2 ^ e * rW w = 2 ^ e * (2 ^ betaW w * z) := by
        calc
          3 ^ w.length * (3 * x + 1) + 2 ^ e * rW w
              = 3 ^ w.length * 3 * x + (3 ^ w.length + 2 ^ e * rW w) := by
                  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.add_assoc]
          _ = 3 ^ (e :: w).length * x + rW (e :: w) := by
                  simp [rW, Nat.pow_succ]
          _ = 2 ^ betaW (e :: w) * z := heq
          _ = 2 ^ e * (2 ^ betaW w * z) := by
                  simp [betaW, Nat.pow_add, Nat.mul_assoc]
      have hdiv_lhs : 2 ^ e ∣ 3 ^ w.length * (3 * x + 1) :=
        (Nat.dvd_add_left ⟨rW w, rfl⟩).mp ⟨2 ^ betaW w * z, hre0⟩
      have hdiv : 2 ^ e ∣ 3 * x + 1 := dvd_of_odd_mul_dvd (pow3_odd w.length) e hdiv_lhs
      rcases hdiv with ⟨u, hu⟩
      have hrec : 3 ^ w.length * u + rW w = 2 ^ betaW w * z := by
        have hmul : 2 ^ e * (3 ^ w.length * u + rW w) = 2 ^ e * (2 ^ betaW w * z) := by
          calc
            2 ^ e * (3 ^ w.length * u + rW w)
                = 3 ^ w.length * (2 ^ e * u) + 2 ^ e * rW w := by
                    rw [Nat.mul_add, Nat.mul_left_comm]
            _ = 3 ^ w.length * (3 * x + 1) + 2 ^ e * rW w := by rw [← hu]
            _ = 2 ^ e * (2 ^ betaW w * z) := hre0
        exact Nat.eq_of_mul_eq_mul_left (pow2_pos e) hmul
      have hu_odd : OddN u := by
        cases w with
        | nil =>
            simp [rW, betaW] at hrec; rw [hrec]; exact hz
        | cons e' w' =>
            have he'_pos : 0 < e' := hw' e' (List.mem_cons_self ..)
            have h2e' : 2 ∣ 2 ^ e' := by
              cases e' with
              | zero => omega
              | succ k => exact ⟨2 ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩
            have hre1 :
                3 ^ w'.length * (3 * u + 1) + 2 ^ e' * rW w' = 2 ^ e' * (2 ^ betaW w' * z) := by
              calc
                3 ^ w'.length * (3 * u + 1) + 2 ^ e' * rW w'
                    = 3 ^ w'.length * 3 * u + (3 ^ w'.length + 2 ^ e' * rW w') := by
                        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.add_assoc]
                _ = 3 ^ (e' :: w').length * u + rW (e' :: w') := by simp [rW, Nat.pow_succ]
                _ = 2 ^ betaW (e' :: w') * z := hrec
                _ = 2 ^ e' * (2 ^ betaW w' * z) := by simp [betaW, Nat.pow_add, Nat.mul_assoc]
            have h2dvd_lhs : 2 ∣ 3 ^ w'.length * (3 * u + 1) :=
              (Nat.dvd_add_left (Nat.dvd_trans h2e' ⟨rW w', rfl⟩)).mp
                (by rw [hre1]; exact Nat.dvd_trans h2e' ⟨2 ^ betaW w' * z, rfl⟩)
            have h2u : 2 ∣ 3 * u + 1 :=
              dvd_of_odd_mul_dvd (pow3_odd w'.length) 1 (by simpa using h2dvd_lhs)
            simp [OddN]; have := Nat.mod_eq_zero_of_dvd h2u; omega
      exact ⟨u, ⟨hx, he_pos, hu_odd, hu⟩, ih hu_odd hw' hrec⟩

private theorem ones_eq {x z m : Nat} (h : Run x (List.replicate m 1) z) :
    2 ^ m * (z + 1) = 3 ^ m * (x + 1) := by
  induction m generalizing x with
  | zero => simp [h.1]
  | succ m ih =>
      rw [List.replicate_succ] at h
      rcases h with ⟨u, hs, hr⟩
      have hstep : 3 * x + 1 = 2 * u := by simpa using hs.2.2.2
      have hih := ih hr
      rw [Nat.pow_succ, Nat.pow_succ]
      calc
        2 ^ m * 2 * (z + 1) = 2 * (2 ^ m * (z + 1)) := by rw [Nat.mul_right_comm, Nat.mul_comm]
        _ = 2 * (3 ^ m * (u + 1)) := by rw [hih]
        _ = 3 ^ m * (2 * u + 2) := by rw [Nat.mul_left_comm, Nat.mul_add 2 u, Nat.mul_one]
        _ = 3 ^ m * (3 * (x + 1)) := by congr 1; omega
        _ = 3 ^ m * 3 * (x + 1) := by rw [Nat.mul_assoc]

private theorem ones_div {x z m : Nat} (h : Run x (List.replicate m 1) z) :
    2 ^ (m + 1) ∣ x + 1 := by
  have heq := ones_eq h
  have hz : OddN z := run_odd_end h
  have h2z : 2 ∣ z + 1 := by simp [OddN] at hz; exact Nat.dvd_of_mod_eq_zero (by omega)
  rcases h2z with ⟨q, hq⟩
  have hd : 2 ^ (m + 1) ∣ 3 ^ m * (x + 1) := by
    refine ⟨q, ?_⟩
    rw [← heq, hq, Nat.pow_succ, Nat.mul_assoc]
  exact dvd_of_odd_mul_dvd (pow3_odd m) (m + 1) hd

private theorem odd_dvd_after_ones {x z m d : Nat} (hd_odd : d % 2 = 1)
    (h : Run x (List.replicate m 1) z) (hd : d ∣ x + 1) : d ∣ z + 1 := by
  have heq := ones_eq h
  rcases hd with ⟨q, hq⟩
  have hd_mul : d ∣ 2 ^ m * (z + 1) :=
    ⟨3 ^ m * q, by rw [heq, hq, Nat.mul_left_comm]⟩
  have hc : Nat.Coprime 2 d := by
    rw [Nat.Coprime, Nat.gcd_rec, hd_odd, Nat.gcd_one_left]
  exact (hc.symm.pow_right m).dvd_of_dvd_mul_left hd_mul

private theorem lock_mk {p c x : Nat} (hd : 2 * c ∣ p * (x + 1))
    (_hc_pos : 0 < c) (hp_pos : 0 < p) (_hx : 0 < x) :
    ∃ y, OddN y ∧ 0 < y ∧ Lock p c x y := by
  rcases hd with ⟨q, hq⟩
  have hq_pos : 0 < q :=
    Nat.pos_of_mul_pos_left (show 0 < 2 * c * q from hq ▸ Nat.mul_pos hp_pos (Nat.succ_pos x))
  refine ⟨2 * q - 1, ?_, ?_, ?_⟩
  · simp [OddN]; omega
  · omega
  · rw [Lock, show 2 * q - 1 + 1 = 2 * q by omega]
    calc
      c * (2 * q) = 2 * c * q := by rw [Nat.mul_left_comm, Nat.mul_assoc]
      _ = p * (x + 1) := hq.symm

private theorem lock_eq_mul_of_dvd {p c x y z : Nat} (hL : Lock p c x y) (hL' : Lock p c x z)
    (hc_pos : 0 < c) : y = z := by
  have h : c * (y + 1) = c * (z + 1) := by rw [hL, hL']
  exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hc_pos h)

private theorem rW_replicate_one (k : Nat) : rW (List.replicate k 1) = 3 ^ k - 2 ^ k := by
  induction k with
  | zero => simp [rW]
  | succ k ih =>
      rw [List.replicate_succ, rW, List.length_replicate, ih, Nat.pow_succ 3 k, Nat.pow_succ 2 k]
      have hle : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide : 2 ≤ 3) k
      omega

private theorem lock_transport_ones {p c x t m : Nat}
    (hRun : Run x (List.replicate m 1) t)
    (y : Nat) (hy_odd : OddN y) (hL : Lock p c x y)
    (hDiv : 2 * c ∣ p * (t + 1)) (hc_pos : 0 < c) (hp_pos : 0 < p) :
    ∃ v, OddN v ∧ 0 < v ∧ Run y (List.replicate m 1) v ∧ Lock p c t v := by
  rcases lock_mk hDiv hc_pos hp_pos (run_pos_end hRun) with ⟨v, hv_odd, hv_pos, hvL⟩
  have hweq : 3 ^ m * (y + 1) = 2 ^ m * (v + 1) := by
    have hmul : c * (3 ^ m * (y + 1)) = c * (2 ^ m * (v + 1)) := by
      calc
        c * (3 ^ m * (y + 1)) = 3 ^ m * (c * (y + 1)) := by rw [Nat.mul_left_comm]
        _ = 3 ^ m * (p * (x + 1)) := by rw [hL]
        _ = p * (3 ^ m * (x + 1)) := by rw [Nat.mul_left_comm]
        _ = p * (2 ^ m * (t + 1)) := by rw [← ones_eq hRun]
        _ = 2 ^ m * (p * (t + 1)) := by rw [Nat.mul_left_comm]
        _ = 2 ^ m * (c * (v + 1)) := by rw [← hvL]
        _ = c * (2 ^ m * (v + 1)) := by rw [Nat.mul_left_comm]
    exact Nat.eq_of_mul_eq_mul_left hc_pos hmul
  have hword : 3 ^ (List.replicate m 1).length * y + rW (List.replicate m 1) =
      2 ^ betaW (List.replicate m 1) * v := by
    rw [List.length_replicate, betaW_replicate_one, rW_replicate_one]
    have hle : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by decide : 2 ≤ 3) m
    simp only [Nat.mul_add, Nat.mul_one] at hweq
    omega
  exact ⟨v, hv_odd, hv_pos,
    run_of_wordEq hy_odd hv_odd (fun e he => by
      have := List.eq_of_mem_replicate he; omega) hword, hvL⟩

/-! ## T2 run transport & raw-orbit identity -/

private theorem t2_div_ones3 {x z : Nat} (h : Run x [1, 1, 1] z) : 16 ∣ x + 1 := by
  exact ones_div (m := 3) h

private theorem t2_block_transport {x0 x1 R : Nat}
    (hRun : Run x0 [1, 1, 1, 8, 1] x1) (hTrail : Run x1 [1, 1, 1] R) :
    ∃ y0 y1, OddN y0 ∧ 0 < y0 ∧ Lock 7 8 x0 y0 ∧
      Run y0 [3, 2, 2, 2, 3] y1 ∧ OddN y1 ∧ 0 < y1 ∧ Lock 7 8 x1 y1 := by
  have hx0_16 : 16 ∣ x0 + 1 := by
    rcases run_append_split (a := [1, 1, 1]) (b := [8, 1]) hRun with ⟨_, hu, _⟩
    exact t2_div_ones3 hu
  have hx1_16 : 16 ∣ x1 + 1 := t2_div_ones3 hTrail
  rcases lock_mk (p := 7) (c := 8)
    (Nat.dvd_mul_left_of_dvd hx0_16 7)
    (by decide) (by decide) (run_pos_start hRun) with ⟨y0, hy0_o, hy0_p, hL0⟩
  rcases lock_mk (p := 7) (c := 8)
    (Nat.dvd_mul_left_of_dvd hx1_16 7)
    (by decide) (by decide) (run_pos_end hRun) with ⟨y1, hy1_o, hy1_p, hL1⟩
  have hwx := wordEq hRun
  have hwy : 3 ^ ([3, 2, 2, 2, 3] : List Nat).length * y0 + rW [3, 2, 2, 2, 3] =
      2 ^ betaW [3, 2, 2, 2, 3] * y1 := by
    simp only [List.length_cons, List.length_nil, rW, betaW] at hwx ⊢
    simp only [Lock] at hL0 hL1
    omega
  exact ⟨y0, y1, hy0_o, hy0_p, hL0,
    run_of_wordEq hy0_o hy1_o (by decide) hwy, hy1_o, hy1_p, hL1⟩

private theorem t2_run_transport (slacks : List Nat) (x0 xend R : Nat)
    (hRun : Run x0 (t2Host slacks) xend) (hTrail : Run xend [1, 1, 1] R) :
    ∃ y0 yend, OddN y0 ∧ 0 < y0 ∧ Lock 7 8 x0 y0 ∧
      Run y0 (t2Visitor slacks) yend ∧ OddN yend ∧ 0 < yend ∧ Lock 7 8 xend yend := by
  induction slacks generalizing x0 with
  | nil =>
      simp only [t2Host] at hRun
      rcases hRun with ⟨rfl, _⟩
      have h16 := t2_div_ones3 hTrail
      rcases lock_mk (p := 7) (c := 8)
        (Nat.dvd_mul_left_of_dvd h16 7)
        (by decide) (by decide) (run_pos_start hTrail) with ⟨y0, hy0_o, hy0_p, hL0⟩
      exact ⟨y0, y0, hy0_o, hy0_p, hL0, ⟨rfl, hy0_o⟩, hy0_o, hy0_p, hL0⟩
  | cons s rest ih =>
      have hH_eq : t2Host (s :: rest) = List.replicate s 1 ++ ([1, 1, 1, 8, 1] ++ t2Host rest) := by
        simp [t2Host, List.append_assoc]
      rw [hH_eq] at hRun
      rcases run_append_split hRun with ⟨t, ht, hmid⟩
      rcases run_append_split hmid with ⟨x1, hx1, hrest⟩
      have hrest_trail : ∃ R', Run x1 [1, 1, 1] R' := by
        cases rest with
        | nil =>
            simp only [t2Host] at hrest; rcases hrest with ⟨rfl, _⟩; exact ⟨R, hTrail⟩
        | cons s' rest' =>
            rcases t2Host_startsWithOnes3 (s' :: rest') with hnil | ⟨r, hr⟩
            · cases s' <;> simp [t2Host] at hnil
            · rw [hr] at hrest
              rcases run_append_split (a := [1, 1, 1]) (b := r) hrest with ⟨R', hR', _⟩
              exact ⟨R', hR'⟩
      rcases hrest_trail with ⟨R1, hR1⟩
      rcases t2_block_transport hx1 hR1 with
        ⟨vy0, vy1, _, _, hLv0, hvyRun, _, _, hLv1⟩
      have hx0_16 : 16 ∣ x0 + 1 := by
        rcases run_append_split (a := [1, 1, 1]) (b := [8, 1]) hx1 with ⟨u, hu, _⟩
        have hcat : Run x0 (List.replicate (s + 3) 1) u := by
          rw [← List.replicate_append_replicate]; exact run_append ht hu
        exact Nat.dvd_trans (Nat.pow_dvd_pow (m := 4) 2 (by omega)) (ones_div hcat)
      have ht_16 : 16 ∣ t + 1 := by
        rcases run_append_split (a := [1, 1, 1]) (b := [8, 1]) hx1 with ⟨_, hu, _⟩
        exact t2_div_ones3 hu
      rcases lock_mk (p := 7) (c := 8)
        (Nat.dvd_mul_left_of_dvd hx0_16 7)
        (by decide) (by decide) (run_pos_start ht) with ⟨y0, hy0_o, hy0_p, hLy0⟩
      rcases lock_transport_ones ht y0 hy0_o hLy0
        (Nat.dvd_mul_left_of_dvd ht_16 7)
        (by decide) (by decide) with ⟨v, _, _, hvRun, hLv⟩
      have hv_eq : v = vy0 := lock_eq_mul_of_dvd hLv hLv0 (by decide)
      subst hv_eq
      rcases ih x1 hrest with ⟨wy0, yend, _, _, hLw0, hwyRun, hyend_o, hyend_p, hLyend⟩
      have hwy_eq : wy0 = vy1 := lock_eq_mul_of_dvd hLw0 hLv1 (by decide)
      subst hwy_eq
      refine ⟨y0, yend, hy0_o, hy0_p, hLy0, ?_, hyend_o, hyend_p, hLyend⟩
      simp only [t2Visitor, List.append_assoc]
      exact run_append hvRun (run_append hvyRun hwyRun)

private theorem orbitAt_succ_step {x z : Nat} {w : List Nat} {i : Nat}
    (hRun : Run x w z) (hi : i < w.length) :
    3 * orbitAt x w i + 1 = 2 ^ w[i] * orbitAt x w (i + 1) := by
  induction w generalizing x i with
  | nil => simp at hi
  | cons e w ih =>
      rcases hRun with ⟨u, hs, hr⟩
      have hu : (3 * x + 1) / 2 ^ e = u := by
        rw [hs.2.2.2, Nat.mul_div_right _ (pow2_pos e)]
      cases i with
      | zero =>
          simp only [orbitAt, hu, List.getElem_cons_zero]
          have : orbitAt u w 0 = u := by cases w <;> rfl
          rw [this]; exact hs.2.2.2
      | succ i =>
          simp only [orbitAt, hu, List.getElem_cons_succ]
          exact ih hr (by simpa using hi)

private theorem rawAt_succ {x z : Nat} {w : List Nat} {i : Nat}
    (hRun : Run x w z) (hi : i < w.length) :
    rawAt x w (i + 1) = 3 * rawAt x w i + 2 ^ dateAt w i := by
  have hd := dateAt_succ hi
  have ho := orbitAt_succ_step hRun hi
  simp only [rawAt, hd, Nat.pow_add]
  calc
    2 ^ dateAt w i * 2 ^ w[i] * orbitAt x w (i + 1)
        = 2 ^ dateAt w i * (2 ^ w[i] * orbitAt x w (i + 1)) := by rw [Nat.mul_assoc]
    _ = 2 ^ dateAt w i * (3 * orbitAt x w i + 1) := by rw [← ho]
    _ = 3 * (2 ^ dateAt w i * orbitAt x w i) + 2 ^ dateAt w i := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]

private theorem rawAt_zero (x : Nat) (w : List Nat) : rawAt x w 0 = x := by
  cases w <;> simp [rawAt, dateAt_zero, orbitAt]

theorem t2_schedule_raw_orbit_identity (slacks : List Nat) (x0 xend R : Nat)
    (hRun : Run x0 (t2Host slacks) xend)
    (hTrail : Run xend [1, 1, 1] R) :
    ∃ y0 yend,
      OddN y0 ∧ 0 < y0 ∧ Lock 7 8 x0 y0 ∧
      Run y0 (t2Visitor slacks) yend ∧
      OddN yend ∧ 0 < yend ∧ Lock 7 8 xend yend ∧
      ∀ i, i + 4 ≤ (t2Host slacks).length →
        1536 * rawAt x0 (t2Host slacks) i
          + 128 * rawAt x0 (t2Host slacks) (i + 1)
          + 32 * rawAt x0 (t2Host slacks) (i + 2)
          + 8 * rawAt x0 (t2Host slacks) (i + 3)
          + 3 * rawAt x0 (t2Host slacks) (i + 4)
          = 1016 * rawAt y0 (t2Visitor slacks) (i + 1) := by
  rcases t2_run_transport slacks x0 xend R hRun hTrail with
    ⟨y0, yend, hy0_o, hy0_p, hL0, hyRun, hyend_o, hyend_p, hLend⟩
  refine ⟨y0, yend, hy0_o, hy0_p, hL0, hyRun, hyend_o, hyend_p, hLend, ?_⟩
  intro i hi
  have hlen := t2Host_length_eq slacks
  induction i with
  | zero =>
      -- Every nonempty host begins with three unit steps, even with padding.
      rcases t2Host_startsWithOnes3 slacks with he | ⟨w, hw⟩
      · simp [he] at hi
      have d1 : dateAt (t2Host slacks) 1 = 1 := by rw [hw]; rfl
      have d2 : dateAt (t2Host slacks) 2 = 2 := by rw [hw]; rfl
      have d3 : dateAt (t2Host slacks) 3 = 3 := by rw [hw]; rfl
      have u0 := rawAt_succ hRun (i := 0) (by omega)
      have u1 := rawAt_succ hRun (i := 1) (by omega)
      have u2 := rawAt_succ hRun (i := 2) (by omega)
      have u3 := rawAt_succ hRun (i := 3) (by omega)
      have v0 := rawAt_succ hyRun (i := 0) (by omega)
      rw [rawAt_zero, dateAt_zero] at u0 v0
      rw [d1] at u1
      rw [d2] at u2
      rw [d3] at u3
      rw [rawAt_zero]
      unfold Lock at hL0
      simp only [Nat.reduceAdd] at u0 u1 u2 u3 v0 ⊢
      omega
  | succ i ih =>
      -- Each raw value triples and gains the corresponding date power.
      have prev := ih (by omega)
      have dates := t2_schedule_date_identity slacks i (by omega)
      have u0 := rawAt_succ hRun (i := i) (by omega)
      have u1 := rawAt_succ hRun (i := i + 1) (by omega)
      have u2 := rawAt_succ hRun (i := i + 2) (by omega)
      have u3 := rawAt_succ hRun (i := i + 3) (by omega)
      have u4 := rawAt_succ hRun (i := i + 4) (by omega)
      have v1 := rawAt_succ hyRun (i := i + 1) (by omega)
      rw [u0, u1, u2, u3, u4, v1, Nat.mul_add 1016, Nat.mul_left_comm 1016 3,
        ← prev, ← dates]
      simp only [Nat.mul_add, ← Nat.mul_assoc, Nat.reduceMul]
      ac_rfl

/-! ## Unconditional degree ≤ 3 impossibility (pure-Int (Z - 2) proof) -/

private theorem t2Host_rep0_length (n : Nat) : (t2Host (List.replicate n 0)).length = 5 * n := by
  induction n with
  | zero => simp [t2Host]
  | succ n ih => simp [List.replicate_succ, t2Host, ih]; omega

private theorem t2Host_rep0_block (n k : Nat) (hk : k < n) (j : Nat) (hj : j < 5) :
    dateAt (t2Host (List.replicate n 0)) (5 * k + j + 1) =
      dateAt (t2Host (List.replicate n 0)) (5 * k + j) + ([1, 1, 1, 8, 1] : List Nat)[j] := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
      have hH : t2Host (List.replicate (n + 1) 0) = [1, 1, 1, 8, 1] ++ t2Host (List.replicate n 0) := by
        simp [List.replicate_succ, t2Host]
      cases k with
      | zero =>
          rw [hH]
          have h1 := dateAt_append_left [1, 1, 1, 8, 1] (t2Host (List.replicate n 0)) j (by simp; omega)
          have h2 := dateAt_append_left [1, 1, 1, 8, 1] (t2Host (List.replicate n 0)) (j + 1) (by simp; omega)
          simp only [Nat.mul_zero, Nat.zero_add, h1, h2]
          exact dateAt_succ (by simp; omega)
      | succ k =>
          rw [hH, show 5 * (k + 1) + j + 1 = 5 + (5 * k + j + 1) by omega,
            show 5 * (k + 1) + j = 5 + (5 * k + j) by omega]
          have h1 := dateAt_append_right [1, 1, 1, 8, 1] (t2Host (List.replicate n 0)) (5 * k + j)
          have h2 := dateAt_append_right [1, 1, 1, 8, 1] (t2Host (List.replicate n 0)) (5 * k + j + 1)
          change dateAt ([1, 1, 1, 8, 1] ++ t2Host (List.replicate n 0)) (5 + (5 * k + j)) =
            betaW [1, 1, 1, 8, 1] + dateAt (t2Host (List.replicate n 0)) (5 * k + j) at h1
          change dateAt ([1, 1, 1, 8, 1] ++ t2Host (List.replicate n 0)) (5 + (5 * k + j + 1)) =
            betaW [1, 1, 1, 8, 1] + dateAt (t2Host (List.replicate n 0)) (5 * k + j + 1) at h2
          rw [h1, h2, ih k (by omega)]
          omega

private theorem t2Visitor_rep0_ge2 (n p : Nat) (hp : p < (t2Visitor (List.replicate n 0)).length) :
    2 ≤ (t2Visitor (List.replicate n 0))[p] := by
  suffices ∀ e ∈ t2Visitor (List.replicate n 0), 2 ≤ e from
    this _ (List.getElem_mem hp)
  clear hp
  induction n with
  | zero => simp [t2Visitor]
  | succ n ih =>
      intro e he
      have hv : t2Visitor (List.replicate (n + 1) 0) =
          [3, 2, 2, 2, 3] ++ t2Visitor (List.replicate n 0) := by
        simp [List.replicate_succ, t2Visitor]
      rw [hv] at he
      rcases List.mem_append.mp he with h | h
      · simp at h
        omega
      · exact ih e h

theorem t2_schedule_degree_lt_4_impossible
    (c0 c1 c2 c3 D : Int) (shiftH shiftV : Nat) (hD : D ≠ 0) :
    ¬ (∀ (slacks : List Nat) (i : Nat),
      i + shiftH + 4 ≤ (t2Host slacks).length →
      i + shiftV + 1 ≤ (t2Visitor slacks).length →
      c0 * (2 ^ dateAt (t2Host slacks) (i + shiftH) : Int)
        + c1 * (2 ^ dateAt (t2Host slacks) (i + shiftH + 1) : Int)
        + c2 * (2 ^ dateAt (t2Host slacks) (i + shiftH + 2) : Int)
        + c3 * (2 ^ dateAt (t2Host slacks) (i + shiftH + 3) : Int)
        = D * (2 ^ dateAt (t2Visitor slacks) (i + shiftV) : Int)) := by
  intro hall
  let n := shiftH + shiftV + 3
  let slacks := List.replicate n 0
  let i := 4 + 4 * shiftH
  have hHlen : (t2Host slacks).length = 5 * n := t2Host_rep0_length n
  have hVlen : (t2Visitor slacks).length = 5 * n := by rw [t2Host_length_eq, hHlen]
  have heq0 := hall slacks i (by omega) (by omega)
  have heq1 := hall slacks (i + 1) (by omega) (by omega)
  have h0 : dateAt (t2Host slacks) (i + 1 + shiftH) = dateAt (t2Host slacks) (i + shiftH) + 1 := by
    have h := t2Host_rep0_block n shiftH (by omega) 4 (by decide)
    rw [show i + shiftH = 5 * shiftH + 4 by omega,
        show i + 1 + shiftH = 5 * shiftH + 4 + 1 by omega]
    exact h
  have h1 : dateAt (t2Host slacks) (i + 1 + shiftH + 1) = dateAt (t2Host slacks) (i + shiftH + 1) + 1 := by
    have h := t2Host_rep0_block n (shiftH + 1) (by omega) 0 (by decide)
    rw [show i + shiftH + 1 = 5 * (shiftH + 1) + 0 by omega,
        show i + 1 + shiftH + 1 = 5 * (shiftH + 1) + 0 + 1 by omega]
    exact h
  have h2 : dateAt (t2Host slacks) (i + 1 + shiftH + 2) = dateAt (t2Host slacks) (i + shiftH + 2) + 1 := by
    have h := t2Host_rep0_block n (shiftH + 1) (by omega) 1 (by decide)
    rw [show i + shiftH + 2 = 5 * (shiftH + 1) + 1 by omega,
        show i + 1 + shiftH + 2 = 5 * (shiftH + 1) + 1 + 1 by omega]
    exact h
  have h3 : dateAt (t2Host slacks) (i + 1 + shiftH + 3) = dateAt (t2Host slacks) (i + shiftH + 3) + 1 := by
    have h := t2Host_rep0_block n (shiftH + 1) (by omega) 2 (by decide)
    rw [show i + shiftH + 3 = 5 * (shiftH + 1) + 2 by omega,
        show i + 1 + shiftH + 3 = 5 * (shiftH + 1) + 2 + 1 by omega]
    exact h
  have hstep_pow : ∀ a b : Nat, b = a + 1 → (2 ^ b : Int) = 2 * (2 ^ a : Int) := by
    intro a b hb; rw [hb, Int.pow_succ']
  have hp0 := hstep_pow _ _ h0
  have hp1 := hstep_pow _ _ h1
  have hp2 := hstep_pow _ _ h2
  have hp3 := hstep_pow _ _ h3
  have hrhs_diff :
      (2 ^ dateAt (t2Visitor slacks) (i + 1 + shiftV) : Int)
        - 2 * (2 ^ dateAt (t2Visitor slacks) (i + shiftV) : Int) > 0 := by
    have hidx : i + shiftV < (t2Visitor slacks).length := by omega
    have hds := dateAt_succ hidx
    have hge2 := t2Visitor_rep0_ge2 n (i + shiftV) hidx
    apply Int.sub_pos_of_lt
    rw [show i + 1 + shiftV = i + shiftV + 1 by omega, hds, ← Int.pow_succ']
    apply Int.pow_lt_pow_of_lt (by decide)
    exact Nat.add_lt_add_left hge2 _
  have hlhs_dbl :
      c0 * (2 ^ dateAt (t2Host slacks) (i + 1 + shiftH) : Int)
        + c1 * (2 ^ dateAt (t2Host slacks) (i + 1 + shiftH + 1) : Int)
        + c2 * (2 ^ dateAt (t2Host slacks) (i + 1 + shiftH + 2) : Int)
        + c3 * (2 ^ dateAt (t2Host slacks) (i + 1 + shiftH + 3) : Int)
      = 2 * (c0 * (2 ^ dateAt (t2Host slacks) (i + shiftH) : Int)
        + c1 * (2 ^ dateAt (t2Host slacks) (i + shiftH + 1) : Int)
        + c2 * (2 ^ dateAt (t2Host slacks) (i + shiftH + 2) : Int)
        + c3 * (2 ^ dateAt (t2Host slacks) (i + shiftH + 3) : Int)) := by
    rw [hp0, hp1, hp2, hp3]
    simp only [Int.mul_add, Int.mul_left_comm]
  have heq1' : D * (2 ^ dateAt (t2Visitor slacks) (i + 1 + shiftV) : Int) =
      2 * (D * (2 ^ dateAt (t2Visitor slacks) (i + shiftV) : Int)) := by
    rw [← heq1, hlhs_dbl, heq0]
  have hzero : D * ((2 ^ dateAt (t2Visitor slacks) (i + 1 + shiftV) : Int)
      - 2 * (2 ^ dateAt (t2Visitor slacks) (i + shiftV) : Int)) = 0 := by
    rw [Int.mul_sub, heq1', Int.mul_left_comm D 2, Int.sub_self]
  rcases Int.mul_eq_zero.mp hzero with hDz | hposz
  · exact hD hDz
  · omega

/-! ## Host-level {8, 9} arbitrary-mix 19/24 cover -/

-- The two endpoint locks transfer the host equation once the scales and
-- constant terms match. This allows the denominator to change between phases.
private theorem locked_word_eq {a b h v d p c₀ c₁ x₀ x₁ y₀ y₁ : Nat}
    (host : a * x₀ + b = h * x₁)
    (start : Lock p c₀ x₀ y₀) (finish : Lock p c₁ x₁ y₁)
    (hc : 0 < c₀) (scale : c₀ * v = h * c₁)
    (offset : a * p + c₀ * d + h * c₁ = p * b + h * p + a * c₀) :
    a * y₀ + d = v * y₁ := by
  have hs := congrArg (fun t => a * t) start
  have hf := congrArg (fun t => h * t) finish
  have hx := congrArg (fun t => p * t) host
  simp only [Nat.mul_add, Nat.mul_one] at hs hf hx
  rw [Nat.mul_left_comm a c₀, Nat.mul_left_comm a p] at hs
  rw [Nat.mul_left_comm h p, ← Nat.mul_assoc h c₁, ← scale, Nat.mul_assoc c₀ v] at hf
  apply Nat.eq_of_mul_eq_mul_left hc
  rw [Nat.mul_add]
  omega

private theorem block_end_dvd {a b h x z d : Nat}
    (host : a * x + b = h * z) (hc : Nat.Coprime d h)
    (ha : d ∣ a) (hb : d ∣ b + h) : d ∣ z + 1 := by
  apply hc.dvd_of_dvd_mul_left
  rw [Nat.mul_add, Nat.mul_one, ← host, Nat.add_assoc]
  exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd ha x) hb

private theorem block19_transport (b : Bool) {x0 x1 R : Nat}
    (hRun : Run x0 [1, 1, 1, if b then 9 else 8, 1] x1)
    (hDiv3 : 3 ∣ x0 + 1)
    (hTrail : Run x1 [1, 1, 1] R) :
    ∃ y0 y1, OddN y0 ∧ 0 < y0 ∧ Lock 19 24 x0 y0 ∧
      Run y0 (if b then [2, 2, 3, 3, 3] else [2, 2, 3, 1, 4]) y1 ∧
      OddN y1 ∧ 0 < y1 ∧ Lock 19 24 x1 y1 ∧ 3 ∣ x1 + 1 := by
  have hx0_16 : 16 ∣ x0 + 1 := by
    rcases run_append_split (a := [1, 1, 1]) (b := [if b then 9 else 8, 1]) hRun with ⟨_, hu, _⟩
    exact t2_div_ones3 hu
  have hx1_16 : 16 ∣ x1 + 1 := t2_div_ones3 hTrail
  have hx0_48 : 48 ∣ x0 + 1 :=
    (show Nat.Coprime 16 3 by decide).mul_dvd_of_dvd_of_dvd hx0_16 hDiv3
  have hx1_3 : 3 ∣ x1 + 1 := by
    cases b <;> apply block_end_dvd (wordEq hRun) <;> decide
  have hx1_48 : 48 ∣ x1 + 1 :=
    (show Nat.Coprime 16 3 by decide).mul_dvd_of_dvd_of_dvd hx1_16 hx1_3
  rcases lock_mk (p := 19) (c := 24)
    (Nat.dvd_mul_left_of_dvd hx0_48 19)
    (by decide) (by decide) (run_pos_start hRun) with ⟨y0, hy0_o, hy0_p, hL0⟩
  rcases lock_mk (p := 19) (c := 24)
    (Nat.dvd_mul_left_of_dvd hx1_48 19)
    (by decide) (by decide) (run_pos_end hRun) with ⟨y1, hy1_o, hy1_p, hL1⟩
  have hwy :
      3 ^ (if b then [2, 2, 3, 3, 3] else [2, 2, 3, 1, 4]).length * y0
        + rW (if b then [2, 2, 3, 3, 3] else [2, 2, 3, 1, 4])
        = 2 ^ betaW (if b then [2, 2, 3, 3, 3] else [2, 2, 3, 1, 4]) * y1 := by
    cases b <;> apply locked_word_eq (wordEq hRun) hL0 hL1 <;> decide
  exact ⟨y0, y1, hy0_o, hy0_p, hL0,
    run_of_wordEq hy0_o hy1_o (by cases b <;> decide) hwy, hy1_o, hy1_p, hL1, hx1_3⟩

private theorem host89_startsWithOnes3 (steps : List (Bool × Nat)) :
    host89 steps = [] ∨ ∃ r, host89 steps = 1 :: 1 :: 1 :: r := by
  cases steps with
  | nil => left; rfl
  | cons p rest =>
      rcases p with ⟨b, s⟩
      right
      cases s with
      | zero => exact ⟨(if b then 9 else 8) :: 1 :: host89 rest, by simp [host89]⟩
      | succ s1 =>
          cases s1 with
          | zero => exact ⟨1 :: (if b then 9 else 8) :: 1 :: host89 rest, by simp [host89, List.replicate_succ]⟩
          | succ s2 =>
              cases s2 with
              | zero =>
                  exact ⟨1 :: 1 :: (if b then 9 else 8) :: 1 :: host89 rest,
                    by simp [host89, List.replicate_succ]⟩
              | succ s3 =>
                  exact ⟨List.replicate s3 1 ++ [1, 1, 1, if b then 9 else 8, 1] ++ host89 rest,
                    by simp [host89, List.replicate_succ]⟩

theorem cover_19_24_arbitrary_padded_89 (steps : List (Bool × Nat)) (x0 xend R : Nat)
    (hRun : Run x0 (host89 steps) xend)
    (hDiv3 : 3 ∣ x0 + 1)
    (hTrail : Run xend [1, 1, 1] R) :
    ∃ y0 yend,
      OddN y0 ∧ 0 < y0 ∧ Lock 19 24 x0 y0 ∧
      Run y0 (vis19 steps) yend ∧
      OddN yend ∧ 0 < yend ∧ Lock 19 24 xend yend ∧
      betaW (vis19 steps) = betaW (host89 steps) ∧
      (vis19 steps).length = (host89 steps).length := by
  induction steps generalizing x0 with
  | nil =>
      simp only [host89] at hRun
      rcases hRun with ⟨rfl, _⟩
      have h16 := t2_div_ones3 hTrail
      have h48 : 48 ∣ x0 + 1 :=
        (show Nat.Coprime 16 3 by decide).mul_dvd_of_dvd_of_dvd h16 hDiv3
      rcases lock_mk (p := 19) (c := 24)
        (Nat.dvd_mul_left_of_dvd h48 19)
        (by decide) (by decide) (run_pos_start hTrail) with ⟨y0, hy0_o, hy0_p, hL0⟩
      exact ⟨y0, y0, hy0_o, hy0_p, hL0, ⟨rfl, hy0_o⟩, hy0_o, hy0_p, hL0, rfl, rfl⟩
  | cons p rest ih =>
      rcases p with ⟨b, s⟩
      have hH_eq :
          host89 ((b, s) :: rest) =
            List.replicate s 1 ++ ([1, 1, 1, if b then 9 else 8, 1] ++ host89 rest) := by
        simp [host89, List.append_assoc]
      rw [hH_eq] at hRun
      rcases run_append_split hRun with ⟨t, ht, hmid⟩
      rcases run_append_split hmid with ⟨x1, hx1, hrest⟩
      have ht_div3 : 3 ∣ t + 1 := odd_dvd_after_ones (by decide) ht hDiv3
      have hrest_trail : ∃ R', Run x1 [1, 1, 1] R' := by
        cases rest with
        | nil =>
            simp only [host89] at hrest; rcases hrest with ⟨rfl, _⟩; exact ⟨R, hTrail⟩
        | cons p' rest' =>
            rcases host89_startsWithOnes3 (p' :: rest') with hnil | ⟨r, hr⟩
            · rcases p' with ⟨b', s'⟩; cases s' <;> simp [host89] at hnil
            · rw [hr] at hrest
              rcases run_append_split (a := [1, 1, 1]) (b := r) hrest with ⟨R', hR', _⟩
              exact ⟨R', hR'⟩
      rcases hrest_trail with ⟨R1, hR1⟩
      rcases block19_transport b hx1 ht_div3 hR1 with
        ⟨vy0, vy1, _, _, hLv0, hvyRun, _, _, hLv1, hx1_div3⟩
      have hx0_16 : 16 ∣ x0 + 1 := by
        rcases run_append_split (a := [1, 1, 1]) (b := [if b then 9 else 8, 1]) hx1 with ⟨u, hu, _⟩
        have hcat : Run x0 (List.replicate (s + 3) 1) u := by
          rw [← List.replicate_append_replicate]; exact run_append ht hu
        exact Nat.dvd_trans (Nat.pow_dvd_pow (m := 4) 2 (by omega)) (ones_div hcat)
      have hx0_48 : 48 ∣ x0 + 1 :=
        (show Nat.Coprime 16 3 by decide).mul_dvd_of_dvd_of_dvd hx0_16 hDiv3
      have ht_16 : 16 ∣ t + 1 := by
        rcases run_append_split (a := [1, 1, 1]) (b := [if b then 9 else 8, 1]) hx1 with ⟨_, hu, _⟩
        exact t2_div_ones3 hu
      have ht_48 : 48 ∣ t + 1 :=
        (show Nat.Coprime 16 3 by decide).mul_dvd_of_dvd_of_dvd ht_16 ht_div3
      rcases lock_mk (p := 19) (c := 24)
        (Nat.dvd_mul_left_of_dvd hx0_48 19)
        (by decide) (by decide) (run_pos_start ht) with ⟨y0, hy0_o, hy0_p, hLy0⟩
      rcases lock_transport_ones ht y0 hy0_o hLy0
        (Nat.dvd_mul_left_of_dvd ht_48 19)
        (by decide) (by decide) with ⟨v, _, _, hvRun, hLv⟩
      have hv_eq : v = vy0 := lock_eq_mul_of_dvd hLv hLv0 (by decide)
      subst hv_eq
      rcases ih x1 hrest hx1_div3 with
        ⟨wy0, yend, _, _, hLw0, hwyRun, hyend_o, hyend_p, hLyend, hwb, hwl⟩
      have hwy_eq : wy0 = vy1 := lock_eq_mul_of_dvd hLw0 hLv1 (by decide)
      subst hwy_eq
      refine ⟨y0, yend, hy0_o, hy0_p, hLy0, ?_, hyend_o, hyend_p, hLyend, ?_, ?_⟩
      · simp only [vis19, List.append_assoc]
        exact run_append hvRun (run_append hvyRun hwyRun)
      · cases b <;> simp [vis19, host89, betaW_append, betaW_replicate_one, betaW, hwb] <;> omega
      · cases b <;> simp [vis19, host89, hwl]

/-! ## Host-level alternating (8, 9, 8, ...) two-lag 25/72 cover -/

private def phaseLag : Bool → Nat
  | false => 3
  | true => 2

private def phaseDen : Bool → Nat
  | false => 72
  | true => 36

private theorem altHostAux_startsWithOnes (phase : Bool) (slacks : List Nat) (h : slacks ≠ []) :
    ∃ r, altHostAux phase slacks = List.replicate (phaseLag phase) 1 ++ r := by
  cases slacks with
  | nil => contradiction
  | cons s rest =>
      cases phase <;> simp only [phaseLag, altHostAux]
      · cases s with
        | zero => exact ⟨8 :: 1 :: 1 :: altHostAux true rest, by simp [List.replicate]⟩
        | succ s1 =>
            cases s1 with
            | zero => exact ⟨1 :: 8 :: 1 :: 1 :: altHostAux true rest, by simp [List.replicate]⟩
            | succ s2 =>
                cases s2 with
                | zero =>
                    exact ⟨1 :: 1 :: 8 :: 1 :: 1 :: altHostAux true rest, by simp [List.replicate]⟩
                | succ s3 =>
                    exact ⟨List.replicate s3 1 ++ [1, 1, 1, 8, 1, 1] ++ altHostAux true rest,
                      by simp [List.replicate_succ]⟩
      · cases s with
        | zero => exact ⟨9 :: 1 :: 1 :: 1 :: altHostAux false rest, by simp [List.replicate]⟩
        | succ s1 =>
            cases s1 with
            | zero =>
                exact ⟨1 :: 9 :: 1 :: 1 :: 1 :: altHostAux false rest, by simp [List.replicate]⟩
            | succ s2 =>
                exact ⟨List.replicate s2 1 ++ [1, 1, 9, 1, 1, 1] ++ altHostAux false rest,
                  by simp [List.replicate_succ]⟩

private theorem phase_mod (phase : Bool) {x : Nat}
    (hpow : 2 ^ (phaseLag phase + 1) ∣ x + 1) (h9 : 9 ∣ x + 1) :
    2 * phaseDen phase ∣ x + 1 := by
  cases phase with
  | false => exact (show Nat.Coprime 16 9 by decide).mul_dvd_of_dvd_of_dvd hpow h9
  | true => exact (show Nat.Coprime 8 9 by decide).mul_dvd_of_dvd_of_dvd hpow h9

private theorem alt_block_transport (phase : Bool) {x0 x1 R : Nat}
    (hRun : Run x0 (if phase then [1, 1, 9, 1, 1, 1] else [1, 1, 1, 8, 1, 1]) x1)
    (hDiv9 : 9 ∣ x0 + 1)
    (hTrail : Run x1 (List.replicate (phaseLag (!phase)) 1) R) :
    ∃ y0 y1, OddN y0 ∧ 0 < y0 ∧ Lock 25 (phaseDen phase) x0 y0 ∧
      Run y0 (if phase then [4, 2, 1, 1, 2, 5] else [2, 2, 2, 1, 3, 2]) y1 ∧
      OddN y1 ∧ 0 < y1 ∧ Lock 25 (phaseDen (!phase)) x1 y1 ∧ 9 ∣ x1 + 1 := by
  have hx0_pow : 2 ^ (phaseLag phase + 1) ∣ x0 + 1 := by
    cases phase <;> simp only [phaseLag, Bool.false_eq_true, ↓reduceIte] at hRun ⊢
    · rcases run_append_split (a := [1, 1, 1]) (b := [8, 1, 1]) hRun with ⟨_, hu, _⟩
      exact ones_div (m := 3) hu
    · rcases run_append_split (a := [1, 1]) (b := [9, 1, 1, 1]) hRun with ⟨_, hu, _⟩
      exact ones_div (m := 2) hu
  have hx1_pow : 2 ^ (phaseLag (!phase) + 1) ∣ x1 + 1 := ones_div hTrail
  have hx1_9 : 9 ∣ x1 + 1 := by
    cases phase <;> apply block_end_dvd (wordEq hRun) <;> decide
  have hx0_mod := phase_mod phase hx0_pow hDiv9
  have hx1_mod := phase_mod (!phase) hx1_pow hx1_9
  have hden_pos : 0 < phaseDen phase := by cases phase <;> decide
  have hden_pos' : 0 < phaseDen (!phase) := by cases phase <;> decide
  rcases lock_mk (p := 25) (c := phaseDen phase)
    (Nat.dvd_mul_left_of_dvd hx0_mod 25)
    hden_pos (by decide) (run_pos_start hRun) with ⟨y0, hy0_o, hy0_p, hL0⟩
  rcases lock_mk (p := 25) (c := phaseDen (!phase))
    (Nat.dvd_mul_left_of_dvd hx1_mod 25)
    hden_pos' (by decide) (run_pos_end hRun) with ⟨y1, hy1_o, hy1_p, hL1⟩
  have hwy :
      3 ^ (if phase then [4, 2, 1, 1, 2, 5] else [2, 2, 2, 1, 3, 2]).length * y0
        + rW (if phase then [4, 2, 1, 1, 2, 5] else [2, 2, 2, 1, 3, 2])
        = 2 ^ betaW (if phase then [4, 2, 1, 1, 2, 5] else [2, 2, 2, 1, 3, 2]) * y1 := by
    cases phase <;> apply locked_word_eq (wordEq hRun) hL0 hL1 <;> decide
  exact ⟨y0, y1, hy0_o, hy0_p, hL0,
    run_of_wordEq hy0_o hy1_o (by cases phase <;> decide) hwy, hy1_o, hy1_p, hL1, hx1_9⟩

private theorem alt_aux_cover (phase : Bool) (slacks : List Nat) (x0 xend R : Nat)
    (hRun : Run x0 (altHostAux phase slacks) xend)
    (hDiv9 : 9 ∣ x0 + 1)
    (hTrail : Run xend (List.replicate (phaseLag (if slacks.length % 2 = 0 then phase else !phase)) 1) R) :
    let endPhase := if slacks.length % 2 = 0 then phase else !phase
    ∃ y0 yend,
      OddN y0 ∧ 0 < y0 ∧ Lock 25 (phaseDen phase) x0 y0 ∧
      Run y0 (altVisAux phase slacks) yend ∧
      OddN yend ∧ 0 < yend ∧ Lock 25 (phaseDen endPhase) xend yend ∧
      (altVisAux phase slacks).length = (altHostAux phase slacks).length ∧
      betaW (altVisAux phase slacks) + phaseLag phase
        = betaW (altHostAux phase slacks) + phaseLag endPhase := by
  induction slacks generalizing phase x0 with
  | nil =>
      simp only [altHostAux] at hRun
      rcases hRun with ⟨rfl, _⟩
      have hpow : 2 ^ (phaseLag phase + 1) ∣ x0 + 1 := ones_div hTrail
      have hmod := phase_mod phase hpow hDiv9
      rcases lock_mk (p := 25) (c := phaseDen phase)
        (Nat.dvd_mul_left_of_dvd hmod 25)
        (by cases phase <;> decide) (by decide) (run_pos_start hTrail) with ⟨y0, hy0_o, hy0_p, hL0⟩
      exact ⟨y0, y0, hy0_o, hy0_p, hL0, ⟨rfl, hy0_o⟩, hy0_o, hy0_p, hL0, rfl, rfl⟩
  | cons s rest ih =>
      have hendEq : (if (s :: rest).length % 2 = 0 then phase else !phase) =
          (if rest.length % 2 = 0 then !phase else !(!phase)) := by
        rw [List.length_cons]
        by_cases hp : rest.length % 2 = 0
        · rw [ite_eq_right (show (rest.length + 1) % 2 ≠ 0 by omega), ite_eq_left hp]
        · rw [ite_eq_left (show (rest.length + 1) % 2 = 0 by omega), ite_eq_right hp, Bool.not_not]
      rw [hendEq] at hTrail
      have hH_eq : altHostAux phase (s :: rest) =
          List.replicate s 1 ++
            ((if phase then [1, 1, 9, 1, 1, 1] else [1, 1, 1, 8, 1, 1]) ++
              altHostAux (!phase) rest) := by
        cases phase <;> simp [altHostAux, List.append_assoc]
      rw [hH_eq] at hRun
      rcases run_append_split hRun with ⟨t, ht, hmid⟩
      rcases run_append_split hmid with ⟨x1, hx1, hrest⟩
      have ht_div9 : 9 ∣ t + 1 := odd_dvd_after_ones (by decide) ht hDiv9
      have hrest_trail : ∃ R', Run x1 (List.replicate (phaseLag (!phase)) 1) R' := by
        cases rest with
        | nil =>
            simp only [altHostAux] at hrest; rcases hrest with ⟨rfl, _⟩
            exact ⟨R, by simpa using hTrail⟩
        | cons s' rest' =>
            rcases altHostAux_startsWithOnes (!phase) (s' :: rest') (by simp) with ⟨r, hr⟩
            rw [hr] at hrest
            rcases run_append_split (a := List.replicate (phaseLag (!phase)) 1) (b := r) hrest
              with ⟨R', hR', _⟩
            exact ⟨R', hR'⟩
      rcases hrest_trail with ⟨R1, hR1⟩
      rcases alt_block_transport phase hx1 ht_div9 hR1 with
        ⟨vy0, vy1, _, _, hLv0, hvyRun, _, _, hLv1, hx1_div9⟩
      have hden_pos : 0 < phaseDen phase := by cases phase <;> decide
      have hx0_pow : 2 ^ (phaseLag phase + 1) ∣ x0 + 1 := by
        cases phase <;> simp only [phaseLag, Bool.false_eq_true, ↓reduceIte] at hx1 ⊢
        · rcases run_append_split (a := [1, 1, 1]) (b := [8, 1, 1]) hx1 with ⟨u, hu, _⟩
          have hcat : Run x0 (List.replicate (s + 3) 1) u := by
            rw [← List.replicate_append_replicate]; exact run_append ht hu
          exact Nat.dvd_trans (Nat.pow_dvd_pow (m := 4) 2 (by omega)) (ones_div hcat)
        · rcases run_append_split (a := [1, 1]) (b := [9, 1, 1, 1]) hx1 with ⟨u, hu, _⟩
          have hcat : Run x0 (List.replicate (s + 2) 1) u := by
            rw [← List.replicate_append_replicate]; exact run_append ht hu
          exact Nat.dvd_trans (Nat.pow_dvd_pow (m := 3) 2 (by omega)) (ones_div hcat)
      have ht_pow : 2 ^ (phaseLag phase + 1) ∣ t + 1 := by
        cases phase <;> simp only [phaseLag, Bool.false_eq_true, ↓reduceIte] at hx1 ⊢
        · rcases run_append_split (a := [1, 1, 1]) (b := [8, 1, 1]) hx1 with ⟨_, hu, _⟩
          exact ones_div (m := 3) hu
        · rcases run_append_split (a := [1, 1]) (b := [9, 1, 1, 1]) hx1 with ⟨_, hu, _⟩
          exact ones_div (m := 2) hu
      have hx0_mod := phase_mod phase hx0_pow hDiv9
      have ht_mod := phase_mod phase ht_pow ht_div9
      rcases lock_mk (p := 25) (c := phaseDen phase)
        (Nat.dvd_mul_left_of_dvd hx0_mod 25)
        hden_pos (by decide) (run_pos_start ht) with ⟨y0, hy0_o, hy0_p, hLy0⟩
      rcases lock_transport_ones ht y0 hy0_o hLy0
        (Nat.dvd_mul_left_of_dvd ht_mod 25)
        hden_pos (by decide) with ⟨v, _, _, hvRun, hLv⟩
      have hv_eq : v = vy0 := lock_eq_mul_of_dvd hLv hLv0 hden_pos
      subst hv_eq
      rcases ih (!phase) x1 hrest hx1_div9 hTrail with
        ⟨wy0, yend, _, _, hLw0, hwyRun, hyend_o, hyend_p, hLyend, hwl, hwb⟩
      have hden_pos' : 0 < phaseDen (!phase) := by cases phase <;> decide
      have hwy_eq : wy0 = vy1 := lock_eq_mul_of_dvd hLw0 hLv1 hden_pos'
      subst hwy_eq
      dsimp only
      rw [hendEq]
      refine ⟨y0, yend, hy0_o, hy0_p, hLy0, ?_, hyend_o, hyend_p, hLyend, ?_, ?_⟩
      · cases phase <;> simp only [altVisAux, List.append_assoc]
        · exact run_append hvRun (run_append hvyRun hwyRun)
        · exact run_append hvRun (run_append hvyRun hwyRun)
      · cases phase <;> simp only [Bool.not_false, Bool.not_true] at hwl <;>
          simp [altVisAux, altHostAux, hwl]
      · cases phase <;>
          simp only [altVisAux, altHostAux, betaW_append, betaW_replicate_one, betaW,
            phaseLag, Bool.not_false, Bool.not_true] at hwb ⊢ <;>
          omega

theorem cover_25_72_alternating_89 (slacks : List Nat) (x0 xend R : Nat)
    (hRun : Run x0 (altHost slacks) xend)
    (hDiv9 : 9 ∣ x0 + 1)
    (hTrail : Run xend (List.replicate (finalLag slacks.length) 1) R) :
    ∃ y0 yend,
      OddN y0 ∧ 0 < y0 ∧ Lock 25 72 x0 y0 ∧
      Run y0 (altVis slacks) yend ∧
      OddN yend ∧ 0 < yend ∧ Lock 25 (finalDen slacks.length) xend yend ∧
      (altVis slacks).length = (altHost slacks).length ∧
      betaW (altVis slacks) + 3 = betaW (altHost slacks) + finalLag slacks.length ∧
      72 * 2 ^ betaW (altVis slacks) * (yend + 1)
        = 25 * 2 ^ betaW (altHost slacks) * (xend + 1) := by
  have hlag_eq : phaseLag (if slacks.length % 2 = 0 then false else true) = finalLag slacks.length := by
    by_cases hp : slacks.length % 2 = 0 <;> simp [hp, phaseLag, finalLag]
  have hden_eq : phaseDen (if slacks.length % 2 = 0 then false else true) = finalDen slacks.length := by
    by_cases hp : slacks.length % 2 = 0 <;> simp [hp, phaseDen, finalDen]
  have htr : Run xend (List.replicate (phaseLag (if slacks.length % 2 = 0 then false else true)) 1) R := by
    rwa [hlag_eq]
  rcases alt_aux_cover false slacks x0 xend R hRun hDiv9 htr with
    ⟨y0, yend, hy0_o, hy0_p, hL0, hyRun, hyend_o, hyend_p, hLend, hwl, hwb⟩
  have hLend' : Lock 25 (finalDen slacks.length) xend yend := by
    rw [← hden_eq]
    exact hLend
  have hwb' : betaW (altVis slacks) + 3 = betaW (altHost slacks) + finalLag slacks.length := by
    have : phaseLag false = 3 := rfl
    change betaW (altVis slacks) + phaseLag false =
      betaW (altHost slacks) + phaseLag (if slacks.length % 2 = 0 then false else true) at hwb
    rw [this, hlag_eq] at hwb
    exact hwb
  have hnorm : 72 * 2 ^ betaW (altVis slacks) * (yend + 1) =
      25 * 2 ^ betaW (altHost slacks) * (xend + 1) := by
    simp only [Lock, finalDen] at hLend'
    simp only [finalLag] at hwb'
    by_cases hpar : slacks.length % 2 = 0
    · simp only [hpar, ↓reduceIte] at hLend' hwb'
      have hbw : betaW (altVis slacks) = betaW (altHost slacks) := by omega
      rw [hbw]
      calc
        72 * 2 ^ betaW (altHost slacks) * (yend + 1)
            = 2 ^ betaW (altHost slacks) * (72 * (yend + 1)) := by rw [Nat.mul_right_comm, Nat.mul_comm]
        _ = 2 ^ betaW (altHost slacks) * (25 * (xend + 1)) := by rw [hLend']
        _ = 25 * 2 ^ betaW (altHost slacks) * (xend + 1) := by ac_rfl
    · simp only [hpar, ↓reduceIte] at hLend' hwb'
      have hbw : betaW (altHost slacks) = betaW (altVis slacks) + 1 := by omega
      rw [hbw, Nat.pow_succ]
      calc
        72 * 2 ^ betaW (altVis slacks) * (yend + 1)
            = 2 ^ betaW (altVis slacks) * 2 * (36 * (yend + 1)) := by
                rw [show 72 = 2 * 36 by rfl]
                ac_rfl
        _ = 2 ^ betaW (altVis slacks) * 2 * (25 * (xend + 1)) := by rw [hLend']
        _ = 25 * (2 ^ betaW (altVis slacks) * 2) * (xend + 1) := by ac_rfl
  exact ⟨y0, yend, hy0_o, hy0_p, hL0, hyRun, hyend_o, hyend_p, hLend', hwl, hwb', hnorm⟩

#print axioms GtN40643.t2_schedule_date_identity
#print axioms GtN40643.t2_schedule_div_127
#print axioms GtN40643.t2_schedule_raw_orbit_identity
#print axioms GtN40643.t2_schedule_degree_lt_4_impossible
#print axioms GtN40643.cover_19_24_arbitrary_padded_89
#print axioms GtN40643.cover_25_72_alternating_89

end GtN40643
