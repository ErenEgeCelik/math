/-!
# Tilted Perron–Frobenius Exponential-Drop Theorem & Kernel Bit-Density Certificate (Tracks 5 & 40)

Self-contained, zero-Mathlib core Lean 4.37.1 formalization:
1. `tilted_iter_bound`: General `L`-step sub-multiplicativity for any monotone,
   positively-homogeneous transition operator `T` over `N` states.
2. `stepSum_tilted_iter_bound`: Direct specialization to any weighted binary lift `stepSum`.
3. `strict_contraction_of_lt`: Strict exponential decay `R_num ^ L < R_den ^ L` for `R_num < R_den`, `L ≥ 1`.
4. `interval_convex_bound`: Convexity in `p = u / D` certifying an entire interval `[u_a, u_b]` from its endpoints.
5. `cert_all_pos`, `cert_ratio_lt`, `cert_contraction`: Pure kernel `by decide` (zero `native_decide`)
   certification of the exact `S_3 = (Z/8Z) × {1, 3}` Collatz 2-adic lift automaton (16 states, 64 lifts)
   on the bit-density band `[0.35, 0.45]` with non-constant positive potential `certV` and `R = 99790 / 100000 < 1`.
6. `collatz_bitdensity_exp_decay`: Master exponential-decay theorem for all horizons `L : Nat`,
   all bit-densities `p = u / 100 ∈ [0.35, 0.45]`, and all starting states `s < 16`.
-/

namespace CollatzBitDensity

/-- Elementary `Nat` maximum (avoids external `Max` instance dependencies). -/
def natMax (a b : Nat) : Nat :=
  if a ≤ b then b else a

/-- Single-step weighted binary lift operator at state `s`:
    `w0 s * v (next0 s) + w1 s * v (next1 s)`. -/
def stepSum (w0 w1 next0 next1 : Nat → Nat) (v : Nat → Nat) (s : Nat) : Nat :=
  w0 s * v (next0 s) + w1 s * v (next1 s)

/-- `L`-step iterated weighted sum of an operator `T`. -/
def iterSum (T : (Nat → Nat) → Nat → Nat) : Nat → (Nat → Nat) → Nat → Nat
  | 0, v, s => v s
  | L + 1, v, s => T (iterSum T L v) s

/-! ### Exact `S_3 = (Z/8Z) × {1, 3}` Collatz 2-Adic Lift Automaton (Track 5 / Track 40) -/

def certN : Nat := 16
def certD : Nat := 100
def certUa : Nat := 35
def certUb : Nat := 45
def certW0 : Nat := 855
def certW1 : Nat := 1097
def certWD : Nat := 1000
def certRnum : Nat := 99790
def certRden : Nat := 100000

/-- Positive integer Perron–Frobenius potential vector `v` on `S_3` (16 states). -/
def certV : Nat → Nat
  | 0  => 1000
  | 1  => 1074
  | 2  => 1040
  | 3  => 1091
  | 4  => 1017
  | 5  => 1073
  | 6  => 1067
  | 7  => 1098
  | 8  => 1021
  | 9  => 1078
  | 10 => 1012
  | 11 => 1100
  | 12 => 1039
  | 13 => 1039
  | 14 => 1051
  | 15 => 1109
  | _  => 1000

/-- Single compressed Collatz transition on `S_3 = (Z/8Z) × {1, 3}` from `(gi, y)`. -/
def stepState (gi y : Nat) : Nat :=
  let cp := (if y % 2 = 0 then y / 2 else (3 * y + 1) / 2) % 8
  let gp := if y % 2 = 0 then gi else 1 - gi
  gp * 8 + cp

/-- Odd-step parity bit `e_0(s, a) ∈ {0, 1}` for bit `b = 0` at state `s < 16` and lift `a < 4`. -/
def collatzE0 (s a : Nat) : Nat :=
  (s % 8 + 8 * (a % 2)) % 2

/-- Next state `ns_0(s, a) < 16` for bit `b = 0` at state `s < 16` and lift `a < 4`. -/
def collatzNext0 (s a : Nat) : Nat :=
  stepState (s / 8) (s % 8 + 8 * (a % 2))

/-- Odd-step parity bit `e_1(s, a) ∈ {0, 1}` for bit `b = 1` at state `s < 16` and lift `a < 4`. -/
def collatzE1 (s a : Nat) : Nat :=
  let g1 := (if s / 8 = 0 then 1 else 3) + 8 * (a / 2)
  (s % 8 + 8 * (a % 2) + g1) % 2

/-- Next state `ns_1(s, a) < 16` for bit `b = 1` at state `s < 16` and lift `a < 4`. -/
def collatzNext1 (s a : Nat) : Nat :=
  let g1 := (if s / 8 = 0 then 1 else 3) + 8 * (a / 2)
  stepState (s / 8) (s % 8 + 8 * (a % 2) + g1)

def weightOfBit (e : Nat) : Nat :=
  if e = 1 then certW1 else certW0

def collatzW0 (u a s : Nat) : Nat :=
  (certD - u) * weightOfBit (collatzE0 s a)

def collatzW1 (u a s : Nat) : Nat :=
  u * weightOfBit (collatzE1 s a)

def collatzActionStep (u a : Nat) (v : Nat → Nat) (s : Nat) : Nat :=
  stepSum (collatzW0 u a) (collatzW1 u a) (fun x => collatzNext0 x a) (fun x => collatzNext1 x a) v s

/-- Adversarial 1-step tilted Perron–Frobenius operator on `S_3` at bit-density `p = u / 100`:
    maximizes over all 4 2-adic lifts `a ∈ {0, 1, 2, 3}`. -/
def collatzMaxStep (u : Nat) (v : Nat → Nat) (s : Nat) : Nat :=
  natMax
    (natMax (collatzActionStep u 0 v s) (collatzActionStep u 1 v s))
    (natMax (collatzActionStep u 2 v s) (collatzActionStep u 3 v s))

/-! ### Private Helpers -/

private def checkAll : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && checkAll n p

private theorem checkAll_sound (n : Nat) (p : Nat → Bool) (h : checkAll n p = true) :
    ∀ s, s < n → p s = true := by
  induction n with
  | zero => intro s hs; omega
  | succ k ih =>
    intro s hs
    simp only [checkAll, Bool.and_eq_true] at h
    by_cases hsk : s = k
    · rw [hsk]; exact h.1
    · exact ih h.2 s (by omega)

private theorem one_pow_eq (L : Nat) : 1 ^ L = 1 := by
  induction L with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, ih]

private theorem natMax_mono {a1 a2 b1 b2 : Nat} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    natMax a1 b1 ≤ natMax a2 b2 := by
  unfold natMax
  split <;> split <;> omega

private theorem natMax_mul (c a b : Nat) :
    natMax (c * a) (c * b) = c * natMax a b := by
  unfold natMax
  by_cases h : a ≤ b
  · have hc : c * a ≤ c * b := Nat.mul_le_mul_left c h
    rw [if_pos h, if_pos hc]
  · have h' : b ≤ a := by omega
    have hc : c * b ≤ c * a := Nat.mul_le_mul_left c h'
    by_cases hca : c * a ≤ c * b
    · rw [if_neg h, if_pos hca]
      exact (Nat.le_antisymm hca hc).symm
    · rw [if_neg h, if_neg hca]

private theorem natMax_le {a b M : Nat} (ha : a ≤ M) (hb : b ≤ M) :
    natMax a b ≤ M := by
  unfold natMax
  split <;> omega

private theorem le_natMax_left (a b : Nat) : a ≤ natMax a b := by
  unfold natMax
  split <;> omega

private theorem le_natMax_right (a b : Nat) : b ≤ natMax a b := by
  unfold natMax
  split <;> omega

private theorem stepSum_mono (N : Nat) (w0 w1 next0 next1 : Nat → Nat)
    (h_closed : ∀ s, s < N → next0 s < N ∧ next1 s < N) :
    ∀ f g : Nat → Nat, (∀ x, x < N → f x ≤ g x) →
    ∀ s, s < N → stepSum w0 w1 next0 next1 f s ≤ stepSum w0 w1 next0 next1 g s := by
  intro f g hfg s hs
  unfold stepSum
  have hc := h_closed s hs
  have h0 : w0 s * f (next0 s) ≤ w0 s * g (next0 s) :=
    Nat.mul_le_mul_left (w0 s) (hfg (next0 s) hc.1)
  have h1 : w1 s * f (next1 s) ≤ w1 s * g (next1 s) :=
    Nat.mul_le_mul_left (w1 s) (hfg (next1 s) hc.2)
  exact Nat.add_le_add h0 h1

private theorem stepSum_scale (w0 w1 next0 next1 : Nat → Nat)
    (c : Nat) (f : Nat → Nat) (s : Nat) :
    stepSum w0 w1 next0 next1 (fun x => c * f x) s = c * stepSum w0 w1 next0 next1 f s := by
  unfold stepSum
  rw [Nat.mul_add]
  rw [Nat.mul_left_comm (w0 s) c (f (next0 s))]
  rw [Nat.mul_left_comm (w1 s) c (f (next1 s))]

private theorem stepState_lt (gi y : Nat) (hgi : gi ≤ 1) : stepState gi y < 16 := by
  unfold stepState
  dsimp only
  have hmod : (if y % 2 = 0 then y / 2 else (3 * y + 1) / 2) % 8 < 8 := Nat.mod_lt _ (by omega)
  have hgp : (if y % 2 = 0 then gi else 1 - gi) ≤ 1 := by
    by_cases h : y % 2 = 0
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega
  omega

private theorem collatzNext_lt (a : Nat) :
    ∀ s, s < certN → collatzNext0 s a < certN ∧ collatzNext1 s a < certN := by
  intro s hs
  unfold certN at hs ⊢
  have hgi : s / 8 ≤ 1 := by omega
  constructor
  · exact stepState_lt (s / 8) (s % 8 + 8 * (a % 2)) hgi
  · exact stepState_lt (s / 8) (s % 8 + 8 * (a % 2) + ((if s / 8 = 0 then 1 else 3) + 8 * (a / 2))) hgi

private theorem collatzMaxStep_mono (u : Nat) :
    ∀ f g : Nat → Nat, (∀ x, x < certN → f x ≤ g x) →
    ∀ s, s < certN → collatzMaxStep u f s ≤ collatzMaxStep u g s := by
  intro f g hfg s hs
  unfold collatzMaxStep collatzActionStep
  have h0 := stepSum_mono certN (collatzW0 u 0) (collatzW1 u 0)
    (fun x => collatzNext0 x 0) (fun x => collatzNext1 x 0) (collatzNext_lt 0) f g hfg s hs
  have h1 := stepSum_mono certN (collatzW0 u 1) (collatzW1 u 1)
    (fun x => collatzNext0 x 1) (fun x => collatzNext1 x 1) (collatzNext_lt 1) f g hfg s hs
  have h2 := stepSum_mono certN (collatzW0 u 2) (collatzW1 u 2)
    (fun x => collatzNext0 x 2) (fun x => collatzNext1 x 2) (collatzNext_lt 2) f g hfg s hs
  have h3 := stepSum_mono certN (collatzW0 u 3) (collatzW1 u 3)
    (fun x => collatzNext0 x 3) (fun x => collatzNext1 x 3) (collatzNext_lt 3) f g hfg s hs
  exact natMax_mono (natMax_mono h0 h1) (natMax_mono h2 h3)

private theorem collatzMaxStep_scale (u : Nat) :
    ∀ (c : Nat) (f : Nat → Nat) (s : Nat), s < certN →
    collatzMaxStep u (fun x => c * f x) s = c * collatzMaxStep u f s := by
  intro c f s _
  unfold collatzMaxStep collatzActionStep
  rw [stepSum_scale, stepSum_scale, stepSum_scale, stepSum_scale]
  rw [natMax_mul, natMax_mul, natMax_mul]

/-! ### Main Theorems -/

theorem tilted_iter_bound (N R_num R_den : Nat) (T : (Nat → Nat) → Nat → Nat) (v : Nat → Nat) (h_mono : ∀ f g : Nat → Nat, (∀ x, x < N → f x ≤ g x) → (∀ s, s < N → T f s ≤ T g s)) (h_scale : ∀ (c : Nat) (f : Nat → Nat) (s : Nat), s < N → T (fun x => c * f x) s = c * T f s) (h_step : ∀ s, s < N → T v s * R_den ≤ R_num * v s) : ∀ (L s : Nat), s < N → iterSum T L v s * (R_den ^ L) ≤ (R_num ^ L) * v s := by
  intro L
  induction L with
  | zero =>
    intro s _
    dsimp only [iterSum]
    rw [Nat.pow_zero, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
    exact Nat.le_refl (v s)
  | succ k ih =>
    intro s hs
    dsimp only [iterSum]
    rw [Nat.pow_succ, Nat.pow_succ]
    have h1 : T (iterSum T k v) s * (R_den ^ k * R_den) =
        T (fun x => R_den ^ k * iterSum T k v x) s * R_den := by
      rw [← Nat.mul_assoc, Nat.mul_comm (T (iterSum T k v) s) (R_den ^ k),
        ← h_scale (R_den ^ k) (iterSum T k v) s hs]
    have h2 : T (fun x => R_den ^ k * iterSum T k v x) s ≤ T (fun x => R_num ^ k * v x) s :=
      h_mono _ _ (fun x hx => by rw [Nat.mul_comm (R_den ^ k)]; exact ih x hx) s hs
    have h3 : T (fun x => R_den ^ k * iterSum T k v x) s * R_den ≤
        T (fun x => R_num ^ k * v x) s * R_den :=
      Nat.mul_le_mul_right R_den h2
    have h4 : T (fun x => R_num ^ k * v x) s * R_den = (R_num ^ k) * (T v s * R_den) := by
      rw [h_scale (R_num ^ k) v s hs, Nat.mul_assoc]
    have h5 : (R_num ^ k) * (T v s * R_den) ≤ (R_num ^ k) * (R_num * v s) :=
      Nat.mul_le_mul_left (R_num ^ k) (h_step s hs)
    have h6 : (R_num ^ k) * (R_num * v s) = (R_num ^ k * R_num) * v s :=
      (Nat.mul_assoc (R_num ^ k) R_num (v s)).symm
    rw [h1]
    exact Nat.le_trans h3 (by rw [h4, ← h6]; exact h5)

theorem stepSum_tilted_iter_bound (N R_num R_den : Nat) (w0 w1 next0 next1 v : Nat → Nat) (h_closed : ∀ s, s < N → next0 s < N ∧ next1 s < N) (h_step : ∀ s, s < N → stepSum w0 w1 next0 next1 v s * R_den ≤ R_num * v s) : ∀ (L s : Nat), s < N → iterSum (stepSum w0 w1 next0 next1) L v s * (R_den ^ L) ≤ (R_num ^ L) * v s := by
  exact tilted_iter_bound N R_num R_den (stepSum w0 w1 next0 next1) v
    (stepSum_mono N w0 w1 next0 next1 h_closed)
    (fun c f s _ => stepSum_scale w0 w1 next0 next1 c f s)
    h_step

theorem strict_contraction_of_lt (R_num R_den L : Nat) (h_lt : R_num < R_den) (hL : 1 ≤ L) : R_num ^ L < R_den ^ L := by
  induction L with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [Nat.pow_one, Nat.pow_one]
      exact h_lt
    | succ m =>
      have hprev : R_num ^ (m + 1) < R_den ^ (m + 1) := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      by_cases h0 : R_num = 0
      · rw [h0, Nat.mul_zero]
        have hpos : 0 < R_den := by omega
        exact Nat.mul_pos (Nat.pow_pos hpos) hpos
      · have hpos : 0 < R_num := by omega
        have h1 : R_num ^ (m + 1) * R_num < R_den ^ (m + 1) * R_num :=
          Nat.mul_lt_mul_of_pos_right hprev hpos
        have h2 : R_den ^ (m + 1) * R_num ≤ R_den ^ (m + 1) * R_den :=
          Nat.mul_le_mul_left (R_den ^ (m + 1)) (Nat.le_of_lt h_lt)
        exact Nat.lt_of_lt_of_le h1 h2

theorem interval_convex_bound (D u_a u_b u A B M : Nat) (hu_a : u_a ≤ u) (hu_b : u ≤ u_b) (hD : u_b ≤ D) (ha : (D - u_a) * A + u_a * B ≤ M) (hb : (D - u_b) * A + u_b * B ≤ M) : (D - u) * A + u * B ≤ M := by
  by_cases hAB : A ≤ B
  · have h1 : D - u = (D - u_b) + (u_b - u) := by omega
    have h2 : u_b = u + (u_b - u) := by omega
    have h3 : (u_b - u) * A ≤ (u_b - u) * B := Nat.mul_le_mul_left (u_b - u) hAB
    have h5 : u * B + (u_b - u) * B = u_b * B := by rw [← Nat.add_mul, ← h2]
    have h4 : (D - u) * A + u * B ≤ (D - u_b) * A + u_b * B := by
      rw [h1, Nat.add_mul, ← h5]
      omega
    exact Nat.le_trans h4 hb
  · have hBA : B ≤ A := by omega
    have h1 : D - u_a = (D - u) + (u - u_a) := by omega
    have h2 : u = u_a + (u - u_a) := by omega
    have h3 : (u - u_a) * B ≤ (u - u_a) * A := Nat.mul_le_mul_left (u - u_a) hBA
    have h5 : (D - u) * A + (u - u_a) * A = (D - u_a) * A := by rw [← Nat.add_mul, ← h1]
    have h2' : u * B = u_a * B + (u - u_a) * B := by rw [← Nat.add_mul, ← h2]
    have h4 : (D - u) * A + u * B ≤ (D - u_a) * A + u_a * B := by
      rw [← h5, h2']
      omega
    exact Nat.le_trans h4 ha

theorem cert_all_pos : ∀ s, s < certN → 0 < certV s := by
  have h : checkAll certN (fun s => decide (0 < certV s)) = true := by decide
  intro s hs
  have hps := checkAll_sound certN (fun s => decide (0 < certV s)) h s hs
  simp only [decide_eq_true_eq] at hps
  exact hps

theorem cert_ratio_lt : certRnum < certRden := by
  decide

private theorem cert_contraction_ua :
    ∀ s, s < certN → collatzMaxStep certUa certV s ≤ certRnum * certV s := by
  have h : checkAll certN (fun s => decide (collatzMaxStep certUa certV s ≤ certRnum * certV s)) = true := by
    decide
  intro s hs
  have hps := checkAll_sound certN _ h s hs
  simp only [decide_eq_true_eq] at hps
  exact hps

private theorem cert_contraction_ub :
    ∀ s, s < certN → collatzMaxStep certUb certV s ≤ certRnum * certV s := by
  have h : checkAll certN (fun s => decide (collatzMaxStep certUb certV s ≤ certRnum * certV s)) = true := by
    decide
  intro s hs
  have hps := checkAll_sound certN _ h s hs
  simp only [decide_eq_true_eq] at hps
  exact hps

private theorem cert_action_bound (u a s : Nat) (hua : certUa ≤ u) (hub : u ≤ certUb)
    (ha : collatzActionStep certUa a certV s ≤ certRnum * certV s)
    (hb : collatzActionStep certUb a certV s ≤ certRnum * certV s) :
    collatzActionStep u a certV s ≤ certRnum * certV s := by
  unfold collatzActionStep stepSum collatzW0 collatzW1 at ha hb ⊢
  rw [Nat.mul_assoc, Nat.mul_assoc] at ha hb ⊢
  exact interval_convex_bound certD certUa certUb u
    (weightOfBit (collatzE0 s a) * certV (collatzNext0 s a))
    (weightOfBit (collatzE1 s a) * certV (collatzNext1 s a))
    (certRnum * certV s)
    hua hub (by decide) ha hb

theorem cert_contraction : ∀ u s, certUa ≤ u → u ≤ certUb → s < certN → collatzMaxStep u certV s ≤ certRnum * certV s := by
  intro u s hua hub hs
  have hmax_a := cert_contraction_ua s hs
  have hmax_b := cert_contraction_ub s hs
  unfold collatzMaxStep at hmax_a hmax_b ⊢
  have h0 : collatzActionStep u 0 certV s ≤ certRnum * certV s :=
    cert_action_bound u 0 s hua hub
      (Nat.le_trans (Nat.le_trans (le_natMax_left _ _) (le_natMax_left _ _)) hmax_a)
      (Nat.le_trans (Nat.le_trans (le_natMax_left _ _) (le_natMax_left _ _)) hmax_b)
  have h1 : collatzActionStep u 1 certV s ≤ certRnum * certV s :=
    cert_action_bound u 1 s hua hub
      (Nat.le_trans (Nat.le_trans (le_natMax_right _ _) (le_natMax_left _ _)) hmax_a)
      (Nat.le_trans (Nat.le_trans (le_natMax_right _ _) (le_natMax_left _ _)) hmax_b)
  have h2 : collatzActionStep u 2 certV s ≤ certRnum * certV s :=
    cert_action_bound u 2 s hua hub
      (Nat.le_trans (Nat.le_trans (le_natMax_left _ _) (le_natMax_right _ _)) hmax_a)
      (Nat.le_trans (Nat.le_trans (le_natMax_left _ _) (le_natMax_right _ _)) hmax_b)
  have h3 : collatzActionStep u 3 certV s ≤ certRnum * certV s :=
    cert_action_bound u 3 s hua hub
      (Nat.le_trans (Nat.le_trans (le_natMax_right _ _) (le_natMax_right _ _)) hmax_a)
      (Nat.le_trans (Nat.le_trans (le_natMax_right _ _) (le_natMax_right _ _)) hmax_b)
  exact natMax_le (natMax_le h0 h1) (natMax_le h2 h3)

theorem collatz_bitdensity_exp_decay (u L s : Nat) (hua : certUa ≤ u) (hub : u ≤ certUb) (hs : s < certN) : iterSum (collatzMaxStep u) L certV s ≤ (certRnum ^ L) * certV s ∧ (1 ≤ L → iterSum (collatzMaxStep u) L certV s < (certRden ^ L) * certV s) := by
  have hstep1 : ∀ x, x < certN → collatzMaxStep u certV x * 1 ≤ certRnum * certV x := by
    intro x hx
    rw [Nat.mul_one]
    exact cert_contraction u x hua hub hx
  have hiter : iterSum (collatzMaxStep u) L certV s * (1 ^ L) ≤ (certRnum ^ L) * certV s :=
    tilted_iter_bound certN certRnum 1 (collatzMaxStep u) certV
      (collatzMaxStep_mono u) (collatzMaxStep_scale u) hstep1 L s hs
  rw [one_pow_eq L, Nat.mul_one] at hiter
  refine ⟨hiter, ?_⟩
  intro hL
  have hpow : certRnum ^ L < certRden ^ L :=
    strict_contraction_of_lt certRnum certRden L cert_ratio_lt hL
  have hvpos : 0 < certV s := cert_all_pos s hs
  have hmul : (certRnum ^ L) * certV s < (certRden ^ L) * certV s :=
    Nat.mul_lt_mul_of_pos_right hpow hvpos
  exact Nat.lt_of_le_of_lt hiter hmul

end CollatzBitDensity
