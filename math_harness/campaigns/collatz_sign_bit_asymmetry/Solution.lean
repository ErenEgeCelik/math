/-!
# Exact `+1` vs `-1` Single-Bit Carry Asymmetry (`CollatzSignBit`)

Self-contained, zero-`sorry`, zero-Mathlib Lean 4.37.1 formalization of Track 38's
exact single-bit carry identity between the `r`-round carry-save Collatz deformations
`T_r^+` (`3n + 1`) and `T_r^-` (`3n - 1`).

## Main Results Formalized
1. `initS_plus_eq_minus`: For every odd `n`, `initS_plus n = initS_minus n`.
2. `initC_plus_eq_minus_or_two`: For every odd `n`, `initC_plus n = initC_minus n ||| 2`.
3. `Tr_zero_plus_eq_minus`: For every `n : Nat`, `Tr_plus 0 n = Tr_minus 0 n`.
4. `three_mul_sub_one_conservation`: For all `r` and odd `n`,
   `3 * n - 1 = 2 * Tr_minus r n + cr_minus r n`.
5. `two_pow_succ_dvd_cr_minus`: For all `r, n : Nat`, `2 ^ (r + 1) ∣ cr_minus r n`.
6. `cycle_5_7_10_born_at_r2`: `Tr_minus 2 5 = 7 ∧ Tr_minus 2 7 = 10 ∧ Tr_minus 2 10 = 5`.
-/

namespace CollatzSignBit

/-! ## 1. Core Definitions -/

/-- One ripple-carry half-adder round `(s, c) ↦ (s ⊕ c, (s & c) << 1)`. -/
def carrySaveStep (s c : Nat) : Nat × Nat :=
  (s ^^^ c, (s &&& c) <<< 1)

/-- Iterate `carrySaveStep` for `r` rounds. -/
def carrySaveIter : Nat → Nat → Nat → Nat × Nat
  | 0, s, c => (s, c)
  | r + 1, s, c =>
    let (s', c') := carrySaveStep s c
    carrySaveIter r s' c'

/-- Initial 3-way carry-save sum for `3n + 1`: `s_0^+(n) = (2n) ⊕ n ⊕ 1`. -/
def initS_plus (n : Nat) : Nat :=
  (2 * n) ^^^ n ^^^ 1

/-- Initial 3-way carry-save carry for `3n + 1`:
`c_0^+(n) = (((2n) & n) | ((2n) & 1) | (n & 1)) << 1`. -/
def initC_plus (n : Nat) : Nat :=
  (((2 * n) &&& n) ||| ((2 * n) &&& 1) ||| (n &&& 1)) <<< 1

/-- The `r`-round carry-deformed `3n + 1` Collatz map `T_r^+`. -/
def Tr_plus (r n : Nat) : Nat :=
  if n % 2 = 1 then (carrySaveIter r (initS_plus n) (initC_plus n)).1 / 2 else n / 2

/-- Initial 2-way carry-save sum for `3n - 1 = 2n + (n - 1)`: `s_0^-(n) = (2n) ⊕ (n - 1)`. -/
def initS_minus (n : Nat) : Nat :=
  (2 * n) ^^^ (n - 1)

/-- Initial 2-way carry-save carry for `3n - 1`: `c_0^-(n) = ((2n) & (n - 1)) << 1`. -/
def initC_minus (n : Nat) : Nat :=
  ((2 * n) &&& (n - 1)) <<< 1

/-- The `r`-round carry-deformed `3n - 1` map `T_r^-`. -/
def Tr_minus (r n : Nat) : Nat :=
  if n % 2 = 1 then (carrySaveIter r (initS_minus n) (initC_minus n)).1 / 2 else n / 2

/-- Dropped carry register `c_r^-(n)` after `r` ripple-carry rounds on `(2n, n - 1)`. -/
def cr_minus (r n : Nat) : Nat :=
  (carrySaveIter r (initS_minus n) (initC_minus n)).2

/-! ## 2. Basic Bitwise Helpers (Core Lean 4.37.1) -/

private theorem nat_strong_ind {motive : Nat → Prop} (n : Nat)
    (h : ∀ n, (∀ m, m < n → motive m) → motive n) : motive n :=
  Nat.strongRecOn n h

private theorem testBit_div_two (a i : Nat) :
    (a / 2).testBit i = a.testBit (i + 1) := by
  rw [← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm]

private theorem testBit_two_mul_zero (a : Nat) :
    (2 * a).testBit 0 = false := by
  rw [Nat.testBit_zero]
  simp

private theorem mod_two_eq_one_iff_testBit_zero (a : Nat) :
    a % 2 = 1 ↔ a.testBit 0 = true := by
  rw [Nat.testBit_zero]
  simp

private theorem mod_two_eq_zero_iff_testBit_zero (a : Nat) :
    a % 2 = 0 ↔ a.testBit 0 = false := by
  rw [Nat.testBit_zero]
  simp

private theorem testBit_one_zero : (1 : Nat).testBit 0 = true := by
  decide

private theorem testBit_one_succ (j : Nat) : (1 : Nat).testBit (j + 1) = false := by
  rw [← testBit_div_two]
  have h : (1 : Nat) / 2 = 0 := rfl
  rw [h, Nat.zero_testBit]

private theorem testBit_two_zero : (2 : Nat).testBit 0 = false := by
  decide

private theorem testBit_two_one : (2 : Nat).testBit 1 = true := by
  decide

private theorem testBit_two_ge_two (k : Nat) : (2 : Nat).testBit (k + 2) = false := by
  rw [← testBit_div_two, ← testBit_div_two]
  have h : (2 : Nat) / 2 / 2 = 0 := rfl
  rw [h, Nat.zero_testBit]

private theorem testBit_sub_one_zero_of_odd (n : Nat) (hodd : n % 2 = 1) :
    (n - 1).testBit 0 = false := by
  rw [Nat.testBit_zero]
  have h0 : (n - 1) % 2 = 0 := by omega
  simp [h0]

private theorem testBit_sub_one_succ_of_odd (n j : Nat) (hodd : n % 2 = 1) :
    (n - 1).testBit (j + 1) = n.testBit (j + 1) := by
  rw [← testBit_div_two, ← testBit_div_two]
  have hdiv : (n - 1) / 2 = n / 2 := by omega
  rw [hdiv]

private theorem xor_div_two (a b : Nat) :
    (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_div_two, Nat.testBit_xor, Nat.testBit_xor, testBit_div_two, testBit_div_two]

private theorem land_div_two (a b : Nat) :
    (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_div_two, Nat.testBit_and, Nat.testBit_and, testBit_div_two, testBit_div_two]

private theorem xor_mod_two (a b : Nat) :
    (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
  have h1 : (a ^^^ b).testBit 0 = (a.testBit 0 ^^ b.testBit 0) := by
    rw [Nat.testBit_xor]
  rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at h1
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hm : (a ^^^ b) % 2 = 0 ∨ (a ^^^ b) % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hm with hm | hm <;>
    simp [ha, hb, hm] at h1 ⊢

private theorem land_mod_two (a b : Nat) :
    (a &&& b) % 2 = (a % 2) &&& (b % 2) := by
  have h1 : (a &&& b).testBit 0 = (a.testBit 0 && b.testBit 0) := by
    rw [Nat.testBit_and]
  rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at h1
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hm : (a &&& b) % 2 = 0 ∨ (a &&& b) % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hm with hm | hm <;>
    simp [ha, hb, hm] at h1 ⊢

private theorem two_pow_dvd_iff_testBit (a k : Nat) :
    2 ^ k ∣ a ↔ ∀ i, i < k → a.testBit i = false := by
  induction k generalizing a with
  | zero =>
    simp
  | succ k ih =>
    constructor
    · intro ⟨q, hq⟩ i hi
      cases i with
      | zero =>
        rw [Nat.testBit_zero, hq, Nat.pow_succ]
        have : (2 ^ k * 2 * q) % 2 = 0 := by
          rw [Nat.mul_right_comm, Nat.mul_comm (2 ^ k * q) 2]
          exact Nat.mul_mod_right 2 (2 ^ k * q)
        simp [this]
      | succ j =>
        rw [← testBit_div_two]
        apply (ih (a / 2)).mp
        · refine ⟨q, ?_⟩
          rw [hq, Nat.pow_succ]
          have : 2 ^ k * 2 * q = 2 * (2 ^ k * q) := by
            rw [Nat.mul_right_comm, Nat.mul_comm (2 ^ k * q) 2]
          omega
        · omega
    · intro h
      have h0 : a % 2 = 0 := by
        have := h 0 (Nat.zero_lt_succ k)
        exact (mod_two_eq_zero_iff_testBit_zero a).mpr this
      have hd : 2 ^ k ∣ a / 2 := by
        apply (ih (a / 2)).mpr
        intro j hj
        rw [testBit_div_two]
        exact h (j + 1) (by omega)
      rcases hd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [Nat.pow_succ]
      have : 2 ^ k * 2 * q = 2 * (2 ^ k * q) := by
        rw [Nat.mul_right_comm, Nat.mul_comm (2 ^ k * q) 2]
      omega

private theorem add_eq_xor_add_two_land (a b : Nat) :
    a + b = (a ^^^ b) + 2 * (a &&& b) := by
  induction n_sum : a + b using nat_strong_ind generalizing a b with
  | h s ih =>
    subst n_sum
    by_cases h0 : a = 0 ∧ b = 0
    · rcases h0 with ⟨rfl, rfl⟩
      simp
    · have hlt : a / 2 + b / 2 < a + b := by omega
      have hrec := ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl
      have hxdiv := xor_div_two a b
      have hadiv := land_div_two a b
      have hxmod := xor_mod_two a b
      have hamod := land_mod_two a b
      have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        (rw [ha, hb] at hxmod hamod;
         simp only [Nat.zero_xor, Nat.xor_zero, Nat.xor_self,
           Nat.zero_and, Nat.and_zero, Nat.and_self] at hxmod hamod;
         omega)

private theorem carrySaveStep_sum (s c : Nat) :
    (carrySaveStep s c).1 + (carrySaveStep s c).2 = s + c := by
  unfold carrySaveStep
  rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm (s &&& c) 2]
  exact (add_eq_xor_add_two_land s c).symm

private theorem carrySaveIter_sum (r s c : Nat) :
    (carrySaveIter r s c).1 + (carrySaveIter r s c).2 = s + c := by
  induction r generalizing s c with
  | zero => rfl
  | succ r ih =>
    simp only [carrySaveIter]
    rw [ih, carrySaveStep_sum]

private theorem two_pow_dvd_carrySaveStep (k s c : Nat) (hc : 2 ^ k ∣ c) :
    2 ^ (k + 1) ∣ (carrySaveStep s c).2 := by
  unfold carrySaveStep
  rw [two_pow_dvd_iff_testBit] at hc ⊢
  intro i hi
  rw [Nat.testBit_shiftLeft]
  cases i with
  | zero => simp
  | succ j =>
    simp only [Nat.succ_le_succ_iff, Nat.zero_le, decide_true, Nat.add_sub_cancel,
      Nat.testBit_and, Bool.true_and]
    rw [hc j (by omega), Bool.and_false]

private theorem two_pow_dvd_carrySaveIter (r k s c : Nat) (hc : 2 ^ k ∣ c) :
    2 ^ (k + r) ∣ (carrySaveIter r s c).2 := by
  induction r generalizing k s c with
  | zero => simpa [carrySaveIter] using hc
  | succ r ih =>
    simp only [carrySaveIter]
    have h1 := two_pow_dvd_carrySaveStep k s c hc
    have h2 := ih (k + 1) (carrySaveStep s c).1 (carrySaveStep s c).2 h1
    simpa [Nat.add_assoc, Nat.add_comm 1 r] using h2

private theorem three_mul_sub_one_init (n : Nat) (hodd : n % 2 = 1) :
    3 * n - 1 = initS_minus n + initC_minus n := by
  unfold initS_minus initC_minus
  rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm _ 2]
  have h := add_eq_xor_add_two_land (2 * n) (n - 1)
  omega

/-! ## 3. Main Theorems (Track 38 Exact `+1` vs `-1` Single-Bit Carry Asymmetry) -/

/-- **Theorem 1:** For every odd `n`, `3n + 1` and `3n - 1` share the exact same
initial carry-save sum register: `initS_plus n = initS_minus n`. -/
theorem initS_plus_eq_minus (n : Nat) (hodd : n % 2 = 1) : initS_plus n = initS_minus n := by
  unfold initS_plus initS_minus
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor]
  cases i with
  | zero =>
    rw [testBit_two_mul_zero, (mod_two_eq_one_iff_testBit_zero n).mp hodd,
      testBit_one_zero, testBit_sub_one_zero_of_odd n hodd]
    rfl
  | succ j =>
    rw [testBit_one_succ, Bool.xor_false, testBit_sub_one_succ_of_odd n j hodd]

/-- **Theorem 2:** For every odd `n`, the initial carry registers of `3n + 1` and
`3n - 1` differ by a single bit at position 1: `initC_plus n = initC_minus n ||| 2`. -/
theorem initC_plus_eq_minus_or_two (n : Nat) (hodd : n % 2 = 1) : initC_plus n = initC_minus n ||| 2 := by
  unfold initC_plus initC_minus
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  cases i with
  | zero =>
    simp
  | succ j =>
    cases j with
    | zero =>
      have h21 : Nat.testBit 2 (0 + 1) = true := by decide
      simp only [Nat.succ_le_succ_iff, Nat.zero_le, decide_true, Nat.add_sub_cancel,
        Bool.true_and, h21, Bool.or_true, Nat.testBit_or, Nat.testBit_and,
        (mod_two_eq_one_iff_testBit_zero n).mp hodd, testBit_one_zero, Bool.and_true]
    | succ k =>
      simp only [Nat.succ_le_succ_iff, Nat.zero_le, decide_true, Nat.add_sub_cancel,
        Bool.true_and, testBit_two_ge_two, Bool.or_false]
      simp only [Nat.testBit_or, Nat.testBit_and, testBit_one_succ,
        Bool.and_false, Bool.or_false, testBit_sub_one_succ_of_odd n k hodd]

/-- **Theorem 3:** At `r = 0` (zero carries / `F_2[t]`), `3n + 1` and `3n - 1` are
identical functions on all `n : Nat`. -/
theorem Tr_zero_plus_eq_minus (n : Nat) : Tr_plus 0 n = Tr_minus 0 n := by
  unfold Tr_plus Tr_minus
  by_cases hodd : n % 2 = 1
  · simp only [hodd, ↓reduceIte, carrySaveIter]
    change initS_plus n / 2 = initS_minus n / 2
    rw [initS_plus_eq_minus n hodd]
  · simp only [hodd, ↓reduceIte]

/-- **Theorem 5:** Exact carry divisibility for `3n - 1`: `2 ^ (r + 1) ∣ cr_minus r n`. -/
theorem two_pow_succ_dvd_cr_minus (r n : Nat) : 2 ^ (r + 1) ∣ cr_minus r n := by
  unfold cr_minus
  have h0 : 2 ^ 1 ∣ initC_minus n := by
    unfold initC_minus
    rw [Nat.shiftLeft_eq, Nat.pow_one]
    exact ⟨_, Nat.mul_comm _ 2⟩
  have h := two_pow_dvd_carrySaveIter r 1 (initS_minus n) (initC_minus n) h0
  simpa [Nat.add_comm] using h

/-- **Theorem 4:** Exact carry-save conservation law for `3n - 1`:
`3 * n - 1 = 2 * Tr_minus r n + cr_minus r n` for every `r` and odd `n`. -/
theorem three_mul_sub_one_conservation (r n : Nat) (hodd : n % 2 = 1) : 3 * n - 1 = 2 * Tr_minus r n + cr_minus r n := by
  have hsum : (carrySaveIter r (initS_minus n) (initC_minus n)).1 + cr_minus r n = 3 * n - 1 := by
    unfold cr_minus
    rw [carrySaveIter_sum, ← three_mul_sub_one_init n hodd]
  have hc2 : 2 ∣ cr_minus r n := by
    rcases two_pow_succ_dvd_cr_minus r n with ⟨q, hq⟩
    refine ⟨2 ^ r * q, ?_⟩
    rw [hq, Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm (2 ^ r * q) 2]
  rcases hc2 with ⟨q, hq⟩
  have heven : (carrySaveIter r (initS_minus n) (initC_minus n)).1 % 2 = 0 := by omega
  unfold Tr_minus
  simp only [hodd, ↓reduceIte]
  omega

/-- **Theorem 6:** The nontrivial `3n - 1` cycle `{5, 7, 10}` is born at `r = 2`. -/
theorem cycle_5_7_10_born_at_r2 : Tr_minus 2 5 = 7 ∧ Tr_minus 2 7 = 10 ∧ Tr_minus 2 10 = 5 := by
  decide

end CollatzSignBit
