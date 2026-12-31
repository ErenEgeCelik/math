/-!
# Carry-Deformation of the Collatz Map (`CarryDeform.lean`)

Self-contained, zero-`sorry`, zero-Mathlib Lean 4 formalization of the
3-way carry-save `r`-round Collatz deformation `T_r` and its dropped carry `c_r`.

## Main Results Formalized
1. **Exact Carry-Save Conservation** (`three_mul_add_one_eq_two_Tr_add_cr`):
   For all `r : Nat` and odd `n : Nat`, `3 * n + 1 = 2 * Tr r n + cr r n`.
2. **Exact Carry Divisibility** (`two_pow_succ_dvd_cr`):
   For all `r : Nat` and odd `n : Nat`, `2 ^ (r + 1) ∣ cr r n`.
3. **Exact Bit-Length Monovariant at `r = 0, 1`** (`Tr_zero_lt_pow`, `Tr_one_lt_pow`):
   For all `n L : Nat`, `n < 2 ^ L → Tr 0 n < 2 ^ L` and `n < 2 ^ L → Tr 1 n < 2 ^ L`.
4. **Exact Funnel-Root & Annihilation Laws** (`three_mul_nMin_add_one`, `cr_nMin`,
   `Tr_even_nMin`, `Tr_odd_nMin`):
   For `nMin r = (4 ^ (r / 2 + 1) - 1) / 3`,
   - `3 * nMin r + 1 = 4 ^ (r / 2 + 1)`
   - `cr r (nMin r) = 2 ^ (r + 1)`
   - `Tr (2 * k) (nMin (2 * k)) = 4 ^ k`
   - `Tr (2 * k + 1) (nMin (2 * k + 1)) = 0`
5. **Exact Minimum Carry-Deficit & Cycle Push-Out (Theorem 1B)** (`nMin_le_of_cr_pos`,
   `cycle_push_out`):
   If `n` is odd and `cr r n > 0`, then `nMin r ≤ n`. Consequently, any cycle `C`
   of `Tr r` containing an odd element `x` with `cr r x > 0` satisfies
   `nMin r ≤ listMax C`.
-/

namespace CarryDeform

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

/-- Initial 3-way carry-save sum `s_0 = (2n) ⊕ n ⊕ 1`. -/
def initS (n : Nat) : Nat :=
  (2 * n) ^^^ n ^^^ 1

/-- Initial 3-way carry-save carry `c_0 = (((2n)&n) | ((2n)&1) | (n&1)) << 1`. -/
def initC (n : Nat) : Nat :=
  (((2 * n) &&& n) ||| ((2 * n) &&& 1) ||| (n &&& 1)) <<< 1

/-- Sum register `s_r(n)` after `r` ripple-carry rounds on `(2n, n, 1)`. -/
def sr (r n : Nat) : Nat :=
  (carrySaveIter r (initS n) (initC n)).1

/-- Dropped carry register `c_r(n)` after `r` ripple-carry rounds on `(2n, n, 1)`. -/
def cr (r n : Nat) : Nat :=
  (carrySaveIter r (initS n) (initC n)).2

/-- The `r`-round carry-deformed Collatz map `T_r`. -/
def Tr (r n : Nat) : Nat :=
  if n % 2 = 0 then n >>> 1 else sr r n >>> 1

/-- The Syracuse funnel root `n_min(r) = (4^(r/2 + 1) - 1) / 3`. -/
def nMin (r : Nat) : Nat :=
  (4 ^ (r / 2 + 1) - 1) / 3

/-- Propagate bit-vector `p(n) = s_0(n) ⊕ c_0(n)`. -/
def propBits (n : Nat) : Nat :=
  initS n ^^^ initC n

/-- Generate bit-vector `g(n) = s_0(n) & c_0(n)`. -/
def genBits (n : Nat) : Nat :=
  initS n &&& initC n

/-! ## 2. Basic Bitwise Helpers (Core Lean 4) -/

private theorem nat_strong_ind {motive : Nat → Prop} (n : Nat)
    (h : ∀ n, (∀ m, m < n → motive m) → motive n) : motive n :=
  Nat.strongRecOn n h

private theorem testBit_div_two (a i : Nat) :
    (a / 2).testBit i = a.testBit (i + 1) := by
  rw [← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm]

private theorem testBit_two_mul (a i : Nat) :
    (2 * a).testBit (i + 1) = a.testBit i := by
  have h : 2 * a = a <<< 1 := by
    rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]
  rw [h, Nat.testBit_shiftLeft]
  simp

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

private theorem lor_div_two (a b : Nat) :
    (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_div_two, Nat.testBit_or, Nat.testBit_or, testBit_div_two, testBit_div_two]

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

private theorem lor_mod_two (a b : Nat) :
    (a ||| b) % 2 = (a % 2) ||| (b % 2) := by
  have h1 : (a ||| b).testBit 0 = (a.testBit 0 || b.testBit 0) := by
    rw [Nat.testBit_or]
  rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at h1
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hm : (a ||| b) % 2 = 0 ∨ (a ||| b) % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hm with hm | hm <;>
    simp [ha, hb, hm] at h1 ⊢

private theorem lt_two_pow_iff_testBit (a L : Nat) :
    a < 2 ^ L ↔ ∀ i, L ≤ i → a.testBit i = false := by
  induction L generalizing a with
  | zero =>
    constructor
    · intro h i _
      have ha : a = 0 := by omega
      subst ha
      simp
    · intro h
      have ha : a = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        simp [h i (Nat.zero_le i)]
      omega
  | succ L ih =>
    constructor
    · intro h i hi
      cases i with
      | zero => omega
      | succ j =>
        rw [← testBit_div_two]
        apply (ih (a / 2)).mp
        · have : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        · omega
    · intro h
      have hdiv : a / 2 < 2 ^ L := by
        apply (ih (a / 2)).mpr
        intro j hj
        rw [testBit_div_two]
        exact h (j + 1) (by omega)
      have : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega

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

private theorem le_of_testBit_imp (a b : Nat)
    (h : ∀ i, a.testBit i = true → b.testBit i = true) : a ≤ b := by
  induction a using nat_strong_ind generalizing b with
  | h a ih =>
    by_cases ha : a = 0
    · omega
    · have hdiv : a / 2 ≤ b / 2 := by
        apply ih (a / 2) (by omega)
        intro i hi
        rw [testBit_div_two] at hi ⊢
        exact h (i + 1) hi
      have hmod : a % 2 ≤ b % 2 := by
        by_cases hm : a % 2 = 0
        · omega
        · have ha1 : a % 2 = 1 := by omega
          have hb1 : b % 2 = 1 :=
            (mod_two_eq_one_iff_testBit_zero b).mpr
              (h 0 ((mod_two_eq_one_iff_testBit_zero a).mp ha1))
          omega
      omega

private theorem two_pow_le_of_testBit (n i : Nat) (h : n.testBit i = true) :
    2 ^ i ≤ n := by
  apply le_of_testBit_imp
  intro j hj
  rw [Nat.testBit_two_pow] at hj
  have hji : i = j := by simpa using hj
  subst hji
  exact h

/-! ## 3. Exact Carry-Save Conservation & Divisibility (Theorem 1) -/

/-- Exact 2-way half-adder conservation: `a + b = (a ⊕ b) + 2 * (a & b)`. -/
theorem add_eq_xor_add_two_land (a b : Nat) :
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

/-- Exact 3-way full-adder conservation:
`a + b + c = (a ⊕ b ⊕ c) + 2 * ((a & b) | (a & c) | (b & c))`. -/
theorem three_add_eq_full_adder (a b c : Nat) :
    a + b + c = (a ^^^ b ^^^ c) + 2 * (((a &&& b) ||| (a &&& c) ||| (b &&& c))) := by
  induction n_sum : a + b + c using nat_strong_ind generalizing a b c with
  | h s ih =>
    subst n_sum
    by_cases h0 : a = 0 ∧ b = 0 ∧ c = 0
    · rcases h0 with ⟨rfl, rfl, rfl⟩
      simp
    · have hlt : a / 2 + b / 2 + c / 2 < a + b + c := by omega
      have hrec := ih (a / 2 + b / 2 + c / 2) hlt (a / 2) (b / 2) (c / 2) rfl
      have hsdiv : (a ^^^ b ^^^ c) / 2 = (a / 2) ^^^ (b / 2) ^^^ (c / 2) := by
        rw [xor_div_two, xor_div_two]
      have hcdiv : (((a &&& b) ||| (a &&& c) ||| (b &&& c))) / 2 =
          (((a / 2) &&& (b / 2)) ||| ((a / 2) &&& (c / 2)) ||| ((b / 2) &&& (c / 2))) := by
        rw [lor_div_two, lor_div_two, land_div_two, land_div_two, land_div_two]
      have hsmod : (a ^^^ b ^^^ c) % 2 = (a % 2) ^^^ (b % 2) ^^^ (c % 2) := by
        rw [xor_mod_two, xor_mod_two]
      have hcmod : (((a &&& b) ||| (a &&& c) ||| (b &&& c))) % 2 =
          (((a % 2) &&& (b % 2)) ||| ((a % 2) &&& (c % 2)) ||| ((b % 2) &&& (c % 2))) := by
        rw [lor_mod_two, lor_mod_two, land_mod_two, land_mod_two, land_mod_two]
      have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
      have hc : c % 2 = 0 ∨ c % 2 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
        (rw [ha, hb, hc] at hsmod hcmod;
         simp only [Nat.zero_xor, Nat.xor_zero, Nat.xor_self,
           Nat.zero_and, Nat.and_zero, Nat.and_self,
           Nat.zero_or, Nat.or_zero, Nat.or_self] at hsmod hcmod;
         omega)

theorem carrySaveStep_sum (s c : Nat) :
    (carrySaveStep s c).1 + (carrySaveStep s c).2 = s + c := by
  unfold carrySaveStep
  rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm (s &&& c) 2]
  exact (add_eq_xor_add_two_land s c).symm

theorem carrySaveIter_sum (r s c : Nat) :
    (carrySaveIter r s c).1 + (carrySaveIter r s c).2 = s + c := by
  induction r generalizing s c with
  | zero => rfl
  | succ r ih =>
    simp only [carrySaveIter]
    rw [ih, carrySaveStep_sum]

theorem three_mul_add_one_init (n : Nat) :
    3 * n + 1 = initS n + initC n := by
  unfold initS initC
  rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm _ 2]
  have h := three_add_eq_full_adder (2 * n) n 1
  omega

private theorem initS_even_of_odd (n : Nat) (hodd : n % 2 = 1) :
    initS n % 2 = 0 := by
  unfold initS
  rw [xor_mod_two, xor_mod_two]
  have h2 : (2 * n) % 2 = 0 := by omega
  simp [h2, hodd]

private theorem initC_even (n : Nat) :
    initC n % 2 = 0 := by
  unfold initC
  rw [Nat.shiftLeft_eq, Nat.pow_one]
  omega

private theorem sr_even_of_odd (r n : Nat) (hodd : n % 2 = 1) :
    sr r n % 2 = 0 := by
  have hsum : sr r n + cr r n = 3 * n + 1 := by
    unfold sr cr
    rw [carrySaveIter_sum, ← three_mul_add_one_init]
  have hc : 2 ∣ cr r n := by
    have h0 : 2 ^ 1 ∣ initC n := by
      unfold initC
      rw [Nat.shiftLeft_eq, Nat.pow_one]
      exact ⟨_, Nat.mul_comm _ 2⟩
    have hstep : ∀ k s c, 2 ^ 1 ∣ c → 2 ^ 1 ∣ (carrySaveIter k s c).2 := by
      intro k
      induction k with
      | zero => intro s c hc; exact hc
      | succ k ih =>
        intro s c _
        simp only [carrySaveIter]
        apply ih
        unfold carrySaveStep
        rw [Nat.shiftLeft_eq, Nat.pow_one]
        exact ⟨_, Nat.mul_comm _ 2⟩
    exact hstep r (initS n) (initC n) h0
  rcases hc with ⟨q, hq⟩
  omega

/-- **Theorem 1 (Part A): Exact Carry-Save Conservation Law.**
For every `r : Nat` and odd `n : Nat`, `3 * n + 1 = 2 * Tr r n + cr r n`. -/
theorem three_mul_add_one_eq_two_Tr_add_cr (r n : Nat) (hodd : n % 2 = 1) :
    3 * n + 1 = 2 * Tr r n + cr r n := by
  have hne : n % 2 ≠ 0 := by omega
  unfold Tr
  simp only [hne, ↓reduceIte, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have heven := sr_even_of_odd r n hodd
  have hsum : sr r n + cr r n = 3 * n + 1 := by
    unfold sr cr
    rw [carrySaveIter_sum, ← three_mul_add_one_init]
  omega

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

/-- **Theorem 1 (Part B): Exact Carry Divisibility.**
For every `r : Nat` and `n : Nat`, `2 ^ (r + 1) ∣ cr r n`. -/
theorem two_pow_succ_dvd_cr (r n : Nat) :
    2 ^ (r + 1) ∣ cr r n := by
  unfold cr
  have h0 : 2 ^ 1 ∣ initC n := by
    unfold initC
    rw [Nat.shiftLeft_eq, Nat.pow_one]
    exact ⟨_, Nat.mul_comm _ 2⟩
  have h := two_pow_dvd_carrySaveIter r 1 (initS n) (initC n) h0
  simpa [Nat.add_comm] using h

/-! ## 4. Exact Bit-Length Monovariant at `r = 0` and `r = 1` (Theorem 2, Part A) -/

private theorem xor_lt_two_pow {a b M : Nat} (ha : a < 2 ^ M) (hb : b < 2 ^ M) :
    a ^^^ b < 2 ^ M := by
  rw [lt_two_pow_iff_testBit] at ha hb ⊢
  intro i hi
  rw [Nat.testBit_xor, ha i hi, hb i hi]
  rfl

private theorem land_lt_two_pow_right {a b M : Nat} (hb : b < 2 ^ M) :
    a &&& b < 2 ^ M := by
  rw [lt_two_pow_iff_testBit] at hb ⊢
  intro i hi
  rw [Nat.testBit_and, hb i hi, Bool.and_false]

private theorem lor_lt_two_pow {a b M : Nat} (ha : a < 2 ^ M) (hb : b < 2 ^ M) :
    a ||| b < 2 ^ M := by
  rw [lt_two_pow_iff_testBit] at ha hb ⊢
  intro i hi
  rw [Nat.testBit_or, ha i hi, hb i hi]
  rfl

private theorem initS_lt_two_pow_succ {n L : Nat} (hodd : n % 2 = 1) (h : n < 2 ^ L) :
    initS n < 2 ^ (L + 1) := by
  have hL : 1 ≤ L := by
    by_cases h0 : L = 0
    · subst h0; omega
    · omega
  have h2pow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
  have h2n : 2 * n < 2 ^ (L + 1) := by omega
  have hn : n < 2 ^ (L + 1) := by omega
  have h1 : 1 < 2 ^ (L + 1) := by
    have : 2 ≤ 2 ^ L := by
      calc 2 = 2 ^ 1 := by rfl
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
    omega
  unfold initS
  exact xor_lt_two_pow (xor_lt_two_pow h2n hn) h1

private theorem initC_lt_two_pow_succ {n L : Nat} (hodd : n % 2 = 1) (h : n < 2 ^ L) :
    initC n < 2 ^ (L + 1) := by
  have hL : 1 ≤ L := by
    by_cases h0 : L = 0
    · subst h0; omega
    · omega
  have h1L : 1 < 2 ^ L := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
  have ht1 : (2 * n) &&& n < 2 ^ L := land_lt_two_pow_right h
  have ht2 : (2 * n) &&& 1 < 2 ^ L := land_lt_two_pow_right h1L
  have ht3 : n &&& 1 < 2 ^ L := land_lt_two_pow_right h1L
  have hor : (((2 * n) &&& n) ||| ((2 * n) &&& 1) ||| (n &&& 1)) < 2 ^ L :=
    lor_lt_two_pow (lor_lt_two_pow ht1 ht2) ht3
  unfold initC
  rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.pow_succ]
  omega

/-- **Theorem 2 (Part A, `r = 0`):** `T_0` never increases bit-length. -/
theorem Tr_zero_lt_pow (n L : Nat) (h : n < 2 ^ L) :
    Tr 0 n < 2 ^ L := by
  unfold Tr
  split
  · rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
    omega
  · rename_i hne
    have hodd : n % 2 = 1 := by omega
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have hs : sr 0 n < 2 ^ (L + 1) := initS_lt_two_pow_succ hodd h
    have h2pow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

/-- **Theorem 2 (Part A, `r = 1`):** `T_1` STILL never increases bit-length! -/
theorem Tr_one_lt_pow (n L : Nat) (h : n < 2 ^ L) :
    Tr 1 n < 2 ^ L := by
  unfold Tr
  split
  · rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
    omega
  · rename_i hne
    have hodd : n % 2 = 1 := by omega
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have hs0 : initS n < 2 ^ (L + 1) := initS_lt_two_pow_succ hodd h
    have hc0 : initC n < 2 ^ (L + 1) := initC_lt_two_pow_succ hodd h
    have hs1 : sr 1 n < 2 ^ (L + 1) := by
      unfold sr carrySaveIter carrySaveStep
      exact xor_lt_two_pow hs0 hc0
    have h2pow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

/-! ## 5. Exact Funnel-Root `nMin r` & Annihilation Dichotomy (Theorem 3) -/

private theorem three_dvd_four_pow_sub_one (m : Nat) :
    3 ∣ (4 ^ m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases ih with ⟨q, hq⟩
    have h4 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by omega)
    refine ⟨4 * q + 1, ?_⟩
    rw [Nat.pow_succ]
    omega

/-- `3 * n_min(r) + 1 = 4 ^ (r / 2 + 1)`. -/
theorem three_mul_nMin_add_one (r : Nat) :
    3 * nMin r + 1 = 4 ^ (r / 2 + 1) := by
  unfold nMin
  have hd := three_dvd_four_pow_sub_one (r / 2 + 1)
  have h1 : 1 ≤ 4 ^ (r / 2 + 1) := Nat.one_le_pow _ 4 (by omega)
  rcases hd with ⟨q, hq⟩
  have hdiv : (4 ^ (r / 2 + 1) - 1) / 3 = q := by omega
  omega

theorem nMin_odd (r : Nat) : nMin r % 2 = 1 := by
  have h := three_mul_nMin_add_one r
  have h4 : 4 ^ (r / 2 + 1) % 2 = 0 := by
    rw [Nat.pow_succ]
    omega
  omega

/-- Auxiliary binary representation of `(4^m - 1) / 3`. -/
private def altOnes : Nat → Nat
  | 0 => 0
  | m + 1 => 4 * altOnes m + 1

private theorem three_mul_altOnes (m : Nat) :
    3 * altOnes m + 1 = 4 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold altOnes
    rw [Nat.pow_succ]
    omega

private theorem altOnes_eq_nMin (r : Nat) :
    altOnes (r / 2 + 1) = nMin r := by
  have h1 := three_mul_altOnes (r / 2 + 1)
  have h2 := three_mul_nMin_add_one r
  omega

private theorem testBit_altOnes (m i : Nat) :
    (altOnes m).testBit i = (i % 2 == 0 && i < 2 * m) := by
  induction m generalizing i with
  | zero => simp [altOnes]
  | succ m ih =>
    unfold altOnes
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      have : (4 * altOnes m + 1) % 2 = 1 := by omega
      simp [this]
    | succ j =>
      cases j with
      | zero =>
        rw [← testBit_div_two, Nat.testBit_zero]
        have : (4 * altOnes m + 1) / 2 = 2 * altOnes m := by omega
        rw [this]
        simp
      | succ k =>
        rw [← testBit_div_two, ← testBit_div_two]
        have : (4 * altOnes m + 1) / 2 / 2 = altOnes m := by omega
        rw [this, ih k]
        have hm : (k + 2) % 2 = k % 2 := by omega
        have hl : (k + 2 < 2 * (m + 1)) ↔ (k < 2 * m) := by omega
        simp [hm, hl]

private theorem testBit_one_ge_one (i : Nat) (hi : 1 ≤ i) :
    (1 : Nat).testBit i = false := by
  have h : (1 : Nat) < 2 ^ 1 := by decide
  exact (lt_two_pow_iff_testBit 1 1).mp h i hi

private theorem two_mul_altOnes_land_altOnes (m : Nat) :
    (2 * altOnes m) &&& (altOnes m) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases i with
  | zero =>
    rw [testBit_two_mul_zero]
    rfl
  | succ j =>
    rw [testBit_two_mul, testBit_altOnes, testBit_altOnes]
    have : (j % 2 == 0) = false ∨ ((j + 1) % 2 == 0) = false := by
      by_cases h : j % 2 = 0 <;> simp [h] <;> omega
    rcases this with h | h <;> simp [h]

private theorem initC_altOnes_succ (m : Nat) :
    initC (altOnes (m + 1)) = 2 := by
  unfold initC
  rw [two_mul_altOnes_land_altOnes]
  have hodd : altOnes (m + 1) % 2 = 1 := by
    unfold altOnes; omega
  have h1 : (2 * altOnes (m + 1)) &&& 1 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => rw [Nat.testBit_and, testBit_two_mul_zero]; rfl
    | succ j => rw [Nat.testBit_and, testBit_one_ge_one (j + 1) (by omega), Bool.and_false, Nat.zero_testBit]
  have h2 : altOnes (m + 1) &&& 1 = 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_and, (mod_two_eq_one_iff_testBit_zero _).mp hodd]
      rfl
    | succ j =>
      rw [Nat.testBit_and, testBit_one_ge_one (j + 1) (by omega), Bool.and_false]
  rw [h1, h2]
  rfl

private theorem initS_altOnes_succ (m : Nat) :
    initS (altOnes (m + 1)) = 4 ^ (m + 1) - 2 := by
  have h1 := three_mul_add_one_init (altOnes (m + 1))
  have h2 := three_mul_altOnes (m + 1)
  have h3 := initC_altOnes_succ m
  omega

private theorem sub_two_pow_xor_two_pow (M k : Nat) (hk : k + 1 ≤ M) :
    (2 ^ M - 2 ^ k) ^^^ 2 ^ k = 2 ^ M - 2 ^ (k + 1) := by
  have hle : 2 ^ (k + 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hk
  have hdvd : 2 ^ (k + 1) ∣ (2 ^ M - 2 ^ (k + 1)) := by
    have hpow : 2 ^ (k + 1) ∣ 2 ^ M := Nat.pow_dvd_pow 2 hk
    rcases hpow with ⟨q, hq⟩
    refine ⟨q - 1, ?_⟩
    cases q with
    | zero => simp at hq
    | succ q' => rw [hq, Nat.mul_succ, Nat.add_sub_cancel]; simp
  have hadd : (2 ^ M - 2 ^ (k + 1)) + 2 ^ k = 2 ^ M - 2 ^ k := by
    rw [Nat.pow_succ] at hle ⊢
    omega
  have hand : (2 ^ M - 2 ^ (k + 1)) &&& 2 ^ k = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hi : k = i
    · subst hi
      rw [(two_pow_dvd_iff_testBit _ (k + 1)).mp hdvd k (by omega)]
      simp
    · simp [hi]
  have hsum := add_eq_xor_add_two_land (2 ^ M - 2 ^ (k + 1)) (2 ^ k)
  rw [hand, Nat.mul_zero, Nat.add_zero, hadd] at hsum
  calc (2 ^ M - 2 ^ k) ^^^ 2 ^ k
      = ((2 ^ M - 2 ^ (k + 1)) ^^^ 2 ^ k) ^^^ 2 ^ k := by rw [hsum, Nat.add_zero]
    _ = 2 ^ M - 2 ^ (k + 1) := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_xor, Nat.testBit_xor]
        cases ((2 ^ M - 2 ^ (k + 1)).testBit i) <;> cases ((2 ^ k).testBit i) <;> rfl

private theorem sub_two_pow_land_two_pow (M k : Nat) (hk : k + 1 ≤ M) :
    (2 ^ M - 2 ^ k) &&& 2 ^ k = 2 ^ k := by
  have h1 := add_eq_xor_add_two_land (2 ^ M - 2 ^ k) (2 ^ k)
  have h2 := sub_two_pow_xor_two_pow M k hk
  have hle : 2 ^ (k + 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hk
  rw [h2] at h1
  rw [Nat.pow_succ] at hle h1
  omega

private theorem carrySaveIter_power_runway (r M : Nat) (h : r + 1 ≤ M) :
    carrySaveIter r (2 ^ M - 2) 2 = (2 ^ M - 2 ^ (r + 1), 2 ^ (r + 1)) := by
  induction r with
  | zero => simp [carrySaveIter]
  | succ r ih =>
    have hr : r + 1 ≤ M := by omega
    have hstep : carrySaveIter (r + 1) (2 ^ M - 2) 2 =
        carrySaveStep (carrySaveIter r (2 ^ M - 2) 2).1 (carrySaveIter r (2 ^ M - 2) 2).2 := by
      clear ih hr h
      have hcomm : ∀ k s c,
          carrySaveIter (k + 1) s c =
            carrySaveStep (carrySaveIter k s c).1 (carrySaveIter k s c).2 := by
        intro k
        induction k with
        | zero => intro s c; rfl
        | succ k ihk =>
          intro s c
          simp only [carrySaveIter]
          exact ihk _ _
      exact hcomm r (2 ^ M - 2) 2
    rw [hstep, ih hr]
    unfold carrySaveStep
    rw [sub_two_pow_xor_two_pow M (r + 1) h, sub_two_pow_land_two_pow M (r + 1) h]
    rw [Nat.shiftLeft_eq, Nat.pow_one, ← Nat.pow_succ]

private theorem four_pow_eq_two_pow (m : Nat) : 4 ^ m = 2 ^ (2 * m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h4 : (4 : Nat) = 2 ^ 2 := rfl
    rw [Nat.pow_succ, ih, h4, ← Nat.pow_add, Nat.mul_succ]

/-- **Theorem 3 (Part A):** At `n_min(r)`, the dropped carry is exactly `2 ^ (r + 1)`. -/
theorem cr_nMin (r : Nat) : cr r (nMin r) = 2 ^ (r + 1) := by
  unfold cr
  rw [← altOnes_eq_nMin r, initS_altOnes_succ, initC_altOnes_succ, four_pow_eq_two_pow]
  have hle : r + 1 ≤ 2 * (r / 2 + 1) := by omega
  rw [carrySaveIter_power_runway r (2 * (r / 2 + 1)) hle]

/-- **Theorem 3 (Part B, Even `r`):** `T_{2k}(n_min(2k)) = 4 ^ k`. -/
theorem Tr_even_nMin (k : Nat) : Tr (2 * k) (nMin (2 * k)) = 4 ^ k := by
  have hodd := nMin_odd (2 * k)
  have hcons := three_mul_add_one_eq_two_Tr_add_cr (2 * k) (nMin (2 * k)) hodd
  have hmin := three_mul_nMin_add_one (2 * k)
  have hcr := cr_nMin (2 * k)
  have hdiv : (2 * k) / 2 = k := by omega
  rw [hdiv] at hmin
  rw [hmin, hcr, four_pow_eq_two_pow] at hcons
  rw [four_pow_eq_two_pow]
  have hpow : 2 ^ (2 * (k + 1)) = 2 * 2 ^ (2 * k + 1) := by
    have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hpow2 : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  omega

/-- **Theorem 3 (Part C, Odd `r` Annihilation):** `T_{2k+1}(n_min(2k+1)) = 0`. -/
theorem Tr_odd_nMin (k : Nat) : Tr (2 * k + 1) (nMin (2 * k + 1)) = 0 := by
  have hodd := nMin_odd (2 * k + 1)
  have hcons := three_mul_add_one_eq_two_Tr_add_cr (2 * k + 1) (nMin (2 * k + 1)) hodd
  have hmin := three_mul_nMin_add_one (2 * k + 1)
  have hcr := cr_nMin (2 * k + 1)
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hdiv] at hmin
  rw [hmin, hcr, four_pow_eq_two_pow] at hcons
  have heq : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
  rw [heq] at hcons
  omega

/-! ## 6. Exact Carry-Chain Lemma, Minimality of `nMin`, and Cycle Push-Out (Theorem 1B) -/

private theorem carrySaveIter_step_right (r s c : Nat) :
    carrySaveIter (r + 1) s c =
      carrySaveStep (carrySaveIter r s c).1 (carrySaveIter r s c).2 := by
  induction r generalizing s c with
  | zero => rfl
  | succ r ih =>
    simp only [carrySaveIter]
    exact ih _ _

private theorem sr_succ_eq (r n : Nat) :
    sr (r + 1) n = sr r n ^^^ cr r n := by
  unfold sr cr
  rw [carrySaveIter_step_right]
  rfl

private theorem cr_succ_eq (r n : Nat) :
    cr (r + 1) n = (sr r n &&& cr r n) <<< 1 := by
  unfold sr cr
  rw [carrySaveIter_step_right]
  rfl

private theorem prop_and_gen_false (n i : Nat) :
    (propBits n).testBit i = true → (genBits n).testBit i = false := by
  unfold propBits genBits
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases (initS n).testBit i <;> cases (initC n).testBit i <;> simp

private theorem sr_eq_prop_of_cr_zero (m n i : Nat) (hm : 1 ≤ m)
    (h : ∀ d, 1 ≤ d → d < m → (cr d n).testBit i = false) :
    (sr m n).testBit i = (propBits n).testBit i := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      unfold sr propBits carrySaveIter carrySaveStep
      rfl
    | succ m' =>
      rw [sr_succ_eq, Nat.testBit_xor]
      have hcr : (cr (m' + 1) n).testBit i = false := h (m' + 1) (by omega) (by omega)
      rw [hcr, Bool.xor_false]
      apply ih (by omega)
      intro d hd1 hd2
      exact h d hd1 (by omega)

/-- **Exact Carry-Chain Lemma (Forward Direction):**
If bit `j` of `c_r(n)` is `1` (for `r ≥ 1`), then `r ≤ j`, `g_{j-r} = 1`,
and `p_{j-d} = 1` for every `1 ≤ d < r`. -/
theorem cr_testBit_chain (r n j : Nat) (hr : 1 ≤ r)
    (h : (cr r n).testBit j = true) :
    r ≤ j ∧ (genBits n).testBit (j - r) = true ∧
      ∀ d, 1 ≤ d → d < r → (propBits n).testBit (j - d) = true := by
  induction r using nat_strong_ind generalizing j with
  | h r ih =>
    cases r with
    | zero => omega
    | succ r' =>
      cases r' with
      | zero =>
        -- Base case r = 1: cr 1 n = genBits n <<< 1
        have hcr1 : cr 1 n = genBits n <<< 1 := by
          unfold cr genBits carrySaveIter carrySaveStep
          rfl
        rw [hcr1, Nat.testBit_shiftLeft] at h
        cases j with
        | zero => simp at h
        | succ j' =>
          simp only [Nat.succ_le_succ_iff, Nat.zero_le, decide_true, Bool.true_and,
            Nat.add_sub_cancel] at h
          refine ⟨by omega, h, ?_⟩
          intro d hd1 hd2
          omega
      | succ r'' =>
        -- Inductive step for r = r'' + 2
        rw [cr_succ_eq, Nat.testBit_shiftLeft] at h
        cases j with
        | zero => simp at h
        | succ j' =>
          simp only [Nat.succ_le_succ_iff, Nat.zero_le, decide_true, Bool.true_and,
            Nat.add_sub_cancel, Nat.testBit_and, Bool.and_eq_true] at h
          rcases h with ⟨hs, hc⟩
          have hprev := ih (r'' + 1) (by omega) j' (by omega) hc
          rcases hprev with ⟨hle, hgen, hprop⟩
          have hcr_zero : ∀ d, 1 ≤ d → d < r'' + 1 → (cr d n).testBit j' = false := by
            intro d hd1 hd2
            cases hcd : (cr d n).testBit j' with
            | false => rfl
            | true =>
              have hchain := ih d (by omega) j' hd1 hcd
              have hg_true : (genBits n).testBit (j' - d) = true := hchain.2.1
              have hp_true : (propBits n).testBit (j' - d) = true := hprop d hd1 hd2
              have hg_false := prop_and_gen_false n (j' - d) hp_true
              rw [hg_true] at hg_false
              exact Bool.noConfusion hg_false
          have hpj' : (propBits n).testBit j' = true := by
            rw [← sr_eq_prop_of_cr_zero (r'' + 1) n j' (by omega) hcr_zero]
            exact hs
          refine ⟨by omega, ?_, ?_⟩
          · have hsub : j' + 1 - (r'' + 2) = j' - (r'' + 1) := by omega
            rw [hsub]
            exact hgen
          · intro d hd1 hd2
            cases d with
            | zero => omega
            | succ d' =>
              cases d' with
              | zero =>
                have hsub : j' + 1 - 1 = j' := by omega
                rw [hsub]
                exact hpj'
              | succ d'' =>
                have hsub : j' + 1 - (d'' + 2) = j' - (d'' + 1) := by omega
                rw [hsub]
                exact hprop (d'' + 1) (by omega) (by omega)

private theorem initS_testBit_ge_two (n i : Nat) (hi : 2 ≤ i) :
    (initS n).testBit i = (n.testBit (i - 1) ^^ n.testBit i) := by
  unfold initS
  rw [Nat.testBit_xor, Nat.testBit_xor, testBit_one_ge_one i (by omega), Bool.xor_false]
  cases i with
  | zero => omega
  | succ i' =>
    rw [testBit_two_mul]
    simp

private theorem initC_testBit_ge_two (n i : Nat) (hi : 2 ≤ i) :
    (initC n).testBit i = (n.testBit (i - 2) && n.testBit (i - 1)) := by
  unfold initC
  rw [Nat.testBit_shiftLeft]
  cases i with
  | zero => omega
  | succ i' =>
    cases i' with
    | zero => omega
    | succ i'' =>
      simp only [Nat.succ_le_succ_iff, Nat.zero_le, decide_true, Bool.true_and,
        Nat.add_sub_cancel, Nat.testBit_or, Nat.testBit_and]
      rw [testBit_two_mul, testBit_one_ge_one (i'' + 1) (by omega),
        Bool.and_false, Bool.and_false, Bool.or_false, Bool.or_false]
      simp

private theorem genBits_testBit_zero (n : Nat) :
    (genBits n).testBit 0 = false := by
  unfold genBits
  rw [Nat.testBit_and, (mod_two_eq_zero_iff_testBit_zero (initC n)).mp (initC_even n),
    Bool.and_false]

private theorem genBits_testBit_one (n : Nat) (hodd : n % 2 = 1) :
    (genBits n).testBit 1 = !(n.testBit 1) := by
  unfold genBits initS initC
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_shiftLeft]
  have h0 : n.testBit 0 = true := (mod_two_eq_one_iff_testBit_zero n).mp hodd
  have h1 : (1 : Nat).testBit 0 = true := by decide
  simp only [Nat.le_refl, decide_true, Bool.true_and, Nat.sub_self,
    Nat.testBit_or, Nat.testBit_and, testBit_two_mul, testBit_two_mul_zero,
    testBit_one_ge_one 1 (by omega), h0, h1]
  cases n.testBit 1 <;> rfl

private theorem genBits_forces (n k : Nat) (hodd : n % 2 = 1) (hk : 1 ≤ k)
    (hg : (genBits n).testBit k = true) :
    n.testBit k = false ∧ n.testBit (k - 1) = true ∧ (2 ≤ k → n.testBit (k - 2) = true) := by
  by_cases hk1 : k = 1
  · subst hk1
    rw [genBits_testBit_one n hodd] at hg
    have hn1 : n.testBit 1 = false := by
      cases hval : n.testBit 1 with
      | false => rfl
      | true => rw [hval] at hg; exact Bool.noConfusion hg
    have hn0 : n.testBit 0 = true := (mod_two_eq_one_iff_testBit_zero n).mp hodd
    exact ⟨hn1, hn0, fun h => by omega⟩
  · have hk2 : 2 ≤ k := by omega
    unfold genBits at hg
    rw [Nat.testBit_and, initS_testBit_ge_two n k hk2, initC_testBit_ge_two n k hk2] at hg
    cases ha : n.testBit (k - 2) <;> cases hb : n.testBit (k - 1) <;> cases hc : n.testBit k <;>
      simp [ha, hb, hc] at hg
    exact ⟨rfl, rfl, fun _ => rfl⟩

private theorem chain_forces_alt (r n k : Nat) (hodd : n % 2 = 1) (hk : 1 ≤ k)
    (hg : (genBits n).testBit k = true)
    (hp : ∀ t, 1 ≤ t → t < r → (propBits n).testBit (k + t) = true) :
    ∀ t, 1 ≤ t → t < r → n.testBit (k + t) = (t % 2 == 1) := by
  have hgf := genBits_forces n k hodd hk hg
  intro t ht1 htr
  induction t using nat_strong_ind with
  | h t ih =>
    have hge2 : 2 ≤ k + t := by omega
    have hpt := hp t ht1 htr
    unfold propBits at hpt
    rw [Nat.testBit_xor, initS_testBit_ge_two n (k + t) hge2,
      initC_testBit_ge_two n (k + t) hge2] at hpt
    by_cases ht_eq : t = 1
    · subst ht_eq
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub, hgf.1] at hpt
      simp at hpt
      exact hpt
    · have ht2 : 2 ≤ t := by omega
      have hprev : n.testBit (k + (t - 1)) = ((t - 1) % 2 == 1) :=
        ih (t - 1) (by omega) (by omega) (by omega)
      have hprev2 : n.testBit (k + t - 2) = false ∨ n.testBit (k + t - 1) = false := by
        by_cases ht_eq2 : t = 2
        · subst ht_eq2
          left
          have : k + 2 - 2 = k := by omega
          rw [this]
          exact hgf.1
        · have hprev_prev : n.testBit (k + (t - 2)) = ((t - 2) % 2 == 1) :=
            ih (t - 2) (by omega) (by omega) (by omega)
          have hs1 : k + t - 1 = k + (t - 1) := by omega
          have hs2 : k + t - 2 = k + (t - 2) := by omega
          rw [hs1, hs2, hprev, hprev_prev]
          by_cases hm : t % 2 = 0
          · left; have h2m : (t - 2) % 2 = 0 := by omega
            rw [h2m]; rfl
          · right; have h1m : (t - 1) % 2 = 0 := by omega
            rw [h1m]; rfl
      have hc0 : (n.testBit (k + t - 2) && n.testBit (k + t - 1)) = false := by
        rcases hprev2 with h1 | h2
        · simp [h1]
        · simp [h2]
      rw [hc0, Bool.xor_false] at hpt
      have hs1 : k + t - 1 = k + (t - 1) := by omega
      rw [hs1, hprev] at hpt
      by_cases hm : t % 2 = 0
      · have hm1 : (t - 1) % 2 = 1 := by omega
        simp [hm, hm1] at hpt ⊢
        exact hpt
      · have hm1 : (t - 1) % 2 = 0 := by omega
        have hm2 : t % 2 = 1 := by omega
        simp [hm1, hm2] at hpt ⊢
        exact hpt

private theorem exists_testBit_of_pos (a : Nat) (h : 0 < a) :
    ∃ j, a.testBit j = true := by
  apply Classical.byContradiction
  intro hnone
  have hall : ∀ j, a.testBit j = false := by
    intro j
    cases hv : a.testBit j with
    | false => rfl
    | true => exact absurd ⟨j, hv⟩ hnone
  have ha0 : a = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp [hall j]
  omega

/-- **Theorem 1A (Minimality of `n_min(r)`):**
For every `r : Nat` and every odd `n : Nat` with `c_r(n) > 0`, `n_min(r) ≤ n`. -/
theorem nMin_le_of_cr_pos (r n : Nat) (hodd : n % 2 = 1) (hpos : 0 < cr r n) :
    nMin r ≤ n := by
  cases r with
  | zero =>
    have hmin0 : nMin 0 = 1 := by decide
    omega
  | succ r' =>
    rcases exists_testBit_of_pos (cr (r' + 1) n) hpos with ⟨j, hj⟩
    have hchain := cr_testBit_chain (r' + 1) n j (by omega) hj
    rcases hchain with ⟨hle, hgen, hprop⟩
    let k := j - (r' + 1)
    have hk_pos : 1 ≤ k := by
      by_cases hk0 : k = 0
      · have hk0' : j - (r' + 1) = 0 := hk0
        rw [hk0', genBits_testBit_zero] at hgen
        exact Bool.noConfusion hgen
      · omega
    have hp_shifted : ∀ t, 1 ≤ t → t < r' + 1 → (propBits n).testBit (k + t) = true := by
      intro t ht1 htr
      have hd : 1 ≤ r' + 1 - t ∧ r' + 1 - t < r' + 1 := by omega
      have hsub : j - (r' + 1 - t) = k + t := by omega
      rw [← hsub]
      exact hprop (r' + 1 - t) hd.1 hd.2
    have halt := chain_forces_alt (r' + 1) n k hodd hk_pos hgen hp_shifted
    by_cases hk1 : k = 1
    · -- Case k = 1: all even bits 0, 2, ..., 2*((r'+1)/2) of n are 1, so nMin (r'+1) ≤ n.
      rw [← altOnes_eq_nMin (r' + 1)]
      apply le_of_testBit_imp
      intro i hi
      rw [testBit_altOnes] at hi
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi
      rcases hi with ⟨heven, hlt⟩
      by_cases hi0 : i = 0
      · subst hi0
        exact (mod_two_eq_one_iff_testBit_zero n).mp hodd
      · have hti : 1 ≤ i - 1 ∧ i - 1 < r' + 1 := by omega
        have heq : k + (i - 1) = i := by omega
        have hbit := halt (i - 1) hti.1 hti.2
        rw [heq] at hbit
        have hodd_t : (i - 1) % 2 = 1 := by omega
        simpa [hodd_t] using hbit
    · -- Case k ≥ 2: n has a 1-bit strictly above nMin (r' + 1)
      have hk2 : 2 ≤ k := by omega
      by_cases hr1 : r' = 0
      · subst hr1
        have hmin1 : nMin (0 + 1) = 1 := by decide
        omega
      · have hr_ge2 : 2 ≤ r' + 1 := by omega
        let t := 2 * ((r' + 1) / 2) - 1
        have ht1 : 1 ≤ t := by omega
        have htr : t < r' + 1 := by omega
        have htodd : t % 2 = 1 := by omega
        have hbit : n.testBit (k + t) = true := by
          have := halt t ht1 htr
          simpa [htodd] using this
        have hpow_le : 2 ^ (k + t) ≤ n := two_pow_le_of_testBit n (k + t) hbit
        have hexp : 2 * ((r' + 1) / 2) + 1 ≤ k + t := by omega
        have hpow_mono : 2 ^ (2 * ((r' + 1) / 2) + 1) ≤ 2 ^ (k + t) :=
          Nat.pow_le_pow_right (by omega) hexp
        have hmin_lt : nMin (r' + 1) ≤ 2 ^ (2 * ((r' + 1) / 2) + 1) := by
          have h3 := three_mul_nMin_add_one (r' + 1)
          rw [four_pow_eq_two_pow] at h3
          have h2 : 2 ^ (2 * ((r' + 1) / 2 + 1)) = 2 * 2 ^ (2 * ((r' + 1) / 2) + 1) := by
            have : 2 * ((r' + 1) / 2 + 1) = (2 * ((r' + 1) / 2) + 1) + 1 := by omega
            rw [this, Nat.pow_succ, Nat.mul_comm]
          omega
        omega

/-- Maximum element of a list of natural numbers (`0` for the empty list). -/
def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

theorem le_listMax_of_mem {x : Nat} {xs : List Nat} (hx : x ∈ xs) :
    x ≤ listMax xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    simp only [listMax]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_max_left x (listMax ys)
    · exact Nat.le_trans (ih hmem) (Nat.le_max_right y (listMax ys))

/-- A non-empty list `C` is a cycle of `T_r` if each element maps to the next
(cyclically wrapping the last element back to the head). -/
def IsCycle (r : Nat) (C : List Nat) : Prop :=
  C ≠ [] ∧ ∀ (i : Nat) (hi : i < C.length),
    Tr r (C.get ⟨i, hi⟩) = C.get ⟨(i + 1) % C.length, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)⟩

/-- **Theorem 1B (Exponential Cycle Push-Out):**
If `C` is a cycle of `T_r` containing an odd element `x ∈ C` with positive dropped
carry `c_r(x) > 0`, then `max(C) ≥ n_min(r) = (4^(r/2 + 1) - 1) / 3`. -/
theorem cycle_push_out (r : Nat) (C : List Nat) (_hC : IsCycle r C)
    (x : Nat) (hx : x ∈ C) (hodd : x % 2 = 1) (hpos : 0 < cr r x) :
    nMin r ≤ listMax C :=
  Nat.le_trans (nMin_le_of_cr_pos r x hodd hpos) (le_listMax_of_mem hx)

end CarryDeform
