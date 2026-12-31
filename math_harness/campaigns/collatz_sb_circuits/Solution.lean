/-!
# Complete Duality & Universal Exponential Obstructions for Stern–Brocot 1- and 2-Circuits

Zero-Mathlib, zero-`sorry`, zero-`native_decide` pure core Lean 4.37.1 formalization.
Covers ALL pairs `(u, v)` in the infinite Stern–Brocot tree rooted at `([false], [true])`,
ALL block multiplicities `a, b, a1, b1, a2, b2 ≥ 1`, and ALL cyclic rotations,
simultaneously for both `3n + 1` (`D > 0`) and `3n - 1` (`D < 0`).
-/

namespace CollatzSBCircuits

def wordL (w : List Bool) : Nat := w.length

def wordO : List Bool → Nat
  | [] => 0
  | false :: t => wordO t
  | true :: t => wordO t + 1

def wordB : List Bool → Int
  | [] => 0
  | false :: t => 2 * wordB t
  | true :: t => (3 : Int) ^ (wordO t) + 2 * wordB t

def wordD (L O : Nat) : Int := (2 : Int) ^ L - (3 : Int) ^ O

def wordDOf (w : List Bool) : Int := wordD (wordL w) (wordO w)

def geoQ (L O : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => (3 : Int) ^ O * geoQ L O k + (2 : Int) ^ (k * L)

def repeatWord (u : List Bool) : Nat → List Bool
  | 0 => []
  | k + 1 => u ++ repeatWord u k

def rotOne : List Bool → List Bool
  | [] => []
  | b :: t => t ++ [b]

def rotN : Nat → List Bool → List Bool
  | 0, w => w
  | r + 1, w => rotN r (rotOne w)

inductive SBPair : List Bool → List Bool → Prop where
  | base : SBPair [false] [true]
  | left {u v : List Bool} : SBPair u v → SBPair u (u ++ v)
  | right {u v : List Bool} : SBPair u v → SBPair (u ++ v) v

-- ---------------------------------------------------------------------------
-- Integer & Nat power helpers
-- ---------------------------------------------------------------------------

private theorem int_pow_pos (a : Int) (ha : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Int.pow_succ]; exact Int.mul_pos ih ha

private theorem int_pow_nonneg (a : Int) (ha : 0 ≤ a) (n : Nat) : 0 ≤ a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih ha

private theorem int_pow_le_of_le {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
    a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ]
    have hbn : 0 ≤ b ^ n := int_pow_nonneg b (Int.le_trans ha hab) n
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ih ha) (Int.mul_le_mul_of_nonneg_left hab hbn)

private theorem int_pow_le_pow_right {a : Int} (ha : 1 ≤ a) {m n : Nat} (hmn : m ≤ n) :
    a ^ m ≤ a ^ n := by
  have hd : n = m + (n - m) := by omega
  rw [hd, Int.pow_add]
  have h1 : 1 ≤ a ^ (n - m) := by
    have := int_pow_le_of_le (by decide : (0 : Int) ≤ 1) ha (n - m)
    rwa [Int.one_pow] at this
  have hmul := Int.mul_le_mul_of_nonneg_left h1 (int_pow_nonneg a (by omega) m)
  rw [Int.mul_one] at hmul
  exact hmul

private theorem int_mul_le_mul_nonneg {a b c d : Int}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_right hab hc)
    (Int.mul_le_mul_of_nonneg_left hcd (Int.le_trans ha hab))

private theorem int_mul_lt_mul_pos {a b c d : Int}
    (hb : 0 < b) (hc : 0 ≤ c) (hab : a < b) (hcd : c < d) : a * c < b * d :=
  Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hab) hc)
    (Int.mul_lt_mul_of_pos_left hcd hb)

private theorem int_pow_lt_of_lt {a b : Int} (ha : 0 ≤ a) (hab : a < b) :
    ∀ n : Nat, 1 ≤ n → a ^ n < b ^ n
  | 0, hn => absurd hn (by decide)
  | 1, _ => by rw [Int.pow_one, Int.pow_one]; exact hab
  | n + 2, _ => by
    have ih := int_pow_lt_of_lt ha hab (n + 1) (Nat.succ_pos n)
    rw [Int.pow_succ a (n + 1), Int.pow_succ b (n + 1)]
    exact int_mul_lt_mul_pos (Int.lt_of_le_of_lt (int_pow_nonneg a ha (n + 1)) ih) ha ih hab

private theorem int_le_of_dvd_pos {a b : Int} (hb : 0 < b) (h : a ∣ b) : a.natAbs ≤ b.natAbs :=
  Nat.le_of_dvd (by omega) (Int.natAbs_dvd_natAbs.mpr h)

private theorem int_natAbs_add_of_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b).natAbs = a.natAbs + b.natAbs := by omega

private theorem nat_pow2_lt_pow3_mul {Lx Ox : Nat} (hstep : (2 : Int) ^ Lx < (3 : Int) ^ Ox) :
    ∀ n : Nat, 1 ≤ n → (2 : Int) ^ (n * Lx) < (3 : Int) ^ (n * Ox)
  | 0, hn => absurd hn (by decide)
  | 1, _ => by simpa using hstep
  | n + 2, _ => by
    have ih := nat_pow2_lt_pow3_mul hstep (n + 1) (Nat.succ_pos n)
    rw [Nat.succ_mul (n + 1), Nat.succ_mul (n + 1), Int.pow_add, Int.pow_add]
    exact int_mul_lt_mul_pos (int_pow_pos 3 (by decide) _) (int_pow_nonneg 2 (by decide) _) ih hstep

private theorem nat_pow3_lt_pow2_mul {Ly Oy : Nat} (hstep : (3 : Int) ^ Oy < (2 : Int) ^ Ly) :
    ∀ n : Nat, 1 ≤ n → (3 : Int) ^ (n * Oy) < (2 : Int) ^ (n * Ly)
  | 0, hn => absurd hn (by decide)
  | 1, _ => by simpa using hstep
  | n + 2, _ => by
    have ih := nat_pow3_lt_pow2_mul hstep (n + 1) (Nat.succ_pos n)
    rw [Nat.succ_mul (n + 1), Nat.succ_mul (n + 1), Int.pow_add, Int.pow_add]
    exact int_mul_lt_mul_pos (int_pow_pos 2 (by decide) _) (int_pow_nonneg 3 (by decide) _) ih hstep

private theorem int_pow_natAbs_lt_nat {a : Int} {n : Nat} (ha : 0 < a) (h : a < (n : Int)) :
    a.natAbs < n := by omega

-- ---------------------------------------------------------------------------
-- Basic word identities
-- ---------------------------------------------------------------------------

private theorem wordL_append (u v : List Bool) : wordL (u ++ v) = wordL u + wordL v := by
  simp [wordL]

private theorem wordO_append (u v : List Bool) : wordO (u ++ v) = wordO u + wordO v := by
  induction u with
  | nil => simp [wordO]
  | cons b t ih => cases b <;> simp [wordO, ih, Nat.add_right_comm]

private theorem wordB_append (u v : List Bool) :
    wordB (u ++ v) = (3 : Int) ^ (wordO v) * wordB u + (2 : Int) ^ (wordL u) * wordB v := by
  induction u with
  | nil => simp [wordB, wordL]
  | cons b t ih =>
    cases b
    · simp only [List.cons_append, wordB, wordL, List.length_cons, ih]
      rw [Int.pow_succ, Int.mul_add]
      have h1 : 2 * ((3 : Int) ^ wordO v * wordB t) = (3 : Int) ^ wordO v * (2 * wordB t) := by ac_rfl
      have h2 : 2 * ((2 : Int) ^ t.length * wordB v) = (2 : Int) ^ t.length * 2 * wordB v := by ac_rfl
      omega
    · simp only [List.cons_append, wordB, wordL, List.length_cons, wordO_append, ih]
      rw [Int.pow_add, Int.pow_succ, Int.mul_add, Int.mul_add]
      have h1 : (3 : Int) ^ wordO t * (3 : Int) ^ wordO v = (3 : Int) ^ wordO v * (3 : Int) ^ wordO t := by ac_rfl
      have h2 : 2 * ((3 : Int) ^ wordO v * wordB t) = (3 : Int) ^ wordO v * (2 * wordB t) := by ac_rfl
      have h3 : 2 * ((2 : Int) ^ t.length * wordB v) = (2 : Int) ^ t.length * 2 * wordB v := by ac_rfl
      omega

private theorem wordD_concat (L1 O1 L2 O2 : Nat) :
    wordD (L1 + L2) (O1 + O2) = (3 : Int) ^ O2 * wordD L1 O1 + (2 : Int) ^ L1 * wordD L2 O2 := by
  unfold wordD
  rw [Int.pow_add, Int.pow_add, Int.mul_sub, Int.mul_sub]
  have h1 : (3 : Int) ^ O2 * (2 : Int) ^ L1 = (2 : Int) ^ L1 * (3 : Int) ^ O2 := by ac_rfl
  have h2 : (3 : Int) ^ O2 * (3 : Int) ^ O1 = (3 : Int) ^ O1 * (3 : Int) ^ O2 := by ac_rfl
  omega

private theorem wordDOf_append (u v : List Bool) :
    wordDOf (u ++ v) = (3 : Int) ^ (wordO v) * wordDOf u + (2 : Int) ^ (wordL u) * wordDOf v := by
  simp only [wordDOf, wordL_append, wordO_append]
  exact wordD_concat (wordL u) (wordO u) (wordL v) (wordO v)

-- ---------------------------------------------------------------------------
-- Coprimality & cyclic rotation invariance
-- ---------------------------------------------------------------------------

private theorem int_coprime_two_pow (L O : Nat) (hL : 1 ≤ L) :
    Int.gcd (wordD L O) 2 = 1 := by
  unfold wordD
  have h2dvd : (2 : Int) ∣ (2 : Int) ^ L := by
    cases L with
    | zero => omega
    | succ k => exact ⟨(2 : Int) ^ k, by rw [Int.pow_succ, Int.mul_comm]⟩
  have h3odd : ∀ k : Nat, (3 : Int) ^ k % 2 = 1 := by
    intro k; induction k with
    | zero => decide
    | succ k ih => rw [Int.pow_succ]; omega
  obtain ⟨q, hq⟩ := h2dvd
  have h3 := h3odd O
  rw [Int.gcd_eq_natAbs_gcd_natAbs]
  have hd : ((2 : Int) ^ L - (3 : Int) ^ O).natAbs % 2 = 1 := by omega
  change Nat.gcd ((2 : Int) ^ L - (3 : Int) ^ O).natAbs 2 = 1
  rw [Nat.gcd_comm]
  have hle : Nat.gcd 2 ((2 : Int) ^ L - (3 : Int) ^ O).natAbs ≤ 2 :=
    Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left _ _)
  have hpos : 0 < Nat.gcd 2 ((2 : Int) ^ L - (3 : Int) ^ O).natAbs :=
    Nat.gcd_pos_of_pos_left _ (by decide)
  have hne2 : Nat.gcd 2 ((2 : Int) ^ L - (3 : Int) ^ O).natAbs ≠ 2 := by
    intro h2
    have hdvd : 2 ∣ ((2 : Int) ^ L - (3 : Int) ^ O).natAbs := h2 ▸ Nat.gcd_dvd_right _ _
    omega
  omega

private theorem int_coprime_three_pow (L O : Nat) (hO : 1 ≤ O) :
    Int.gcd (wordD L O) 3 = 1 := by
  unfold wordD
  have h3dvd : (3 : Int) ∣ (3 : Int) ^ O := by
    cases O with
    | zero => omega
    | succ k => exact ⟨(3 : Int) ^ k, by rw [Int.pow_succ, Int.mul_comm]⟩
  have h2not3 : ∀ k : Nat, (2 : Int) ^ k % 3 ≠ 0 := by
    intro k; induction k with
    | zero => decide
    | succ k ih => rw [Int.pow_succ]; omega
  obtain ⟨q, hq⟩ := h3dvd
  have h2 := h2not3 L
  rw [Int.gcd_eq_natAbs_gcd_natAbs]
  have hd : ((2 : Int) ^ L - (3 : Int) ^ O).natAbs % 3 ≠ 0 := by omega
  change Nat.gcd ((2 : Int) ^ L - (3 : Int) ^ O).natAbs 3 = 1
  rw [Nat.gcd_comm]
  have hle : Nat.gcd 3 ((2 : Int) ^ L - (3 : Int) ^ O).natAbs ∣ 3 := Nat.gcd_dvd_left _ _
  have hdl := Nat.le_of_dvd (by decide) hle
  have hpos : 0 < Nat.gcd 3 ((2 : Int) ^ L - (3 : Int) ^ O).natAbs :=
    Nat.gcd_pos_of_pos_left _ (by decide)
  have hne2 : Nat.gcd 3 ((2 : Int) ^ L - (3 : Int) ^ O).natAbs ≠ 2 := by
    intro h2e; exact absurd (h2e ▸ hle) (by decide)
  have hne3 : Nat.gcd 3 ((2 : Int) ^ L - (3 : Int) ^ O).natAbs ≠ 3 := by
    intro h3e
    have hdvd : 3 ∣ ((2 : Int) ^ L - (3 : Int) ^ O).natAbs := h3e ▸ Nat.gcd_dvd_right _ _
    omega
  omega

private theorem dvd_of_coprime_mul {d c x : Int} (hcop : Int.gcd d c = 1) (h : d ∣ c * x) :
    d ∣ x := by
  have hd : d.natAbs ∣ c.natAbs * x.natAbs := by
    rw [← Int.natAbs_mul]; exact Int.natAbs_dvd_natAbs.mpr h
  have hc : Nat.Coprime d.natAbs c.natAbs := by
    change Nat.gcd d.natAbs c.natAbs = 1
    rwa [← Int.gcd_eq_natAbs_gcd_natAbs]
  exact Int.natAbs_dvd_natAbs.mp (hc.dvd_of_dvd_mul_left hd)

private theorem dvd_of_coprime_pow_mul {d c x : Int} (hcop : Int.gcd d c = 1) :
    ∀ k : Nat, d ∣ c ^ k * x → d ∣ x
  | 0, h => by simpa using h
  | k + 1, h => by
    rw [Int.pow_succ, Int.mul_assoc] at h
    exact dvd_of_coprime_mul hcop (dvd_of_coprime_pow_mul hcop k h)

private theorem wordL_rotOne (w : List Bool) : wordL (rotOne w) = wordL w := by
  cases w with
  | nil => rfl
  | cons b t => simp [rotOne, wordL]

private theorem wordO_rotOne (w : List Bool) : wordO (rotOne w) = wordO w := by
  cases w with
  | nil => rfl
  | cons b t => cases b <;> simp [rotOne, wordO, wordO_append]

private theorem wordDOf_rotOne (w : List Bool) : wordDOf (rotOne w) = wordDOf w := by
  simp [wordDOf, wordL_rotOne, wordO_rotOne]

private theorem wordL_rotN (r : Nat) (w : List Bool) : wordL (rotN r w) = wordL w := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih => simp [rotN, ih, wordL_rotOne]

private theorem wordO_rotN (r : Nat) (w : List Bool) : wordO (rotN r w) = wordO w := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih => simp [rotN, ih, wordO_rotOne]

private theorem rotOne_div_iff (w : List Bool) (hL : 1 ≤ wordL w) (hO : 1 ≤ wordO w) :
    wordDOf w ∣ wordB (rotOne w) ↔ wordDOf w ∣ wordB w := by
  cases w with
  | nil => simp [wordL] at hL
  | cons b t =>
    have hcop2 : Int.gcd (wordDOf (b :: t)) 2 = 1 := int_coprime_two_pow _ _ hL
    have hcop3 : Int.gcd (wordDOf (b :: t)) 3 = 1 := int_coprime_three_pow _ _ hO
    cases b
    · simp only [rotOne, wordB]
      have hbt : wordB (t ++ [false]) = wordB t := by
        rw [wordB_append]; simp [wordB, wordO]
      rw [hbt]
      exact ⟨fun hd => Int.dvd_trans hd (Int.dvd_mul_left 2 (wordB t)),
             fun hd => dvd_of_coprime_mul hcop2 hd⟩
    · have hrel : 2 * wordB (rotOne (true :: t)) = 3 * wordB (true :: t) + wordDOf (true :: t) := by
        simp only [rotOne, wordB_append, wordB, wordO, wordL, List.length_cons, wordDOf, wordD]
        rw [Int.pow_succ, Int.pow_succ]
        omega
      constructor
      · intro hd
        have hsum : wordDOf (true :: t) ∣ 3 * wordB (true :: t) + wordDOf (true :: t) := by
          rw [← hrel]; exact Int.dvd_trans hd (Int.dvd_mul_left 2 _)
        have h3 : wordDOf (true :: t) ∣ 3 * wordB (true :: t) :=
          (Int.dvd_add_left (Int.dvd_refl _)).mp hsum
        exact dvd_of_coprime_mul hcop3 h3
      · intro hd
        have hsum : wordDOf (true :: t) ∣ 2 * wordB (rotOne (true :: t)) := by
          rw [hrel]
          exact Int.dvd_add (Int.dvd_trans hd (Int.dvd_mul_left 3 _)) (Int.dvd_refl _)
        exact dvd_of_coprime_mul hcop2 hsum

theorem rotN_div_iff (w : List Bool) (r : Nat) (hL : 1 ≤ wordL w) (hO : 1 ≤ wordO w) :
    wordDOf w ∣ wordB (rotN r w) ↔ wordDOf w ∣ wordB w := by
  induction r generalizing w with
  | zero => simp [rotN]
  | succ r ih =>
    simp only [rotN]
    have h1 := ih (rotOne w) (by rwa [wordL_rotOne]) (by rwa [wordO_rotOne])
    rw [wordDOf_rotOne] at h1
    exact h1.trans (rotOne_div_iff w hL hO)

private theorem rotN_add (r s : Nat) (w : List Bool) : rotN (r + s) w = rotN s (rotN r w) := by
  induction r generalizing w with
  | zero => simp [rotN]
  | succ r ih => rw [Nat.succ_add]; simp [rotN, ih]

private theorem rotN_append (u v : List Bool) : rotN (wordL u) (u ++ v) = v ++ u := by
  induction u generalizing v with
  | nil => simp [wordL, rotN]
  | cons b t ih =>
    have hlen : wordL (b :: t) = 1 + wordL t := by simp [wordL, Nat.add_comm]
    rw [hlen, rotN_add]
    simp only [rotN, rotOne, List.cons_append]
    simpa [List.append_assoc] using ih (v ++ [b])

-- ---------------------------------------------------------------------------
-- Geometric sums & repeatWord
-- ---------------------------------------------------------------------------

private theorem geoQ_mul_D (L O k : Nat) :
    geoQ L O k * wordD L O = wordD (k * L) (k * O) := by
  induction k with
  | zero => simp [geoQ, wordD]
  | succ k ih =>
    simp only [geoQ, Nat.succ_mul]
    rw [Int.add_mul, Int.mul_assoc, ih, wordD_concat]

private theorem geoQ_succ_alt (L O k : Nat) :
    geoQ L O (k + 1) = (3 : Int) ^ (k * O) + (2 : Int) ^ L * geoQ L O k := by
  induction k with
  | zero => simp [geoQ]
  | succ k ih =>
    calc geoQ L O (k + 2)
      _ = (3 : Int) ^ O * geoQ L O (k + 1) + (2 : Int) ^ ((k + 1) * L) := rfl
      _ = (3 : Int) ^ O * ((3 : Int) ^ (k * O) + (2 : Int) ^ L * geoQ L O k) +
          (2 : Int) ^ (k * L + L) := by rw [ih, Nat.succ_mul]
      _ = (3 : Int) ^ (k * O + O) +
          (2 : Int) ^ L * ((3 : Int) ^ O * geoQ L O k + (2 : Int) ^ (k * L)) := by
            rw [Int.mul_add, Int.pow_add, Int.pow_add, Int.mul_add]
            have h1 : (3 : Int) ^ O * (3 : Int) ^ (k * O) = (3 : Int) ^ (k * O) * (3 : Int) ^ O := by ac_rfl
            have h2 : (3 : Int) ^ O * ((2 : Int) ^ L * geoQ L O k) = (2 : Int) ^ L * ((3 : Int) ^ O * geoQ L O k) := by ac_rfl
            have h3 : (2 : Int) ^ (k * L) * (2 : Int) ^ L = (2 : Int) ^ L * (2 : Int) ^ (k * L) := by ac_rfl
            omega
      _ = (3 : Int) ^ ((k + 1) * O) + (2 : Int) ^ L * geoQ L O (k + 1) := by
            simp only [geoQ, Nat.succ_mul]

private theorem geoQ_pos (L O k : Nat) (hk : 1 ≤ k) : 0 < geoQ L O k := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [geoQ]
    have hp2 : 0 < (2 : Int) ^ (k * L) := int_pow_pos 2 (by decide) _
    cases k with
    | zero => simp [geoQ]
    | succ m =>
      have := Int.mul_pos (int_pow_pos 3 (by decide) O) (ih (Nat.succ_pos m))
      omega

private theorem geoQ_lt_pow3 {L O k : Nat} (hk : 1 ≤ k) (hD : wordD L O < 0) :
    geoQ L O k < (3 : Int) ^ (k * O) := by
  have hpos := geoQ_pos L O k hk
  have hmul : geoQ L O k * (-wordD L O) = (3 : Int) ^ (k * O) - (2 : Int) ^ (k * L) := by
    have := geoQ_mul_D L O k
    unfold wordD at this ⊢; rw [Int.mul_neg]; omega
  have hp2 : 0 < (2 : Int) ^ (k * L) := int_pow_pos 2 (by decide) _
  have hle := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ -wordD L O by omega) (Int.le_of_lt hpos)
  rw [Int.mul_one] at hle; omega

private theorem geoQ_lt_pow2 {L O k : Nat} (hk : 1 ≤ k) (hD : 0 < wordD L O) :
    geoQ L O k < (2 : Int) ^ (k * L) := by
  have hpos := geoQ_pos L O k hk
  have hmul : geoQ L O k * wordD L O = (2 : Int) ^ (k * L) - (3 : Int) ^ (k * O) := by
    simpa [wordD] using geoQ_mul_D L O k
  have hp3 : 0 < (3 : Int) ^ (k * O) := int_pow_pos 3 (by decide) _
  have hle := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ wordD L O by omega) (Int.le_of_lt hpos)
  rw [Int.mul_one] at hle; omega

private theorem wordL_repeat (u : List Bool) (k : Nat) : wordL (repeatWord u k) = k * wordL u := by
  induction k with
  | zero => simp [repeatWord, wordL]
  | succ k ih => simp [repeatWord, wordL_append, ih, Nat.succ_mul, Nat.add_comm]

private theorem wordO_repeat (u : List Bool) (k : Nat) : wordO (repeatWord u k) = k * wordO u := by
  induction k with
  | zero => simp [repeatWord, wordO]
  | succ k ih => simp [repeatWord, wordO_append, ih, Nat.succ_mul, Nat.add_comm]

private theorem wordDOf_repeat (u : List Bool) (k : Nat) :
    wordDOf (repeatWord u k) = geoQ (wordL u) (wordO u) k * wordDOf u := by
  simp only [wordDOf, wordL_repeat, wordO_repeat]
  exact (geoQ_mul_D (wordL u) (wordO u) k).symm

private theorem wordB_repeat (u : List Bool) (k : Nat) :
    wordB (repeatWord u k) = geoQ (wordL u) (wordO u) k * wordB u := by
  induction k with
  | zero => simp [repeatWord, geoQ, wordB]
  | succ k ih =>
    simp only [repeatWord, wordB_append, wordO_repeat, ih]
    rw [geoQ_succ_alt, Int.add_mul, Int.mul_assoc]

-- ---------------------------------------------------------------------------
-- Stern–Brocot pair invariants
-- ---------------------------------------------------------------------------

private theorem pow2_ne_pow3 {L O : Nat} (hL : 1 ≤ L) : (2 : Int) ^ L ≠ (3 : Int) ^ O := by
  intro heq
  have h2dvd : (2 : Int) ∣ (2 : Int) ^ L := by
    cases L with
    | zero => omega
    | succ k => exact ⟨(2 : Int) ^ k, by rw [Int.pow_succ, Int.mul_comm]⟩
  have h3odd : ∀ k : Nat, (3 : Int) ^ k % 2 = 1 := by
    intro k; induction k with
    | zero => decide
    | succ k ih => rw [Int.pow_succ]; omega
  obtain ⟨q, hq⟩ := h2dvd
  have h3 := h3odd O
  omega

private theorem sb_bounds {u v : List Bool} (h : SBPair u v) :
    1 ≤ wordL u ∧ 1 ≤ wordL v ∧ wordO u ≤ wordL u ∧ wordO v ≤ wordL v ∧
    1 ≤ wordO v ∧ wordDOf u ≠ 0 ∧ wordDOf v ≠ 0 := by
  induction h with
  | base => refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  | @left u v _ ih =>
    obtain ⟨hLu, hLv, hOu, hOv, hOv1, hDu, _⟩ := ih
    have hLuv : 1 ≤ wordL (u ++ v) := by rw [wordL_append]; omega
    have hOuv : wordO (u ++ v) ≤ wordL (u ++ v) := by rw [wordL_append, wordO_append]; omega
    have hOuv1 : 1 ≤ wordO (u ++ v) := by rw [wordO_append]; omega
    have hDuv : wordDOf (u ++ v) ≠ 0 := fun he =>
      pow2_ne_pow3 hLuv (Int.eq_of_sub_eq_zero he)
    exact ⟨hLu, hLuv, hOu, hOuv, hOuv1, hDu, hDuv⟩
  | @right u v _ ih =>
    obtain ⟨hLu, hLv, hOu, hOv, hOv1, _, hDv⟩ := ih
    have hLuv : 1 ≤ wordL (u ++ v) := by rw [wordL_append]; omega
    have hOuv : wordO (u ++ v) ≤ wordL (u ++ v) := by rw [wordL_append, wordO_append]; omega
    have hDuv : wordDOf (u ++ v) ≠ 0 := fun he =>
      pow2_ne_pow3 hLuv (Int.eq_of_sub_eq_zero he)
    exact ⟨hLuv, hLv, hOuv, hOv, hOv1, hDuv, hDv⟩

private theorem sb_det {u v : List Bool} (h : SBPair u v) :
    ∃ α β : Nat, wordDOf u * wordB v - wordDOf v * wordB u = (2 : Int) ^ α * (3 : Int) ^ β := by
  induction h with
  | base => exact ⟨0, 0, by decide⟩
  | @left u v _ ih =>
    obtain ⟨α, β, hd⟩ := ih
    refine ⟨α + wordL u, β, ?_⟩
    rw [wordDOf_append, wordB_append, Int.pow_add]
    have hstep : wordDOf u * ((3 : Int) ^ wordO v * wordB u + (2 : Int) ^ wordL u * wordB v) -
        ((3 : Int) ^ wordO v * wordDOf u + (2 : Int) ^ wordL u * wordDOf v) * wordB u =
        (2 : Int) ^ wordL u * (wordDOf u * wordB v - wordDOf v * wordB u) := by
      rw [Int.mul_add, Int.add_mul, Int.mul_sub]
      have h1 : wordDOf u * ((3 : Int) ^ wordO v * wordB u) = (3 : Int) ^ wordO v * wordDOf u * wordB u := by ac_rfl
      have h2 : wordDOf u * ((2 : Int) ^ wordL u * wordB v) = (2 : Int) ^ wordL u * (wordDOf u * wordB v) := by ac_rfl
      have h3 : (2 : Int) ^ wordL u * wordDOf v * wordB u = (2 : Int) ^ wordL u * (wordDOf v * wordB u) := by ac_rfl
      omega
    rw [hstep, hd]; ac_rfl
  | @right u v _ ih =>
    obtain ⟨α, β, hd⟩ := ih
    refine ⟨α, β + wordO v, ?_⟩
    rw [wordDOf_append, wordB_append, Int.pow_add]
    have hstep : ((3 : Int) ^ wordO v * wordDOf u + (2 : Int) ^ wordL u * wordDOf v) * wordB v -
        wordDOf v * ((3 : Int) ^ wordO v * wordB u + (2 : Int) ^ wordL u * wordB v) =
        (3 : Int) ^ wordO v * (wordDOf u * wordB v - wordDOf v * wordB u) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_sub]
      have h1 : (3 : Int) ^ wordO v * wordDOf u * wordB v = (3 : Int) ^ wordO v * (wordDOf u * wordB v) := by ac_rfl
      have h2 : wordDOf v * ((3 : Int) ^ wordO v * wordB u) = (3 : Int) ^ wordO v * (wordDOf v * wordB u) := by ac_rfl
      have h3 : wordDOf v * ((2 : Int) ^ wordL u * wordB v) = (2 : Int) ^ wordL u * wordDOf v * wordB v := by ac_rfl
      omega
    rw [hstep, hd]; ac_rfl

private theorem dvd_cancel_23 {L O : Nat} {d x : Int} (hL : 1 ≤ L) (hO : 1 ≤ O)
    (hd : d = wordD L O) (α β : Nat) (h : d ∣ x * ((2 : Int) ^ α * (3 : Int) ^ β)) :
    d ∣ x := by
  have hc2 : Int.gcd d 2 = 1 := hd ▸ int_coprime_two_pow L O hL
  have hc3 : Int.gcd d 3 = 1 := hd ▸ int_coprime_three_pow L O hO
  have heq : x * ((2 : Int) ^ α * (3 : Int) ^ β) = (2 : Int) ^ α * ((3 : Int) ^ β * x) := by ac_rfl
  exact dvd_of_coprime_pow_mul hc3 β (dvd_of_coprime_pow_mul hc2 α (heq ▸ h))

private theorem dvd_of_cross {d c Bu Bw x : Int} (hd : d ∣ Bw) (heq : c * Bw - d * Bu = x) :
    d ∣ x :=
  heq ▸ Int.dvd_sub (Int.dvd_trans hd (Int.dvd_mul_left c Bw)) (Int.dvd_mul_right d Bu)

private theorem dvd_of_cross_neg {d c Bu Bw x : Int} (hd : d ∣ Bw) (heq : c * Bw - d * Bu = -x) :
    d ∣ x :=
  Int.dvd_neg.mp (dvd_of_cross hd heq)

-- ---------------------------------------------------------------------------
-- Cross-determinant algebraic lemmas for m = 1 and m = 2
-- ---------------------------------------------------------------------------

private theorem one_block_cross_u (Du Dv Bu Bv : Int) (Lu Ou Lv Ov a b : Nat) :
    let q1 := geoQ Lu Ou a; let q2 := geoQ Lv Ov b
    let D := (3 : Int) ^ (b * Ov) * (q1 * Du) + (2 : Int) ^ (a * Lu) * (q2 * Dv)
    let B := (3 : Int) ^ (b * Ov) * (q1 * Bu) + (2 : Int) ^ (a * Lu) * (q2 * Bv)
    Du * B - D * Bu = (2 : Int) ^ (a * Lu) * q2 * (Du * Bv - Dv * Bu) := by
  intro q1 q2 D B; dsimp only [D, B]
  rw [Int.mul_add, Int.add_mul, Int.mul_sub]
  have h1 : Du * ((3 : Int) ^ (b * Ov) * (q1 * Bu)) = (3 : Int) ^ (b * Ov) * (q1 * Du) * Bu := by ac_rfl
  have h2 : Du * ((2 : Int) ^ (a * Lu) * (q2 * Bv)) = (2 : Int) ^ (a * Lu) * q2 * (Du * Bv) := by ac_rfl
  have h3 : (2 : Int) ^ (a * Lu) * (q2 * Dv) * Bu = (2 : Int) ^ (a * Lu) * q2 * (Dv * Bu) := by ac_rfl
  omega

private theorem one_block_cross_v (Du Dv Bu Bv : Int) (Lu Ou Lv Ov a b : Nat) :
    let q1 := geoQ Lu Ou a; let q2 := geoQ Lv Ov b
    let D := (3 : Int) ^ (b * Ov) * (q1 * Du) + (2 : Int) ^ (a * Lu) * (q2 * Dv)
    let B := (3 : Int) ^ (b * Ov) * (q1 * Bu) + (2 : Int) ^ (a * Lu) * (q2 * Bv)
    Dv * B - D * Bv = -((3 : Int) ^ (b * Ov) * q1 * (Du * Bv - Dv * Bu)) := by
  intro q1 q2 D B; dsimp only [D, B]
  rw [Int.mul_add, Int.add_mul, Int.mul_sub]
  have h1 : Dv * ((3 : Int) ^ (b * Ov) * (q1 * Bu)) = (3 : Int) ^ (b * Ov) * q1 * (Dv * Bu) := by ac_rfl
  have h2 : (3 : Int) ^ (b * Ov) * (q1 * Du) * Bv = (3 : Int) ^ (b * Ov) * q1 * (Du * Bv) := by ac_rfl
  have h3 : Dv * ((2 : Int) ^ (a * Lu) * (q2 * Bv)) = (2 : Int) ^ (a * Lu) * (q2 * Dv) * Bv := by ac_rfl
  omega

theorem sb_1circuit_duality {u v : List Bool} (h : SBPair u v) (a b : Nat) :
    let w := repeatWord u a ++ repeatWord v b
    (∃ α β : Nat,
      wordDOf u * wordB w - wordDOf w * wordB u =
        (2 : Int) ^ (a * wordL u) * geoQ (wordL v) (wordO v) b * ((2 : Int) ^ α * (3 : Int) ^ β) ∧
      wordDOf v * wordB w - wordDOf w * wordB v =
        -((3 : Int) ^ (b * wordO v) * geoQ (wordL u) (wordO u) a * ((2 : Int) ^ α * (3 : Int) ^ β))) := by
  obtain ⟨α, β, hd⟩ := sb_det h
  refine ⟨α, β, ?_, ?_⟩
  · simp only [wordDOf_append, wordB_append, wordL_repeat, wordO_repeat, wordDOf_repeat, wordB_repeat]
    rw [← hd]; exact one_block_cross_u _ _ _ _ _ _ _ _ a b
  · simp only [wordDOf_append, wordB_append, wordL_repeat, wordO_repeat, wordDOf_repeat, wordB_repeat]
    rw [← hd]; exact one_block_cross_v _ _ _ _ _ _ _ _ a b

private theorem two_circuit_cross_u (Du Dv Bu Bv : Int) (Lu Ou Lv Ov a1 b1 a2 b2 : Nat) :
    let qv1 := geoQ Lv Ov b1; let qv2 := geoQ Lv Ov b2
    let qu1 := geoQ Lu Ou a1; let qu2 := geoQ Lu Ou a2
    let D1 := (3 : Int) ^ (b1 * Ov) * (qu1 * Du) + (2 : Int) ^ (a1 * Lu) * (qv1 * Dv)
    let B1 := (3 : Int) ^ (b1 * Ov) * (qu1 * Bu) + (2 : Int) ^ (a1 * Lu) * (qv1 * Bv)
    let D2 := (3 : Int) ^ (b2 * Ov) * (qu2 * Du) + (2 : Int) ^ (a2 * Lu) * (qv2 * Dv)
    let B2 := (3 : Int) ^ (b2 * Ov) * (qu2 * Bu) + (2 : Int) ^ (a2 * Lu) * (qv2 * Bv)
    let Dw := (3 : Int) ^ (a2 * Ou + b2 * Ov) * D1 + (2 : Int) ^ (a1 * Lu + b1 * Lv) * D2
    let Bw := (3 : Int) ^ (a2 * Ou + b2 * Ov) * B1 + (2 : Int) ^ (a1 * Lu + b1 * Lv) * B2
    Du * Bw - Dw * Bu =
      ((2 : Int) ^ (a1 * Lu) * ((3 : Int) ^ (a2 * Ou + b2 * Ov) * qv1 + (2 : Int) ^ (b1 * Lv + a2 * Lu) * qv2)) *
      (Du * Bv - Dv * Bu) := by
  intro qv1 qv2 qu1 qu2 D1 B1 D2 B2 Dw Bw
  have h1 := one_block_cross_u Du Dv Bu Bv Lu Ou Lv Ov a1 b1
  have h2 := one_block_cross_u Du Dv Bu Bv Lu Ou Lv Ov a2 b2
  have hlin : Du * Bw - Dw * Bu =
      (3 : Int) ^ (a2 * Ou + b2 * Ov) * (Du * B1 - D1 * Bu) +
      (2 : Int) ^ (a1 * Lu + b1 * Lv) * (Du * B2 - D2 * Bu) := by
    dsimp only [Dw, Bw]; rw [Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_sub]
    have e1 : Du * ((3 : Int) ^ (a2 * Ou + b2 * Ov) * B1) = (3 : Int) ^ (a2 * Ou + b2 * Ov) * (Du * B1) := by ac_rfl
    have e2 : Du * ((2 : Int) ^ (a1 * Lu + b1 * Lv) * B2) = (2 : Int) ^ (a1 * Lu + b1 * Lv) * (Du * B2) := by ac_rfl
    have e3 : (3 : Int) ^ (a2 * Ou + b2 * Ov) * D1 * Bu = (3 : Int) ^ (a2 * Ou + b2 * Ov) * (D1 * Bu) := by ac_rfl
    have e4 : (2 : Int) ^ (a1 * Lu + b1 * Lv) * D2 * Bu = (2 : Int) ^ (a1 * Lu + b1 * Lv) * (D2 * Bu) := by ac_rfl
    omega
  rw [hlin, h1, h2, Int.pow_add 2 (a1 * Lu) (b1 * Lv), Int.pow_add 2 (b1 * Lv) (a2 * Lu)]
  rw [Int.mul_add ((2 : Int) ^ (a1 * Lu)), Int.add_mul]
  have t1 : (3 : Int) ^ (a2 * Ou + b2 * Ov) * ((2 : Int) ^ (a1 * Lu) * qv1 * (Du * Bv - Dv * Bu)) =
      (2 : Int) ^ (a1 * Lu) * ((3 : Int) ^ (a2 * Ou + b2 * Ov) * qv1) * (Du * Bv - Dv * Bu) := by ac_rfl
  have t2 : (2 : Int) ^ (a1 * Lu) * (2 : Int) ^ (b1 * Lv) * ((2 : Int) ^ (a2 * Lu) * qv2 * (Du * Bv - Dv * Bu)) =
      (2 : Int) ^ (a1 * Lu) * ((2 : Int) ^ (b1 * Lv) * (2 : Int) ^ (a2 * Lu) * qv2) * (Du * Bv - Dv * Bu) := by ac_rfl
  rw [t1, t2]

private theorem two_circuit_cross_v (Du Dv Bu Bv : Int) (Lu Ou Lv Ov a1 b1 a2 b2 : Nat) :
    let qv1 := geoQ Lv Ov b1; let qv2 := geoQ Lv Ov b2
    let qu1 := geoQ Lu Ou a1; let qu2 := geoQ Lu Ou a2
    let D1 := (3 : Int) ^ (b1 * Ov) * (qu1 * Du) + (2 : Int) ^ (a1 * Lu) * (qv1 * Dv)
    let B1 := (3 : Int) ^ (b1 * Ov) * (qu1 * Bu) + (2 : Int) ^ (a1 * Lu) * (qv1 * Bv)
    let D2 := (3 : Int) ^ (b2 * Ov) * (qu2 * Du) + (2 : Int) ^ (a2 * Lu) * (qv2 * Dv)
    let B2 := (3 : Int) ^ (b2 * Ov) * (qu2 * Bu) + (2 : Int) ^ (a2 * Lu) * (qv2 * Bv)
    let Dw := (3 : Int) ^ (a2 * Ou + b2 * Ov) * D1 + (2 : Int) ^ (a1 * Lu + b1 * Lv) * D2
    let Bw := (3 : Int) ^ (a2 * Ou + b2 * Ov) * B1 + (2 : Int) ^ (a1 * Lu + b1 * Lv) * B2
    Dv * Bw - Dw * Bv =
      -(((3 : Int) ^ (b2 * Ov) * ((3 : Int) ^ (b1 * Ov + a2 * Ou) * qu1 + (2 : Int) ^ (a1 * Lu + b1 * Lv) * qu2)) *
      (Du * Bv - Dv * Bu)) := by
  intro qv1 qv2 qu1 qu2 D1 B1 D2 B2 Dw Bw
  have h1 := one_block_cross_v Du Dv Bu Bv Lu Ou Lv Ov a1 b1
  have h2 := one_block_cross_v Du Dv Bu Bv Lu Ou Lv Ov a2 b2
  have hlin : Dv * Bw - Dw * Bv =
      (3 : Int) ^ (a2 * Ou + b2 * Ov) * (Dv * B1 - D1 * Bv) +
      (2 : Int) ^ (a1 * Lu + b1 * Lv) * (Dv * B2 - D2 * Bv) := by
    dsimp only [Dw, Bw]; rw [Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_sub]
    have e1 : Dv * ((3 : Int) ^ (a2 * Ou + b2 * Ov) * B1) = (3 : Int) ^ (a2 * Ou + b2 * Ov) * (Dv * B1) := by ac_rfl
    have e2 : Dv * ((2 : Int) ^ (a1 * Lu + b1 * Lv) * B2) = (2 : Int) ^ (a1 * Lu + b1 * Lv) * (Dv * B2) := by ac_rfl
    have e3 : (3 : Int) ^ (a2 * Ou + b2 * Ov) * D1 * Bv = (3 : Int) ^ (a2 * Ou + b2 * Ov) * (D1 * Bv) := by ac_rfl
    have e4 : (2 : Int) ^ (a1 * Lu + b1 * Lv) * D2 * Bv = (2 : Int) ^ (a1 * Lu + b1 * Lv) * (D2 * Bv) := by ac_rfl
    omega
  rw [hlin, h1, h2, Int.mul_neg, Int.mul_neg, Int.mul_add ((3 : Int) ^ (b2 * Ov)), Int.add_mul]
  have hp1 : (3 : Int) ^ (a2 * Ou + b2 * Ov) * (3 : Int) ^ (b1 * Ov) =
      (3 : Int) ^ (b2 * Ov) * (3 : Int) ^ (b1 * Ov + a2 * Ou) := by
    rw [Int.pow_add, Int.pow_add]; ac_rfl
  have t1 : (3 : Int) ^ (a2 * Ou + b2 * Ov) * ((3 : Int) ^ (b1 * Ov) * qu1 * (Du * Bv - Dv * Bu)) =
      (3 : Int) ^ (b2 * Ov) * ((3 : Int) ^ (b1 * Ov + a2 * Ou) * qu1) * (Du * Bv - Dv * Bu) := by
    have : (3 : Int) ^ (a2 * Ou + b2 * Ov) * ((3 : Int) ^ (b1 * Ov) * qu1 * (Du * Bv - Dv * Bu)) =
        ((3 : Int) ^ (a2 * Ou + b2 * Ov) * (3 : Int) ^ (b1 * Ov)) * qu1 * (Du * Bv - Dv * Bu) := by ac_rfl
    rw [this, hp1]; ac_rfl
  have t2 : (2 : Int) ^ (a1 * Lu + b1 * Lv) * ((3 : Int) ^ (b2 * Ov) * qu2 * (Du * Bv - Dv * Bu)) =
      (3 : Int) ^ (b2 * Ov) * ((2 : Int) ^ (a1 * Lu + b1 * Lv) * qu2) * (Du * Bv - Dv * Bu) := by ac_rfl
  rw [t1, t2]
  omega

theorem sb_2circuit_duality {u v : List Bool} (h : SBPair u v) (a1 b1 a2 b2 : Nat) :
    let w := repeatWord u a1 ++ repeatWord v b1 ++ repeatWord u a2 ++ repeatWord v b2
    let Lu := wordL u; let Ou := wordO u; let Lv := wordL v; let Ov := wordO v
    let qv1 := geoQ Lv Ov b1; let qv2 := geoQ Lv Ov b2
    let qu1 := geoQ Lu Ou a1; let qu2 := geoQ Lu Ou a2
    (∃ α β : Nat,
      wordDOf u * wordB w - wordDOf w * wordB u =
        ((2 : Int) ^ (a1 * Lu) * ((3 : Int) ^ (a2 * Ou + b2 * Ov) * qv1 + (2 : Int) ^ (b1 * Lv + a2 * Lu) * qv2)) *
          ((2 : Int) ^ α * (3 : Int) ^ β) ∧
      wordDOf v * wordB w - wordDOf w * wordB v =
        -(((3 : Int) ^ (b2 * Ov) * ((3 : Int) ^ (b1 * Ov + a2 * Ou) * qu1 + (2 : Int) ^ (a1 * Lu + b1 * Lv) * qu2)) *
          ((2 : Int) ^ α * (3 : Int) ^ β))) := by
  obtain ⟨α, β, hd⟩ := sb_det h
  have hEq : repeatWord u a1 ++ repeatWord v b1 ++ repeatWord u a2 ++ repeatWord v b2 =
      (repeatWord u a1 ++ repeatWord v b1) ++ (repeatWord u a2 ++ repeatWord v b2) := by
    simp [List.append_assoc]
  refine ⟨α, β, ?_, ?_⟩
  · rw [hEq]; simp only [wordDOf_append, wordB_append, wordL_append, wordO_append,
               wordL_repeat, wordO_repeat, wordDOf_repeat, wordB_repeat]
    rw [← hd]; exact two_circuit_cross_u _ _ _ _ _ _ _ _ a1 b1 a2 b2
  · rw [hEq]; simp only [wordDOf_append, wordB_append, wordL_append, wordO_append,
               wordL_repeat, wordO_repeat, wordDOf_repeat, wordB_repeat]
    rw [← hd]; exact two_circuit_cross_v _ _ _ _ _ _ _ _ a1 b1 a2 b2

-- ---------------------------------------------------------------------------
-- Same-sign unconditional impossibility (zero Baker needed!)
-- ---------------------------------------------------------------------------

theorem sb_same_sign_no_cycle {u v : List Bool} (h : SBPair u v)
    (a1 b1 a2 b2 r : Nat) (ha1 : 1 ≤ a1) (hb1 : 1 ≤ b1) (ha2 : 1 ≤ a2) (hb2 : 1 ≤ b2)
    (hsign : (0 < wordDOf u ∧ 0 < wordDOf v) ∨ (wordDOf u < 0 ∧ wordDOf v < 0)) :
    ¬ (wordDOf (repeatWord u a1 ++ repeatWord v b1 ++ repeatWord u a2 ++ repeatWord v b2) ∣
       wordB (rotN r (repeatWord u a1 ++ repeatWord v b1 ++ repeatWord u a2 ++ repeatWord v b2))) := by
  intro hcyc
  obtain ⟨_, hLv, _, _, hOv1, _, _⟩ := sb_bounds h
  let w := repeatWord u a1 ++ repeatWord v b1 ++ repeatWord u a2 ++ repeatWord v b2
  have hLw : wordL w = (a1 + a2) * wordL u + (b1 + b2) * wordL v := by
    simp [w, wordL_append, wordL_repeat, Nat.add_mul]; omega
  have hOw : wordO w = (a1 + a2) * wordO u + (b1 + b2) * wordO v := by
    simp [w, wordO_append, wordO_repeat, Nat.add_mul]; omega
  have hLpos : 1 ≤ wordL w := by rw [hLw]; have := Nat.mul_le_mul (by omega : 1 ≤ b1 + b2) hLv; omega
  have hOpos : 1 ≤ wordO w := by rw [hOw]; have := Nat.mul_le_mul (by omega : 1 ≤ b1 + b2) hOv1; omega
  have hdvd : wordDOf w ∣ wordB w := (rotN_div_iff w r hLpos hOpos).mp hcyc
  obtain ⟨α, β, hdu, hdv⟩ := sb_2circuit_duality h a1 b1 a2 b2
  have hqv1 : 0 < geoQ (wordL v) (wordO v) b1 := geoQ_pos _ _ b1 hb1
  have hqv2 : 0 < geoQ (wordL v) (wordO v) b2 := geoQ_pos _ _ b2 hb2
  have hqu1 : 0 < geoQ (wordL u) (wordO u) a1 := geoQ_pos _ _ a1 ha1
  have hqu2 : 0 < geoQ (wordL u) (wordO u) a2 := geoQ_pos _ _ a2 ha2
  have hDw_eq : wordDOf w =
      (3 : Int) ^ ((b1 + b2) * wordO v) * wordD ((a1 + a2) * wordL u) ((a1 + a2) * wordO u) +
      (2 : Int) ^ ((a1 + a2) * wordL u) * wordD ((b1 + b2) * wordL v) ((b1 + b2) * wordO v) := by
    simp only [wordDOf, hLw, hOw]; exact wordD_concat _ _ _ _
  rcases hsign with ⟨hDuP, hDvP⟩ | ⟨hDuN, hDvN⟩
  · let SV := (3 : Int) ^ (a2 * wordO u + b2 * wordO v) * geoQ (wordL v) (wordO v) b1 +
              (2 : Int) ^ (b1 * wordL v + a2 * wordL u) * geoQ (wordL v) (wordO v) b2
    have hSV_dvd : wordDOf w ∣ SV :=
      dvd_of_coprime_pow_mul (int_coprime_two_pow _ _ hLpos) (a1 * wordL u)
        (dvd_cancel_23 hLpos hOpos rfl α β (dvd_of_cross hdvd hdu))
    have hSV_pos : 0 < SV := by
      have p1 := Int.mul_pos (int_pow_pos 3 (by decide) (a2 * wordO u + b2 * wordO v)) hqv1
      have p2 := Int.mul_pos (int_pow_pos 2 (by decide) (b1 * wordL v + a2 * wordL u)) hqv2
      dsimp only [SV]; omega
    have hDu_lt : (3 : Int) ^ (a2 * wordO u) < (2 : Int) ^ (a2 * wordL u) := by
      have h1 := Int.mul_pos hqu2 hDuP
      have h2 := geoQ_mul_D (wordL u) (wordO u) a2
      simp only [wordDOf, wordD] at h1 h2; omega
    have hDuA_pos : 0 < wordD ((a1 + a2) * wordL u) ((a1 + a2) * wordO u) := by
      rw [← geoQ_mul_D]; exact Int.mul_pos (geoQ_pos _ _ (a1 + a2) (by omega)) hDuP
    have hDvB_eq : wordD ((b1 + b2) * wordL v) ((b1 + b2) * wordO v) =
        ((3 : Int) ^ (b2 * wordO v) * geoQ (wordL v) (wordO v) b1 +
         (2 : Int) ^ (b1 * wordL v) * geoQ (wordL v) (wordO v) b2) * wordDOf v := by
      rw [Nat.add_mul, Nat.add_mul, wordD_concat, ← geoQ_mul_D, ← geoQ_mul_D,
          Int.add_mul, Int.mul_assoc, Int.mul_assoc]; rfl
    have hSinner_pos : 0 < (3 : Int) ^ (b2 * wordO v) * geoQ (wordL v) (wordO v) b1 +
        (2 : Int) ^ (b1 * wordL v) * geoQ (wordL v) (wordO v) b2 := by
      have p1 := Int.mul_pos (int_pow_pos 3 (by decide) (b2 * wordO v)) hqv1
      have p2 := Int.mul_pos (int_pow_pos 2 (by decide) (b1 * wordL v)) hqv2; omega
    have hSV_lt_1 : SV < (2 : Int) ^ (a2 * wordL u) *
        ((3 : Int) ^ (b2 * wordO v) * geoQ (wordL v) (wordO v) b1 +
         (2 : Int) ^ (b1 * wordL v) * geoQ (wordL v) (wordO v) b2) := by
      dsimp only [SV]; rw [Int.pow_add 3, Int.pow_add 2, Int.mul_add]
      have t1 : (3 : Int) ^ (a2 * wordO u) * (3 : Int) ^ (b2 * wordO v) * geoQ (wordL v) (wordO v) b1 <
          (2 : Int) ^ (a2 * wordL u) * ((3 : Int) ^ (b2 * wordO v) * geoQ (wordL v) (wordO v) b1) := by
        rw [Int.mul_assoc]
        exact Int.mul_lt_mul_of_pos_right hDu_lt (Int.mul_pos (int_pow_pos 3 (by decide) _) hqv1)
      have t2 : (2 : Int) ^ (b1 * wordL v) * (2 : Int) ^ (a2 * wordL u) * geoQ (wordL v) (wordO v) b2 =
          (2 : Int) ^ (a2 * wordL u) * ((2 : Int) ^ (b1 * wordL v) * geoQ (wordL v) (wordO v) b2) := by ac_rfl
      omega
    have hSinner_le : (3 : Int) ^ (b2 * wordO v) * geoQ (wordL v) (wordO v) b1 +
        (2 : Int) ^ (b1 * wordL v) * geoQ (wordL v) (wordO v) b2 ≤
        wordD ((b1 + b2) * wordL v) ((b1 + b2) * wordO v) := by
      rw [hDvB_eq]
      have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ wordDOf v by omega) (Int.le_of_lt hSinner_pos)
      rw [Int.mul_one] at this; exact this
    have hmid := int_mul_le_mul_nonneg (int_pow_nonneg 2 (by decide) _) (Int.le_of_lt hSinner_pos)
      (int_pow_le_pow_right (by decide) (Nat.mul_le_mul_right (wordL u) (by omega : a2 ≤ a1 + a2)))
      hSinner_le
    have p1 := Int.mul_pos (int_pow_pos 3 (by decide) ((b1 + b2) * wordO v)) hDuA_pos
    have hlt_Dw : SV < wordDOf w := by omega
    have hle := int_le_of_dvd_pos hSV_pos hSV_dvd
    omega
  · let SU := (3 : Int) ^ (b1 * wordO v + a2 * wordO u) * geoQ (wordL u) (wordO u) a1 +
              (2 : Int) ^ (a1 * wordL u + b1 * wordL v) * geoQ (wordL u) (wordO u) a2
    have hSU_dvd : wordDOf w ∣ SU :=
      dvd_of_coprime_pow_mul (int_coprime_three_pow _ _ hOpos) (b2 * wordO v)
        (dvd_cancel_23 hLpos hOpos rfl α β (dvd_of_cross_neg hdvd hdv))
    have hSU_pos : 0 < SU := by
      have p1 := Int.mul_pos (int_pow_pos 3 (by decide) (b1 * wordO v + a2 * wordO u)) hqu1
      have p2 := Int.mul_pos (int_pow_pos 2 (by decide) (a1 * wordL u + b1 * wordL v)) hqu2
      dsimp only [SU]; omega
    have hDv_lt : (2 : Int) ^ (b1 * wordL v) < (3 : Int) ^ (b1 * wordO v) := by
      have h1 := Int.mul_neg_of_pos_of_neg hqv1 hDvN
      have h2 := geoQ_mul_D (wordL v) (wordO v) b1
      simp only [wordDOf, wordD] at h1 h2; omega
    have hDvB_neg : wordD ((b1 + b2) * wordL v) ((b1 + b2) * wordO v) < 0 := by
      rw [← geoQ_mul_D]; exact Int.mul_neg_of_pos_of_neg (geoQ_pos _ _ (b1 + b2) (by omega)) hDvN
    have hDuA_eq : -wordD ((a1 + a2) * wordL u) ((a1 + a2) * wordO u) =
        ((3 : Int) ^ (a2 * wordO u) * geoQ (wordL u) (wordO u) a1 +
         (2 : Int) ^ (a1 * wordL u) * geoQ (wordL u) (wordO u) a2) * (-wordDOf u) := by
      rw [Nat.add_mul, Nat.add_mul, wordD_concat, ← geoQ_mul_D, ← geoQ_mul_D,
          Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_neg, Int.mul_neg]
      change -((3 : Int) ^ (a2 * wordO u) * (geoQ (wordL u) (wordO u) a1 * wordDOf u) +
               (2 : Int) ^ (a1 * wordL u) * (geoQ (wordL u) (wordO u) a2 * wordDOf u)) = _
      rw [Int.mul_neg, Int.mul_neg]; omega
    have hSinner_pos : 0 < (3 : Int) ^ (a2 * wordO u) * geoQ (wordL u) (wordO u) a1 +
        (2 : Int) ^ (a1 * wordL u) * geoQ (wordL u) (wordO u) a2 := by
      have p1 := Int.mul_pos (int_pow_pos 3 (by decide) (a2 * wordO u)) hqu1
      have p2 := Int.mul_pos (int_pow_pos 2 (by decide) (a1 * wordL u)) hqu2; omega
    have hSU_lt_1 : SU < (3 : Int) ^ (b1 * wordO v) *
        ((3 : Int) ^ (a2 * wordO u) * geoQ (wordL u) (wordO u) a1 +
         (2 : Int) ^ (a1 * wordL u) * geoQ (wordL u) (wordO u) a2) := by
      dsimp only [SU]; rw [Int.pow_add 3, Int.pow_add 2, Int.mul_add]
      have t1 : (3 : Int) ^ (b1 * wordO v) * (3 : Int) ^ (a2 * wordO u) * geoQ (wordL u) (wordO u) a1 =
          (3 : Int) ^ (b1 * wordO v) * ((3 : Int) ^ (a2 * wordO u) * geoQ (wordL u) (wordO u) a1) := by ac_rfl
      have t2 : (2 : Int) ^ (a1 * wordL u) * (2 : Int) ^ (b1 * wordL v) * geoQ (wordL u) (wordO u) a2 <
          (3 : Int) ^ (b1 * wordO v) * ((2 : Int) ^ (a1 * wordL u) * geoQ (wordL u) (wordO u) a2) := by
        have hc : (2 : Int) ^ (a1 * wordL u) * (2 : Int) ^ (b1 * wordL v) * geoQ (wordL u) (wordO u) a2 =
            (2 : Int) ^ (b1 * wordL v) * ((2 : Int) ^ (a1 * wordL u) * geoQ (wordL u) (wordO u) a2) := by ac_rfl
        rw [hc]
        exact Int.mul_lt_mul_of_pos_right hDv_lt (Int.mul_pos (int_pow_pos 2 (by decide) _) hqu2)
      omega
    have hSinner_le : (3 : Int) ^ (a2 * wordO u) * geoQ (wordL u) (wordO u) a1 +
        (2 : Int) ^ (a1 * wordL u) * geoQ (wordL u) (wordO u) a2 ≤
        -wordD ((a1 + a2) * wordL u) ((a1 + a2) * wordO u) := by
      rw [hDuA_eq]
      have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ -wordDOf u by omega) (Int.le_of_lt hSinner_pos)
      rw [Int.mul_one] at this; exact this
    have hmid := int_mul_le_mul_nonneg (int_pow_nonneg 3 (by decide) _) (Int.le_of_lt hSinner_pos)
      (int_pow_le_pow_right (by decide) (Nat.mul_le_mul_right (wordO v) (by omega : b1 ≤ b1 + b2)))
      hSinner_le
    have p2 := Int.mul_pos (int_pow_pos 2 (by decide) ((a1 + a2) * wordL u)) (show 0 < -wordD ((b1 + b2) * wordL v) ((b1 + b2) * wordO v) by omega)
    rw [Int.mul_neg] at hmid p2
    have hlt_Dw : SU < -wordDOf w := by omega
    have hle := int_le_of_dvd_pos hSU_pos hSU_dvd
    omega

-- ---------------------------------------------------------------------------
-- Theorem B: Universal Exponential Obstruction for Stern–Brocot 1-Circuits
-- ---------------------------------------------------------------------------

theorem sb_1circuit_exp_bound {u v : List Bool} (h : SBPair u v)
    (a b r : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcyc : wordDOf (repeatWord u a ++ repeatWord v b) ∣ wordB (rotN r (repeatWord u a ++ repeatWord v b))) :
    let w := repeatWord u a ++ repeatWord v b
    (2 : Int) ^ (wordO w) * (wordDOf w) ^ 2 < (2 : Int) ^ (wordL w) * (3 : Int) ^ (wordO w) := by
  intro w
  obtain ⟨hLu, hLv, hOu, hOv, hOv1, hDu, hDv⟩ := sb_bounds h
  have hLw : wordL w = a * wordL u + b * wordL v := by simp [w, wordL_append, wordL_repeat]
  have hOw : wordO w = a * wordO u + b * wordO v := by simp [w, wordO_append, wordO_repeat]
  have hLpos : 1 ≤ wordL w := by rw [hLw]; have := Nat.mul_le_mul ha hLu; omega
  have hOpos : 1 ≤ wordO w := by rw [hOw]; have := Nat.mul_le_mul hb hOv1; omega
  have hdvd : wordDOf w ∣ wordB w := (rotN_div_iff w r hLpos hOpos).mp hcyc
  obtain ⟨α, β, hdu, hdv⟩ := sb_1circuit_duality h a b
  have hq1_pos : 0 < geoQ (wordL u) (wordO u) a := geoQ_pos _ _ a ha
  have hq2_pos : 0 < geoQ (wordL v) (wordO v) b := geoQ_pos _ _ b hb
  have hq2_dvd : wordDOf w ∣ geoQ (wordL v) (wordO v) b :=
    dvd_of_coprime_pow_mul (int_coprime_two_pow _ _ hLpos) (a * wordL u)
      (dvd_cancel_23 hLpos hOpos rfl α β (dvd_of_cross hdvd hdu))
  have hq1_dvd : wordDOf w ∣ geoQ (wordL u) (wordO u) a :=
    dvd_of_coprime_pow_mul (int_coprime_three_pow _ _ hOpos) (b * wordO v)
      (dvd_cancel_23 hLpos hOpos rfl α β (dvd_of_cross_neg hdvd hdv))
  have hDsq : (wordDOf w) ^ 2 ≤ geoQ (wordL u) (wordO u) a * geoQ (wordL v) (wordO v) b := by
    have hnat := Nat.mul_le_mul (int_le_of_dvd_pos hq1_pos hq1_dvd) (int_le_of_dvd_pos hq2_pos hq2_dvd)
    have hcast : (((wordDOf w).natAbs * (wordDOf w).natAbs : Nat) : Int) ≤
        ((geoQ (wordL u) (wordO u) a).natAbs * (geoQ (wordL v) (wordO v) b).natAbs : Nat) :=
      Int.ofNat_le.mpr hnat
    have hl : (((wordDOf w).natAbs * (wordDOf w).natAbs : Nat) : Int) = (wordDOf w) ^ 2 := by
      rw [← Int.natAbs_mul, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
      refine Int.natAbs_of_nonneg ?_
      rcases Int.le_total 0 (wordDOf w) with h0 | h0
      · exact Int.mul_nonneg h0 h0
      · have hn := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h0) (Int.neg_nonneg_of_nonpos h0)
        rwa [Int.neg_mul_neg] at hn
    have hr : (((geoQ (wordL u) (wordO u) a).natAbs * (geoQ (wordL v) (wordO v) b).natAbs : Nat) : Int) =
        geoQ (wordL u) (wordO u) a * geoQ (wordL v) (wordO v) b := by
      rw [← Int.natAbs_mul]
      exact Int.natAbs_of_nonneg (Int.mul_nonneg (Int.le_of_lt hq1_pos) (Int.le_of_lt hq2_pos))
    omega
  have hDw_eq : wordDOf w =
      (3 : Int) ^ (b * wordO v) * (geoQ (wordL u) (wordO u) a * wordDOf u) +
      (2 : Int) ^ (a * wordL u) * (geoQ (wordL v) (wordO v) b * wordDOf v) := by
    simp only [w, wordDOf_append, wordL_repeat, wordO_repeat, wordDOf_repeat]
  by_cases huP : 0 < wordDOf u
  · by_cases hvP : 0 < wordDOf v
    · exfalso
      have p1 := Int.mul_pos (int_pow_pos 3 (by decide) (b * wordO v)) (Int.mul_pos hq1_pos huP)
      have t1 := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ wordDOf v by omega) (Int.le_of_lt hq2_pos)
      rw [Int.mul_one] at t1
      have h2ge1 : (1 : Int) ≤ (2 : Int) ^ (a * wordL u) := by
        have := int_pow_pos 2 (by decide) (a * wordL u); omega
      have t2 := Int.mul_le_mul_of_nonneg_right h2ge1 (Int.le_of_lt (Int.mul_pos hq2_pos hvP))
      rw [Int.one_mul] at t2
      have hle := int_le_of_dvd_pos hq2_pos hq2_dvd; omega
    · have hvN : wordDOf v < 0 := by omega
      have hprod := int_mul_lt_mul_pos (int_pow_pos 2 (by decide) (a * wordL u)) (Int.le_of_lt hq2_pos)
        (geoQ_lt_pow2 ha huP) (geoQ_lt_pow3 hb hvN)
      have haux : (2 : Int) ^ wordO w ≤ (3 : Int) ^ (a * wordO u) * (2 : Int) ^ (b * wordL v) := by
        rw [hOw, Int.pow_add]
        exact int_mul_le_mul_nonneg (int_pow_nonneg 2 (by decide) _) (int_pow_nonneg 2 (by decide) _)
          (int_pow_le_of_le (by decide) (by decide) _)
          (int_pow_le_pow_right (by decide) (Nat.mul_le_mul_left b hOv))
      calc (2 : Int) ^ wordO w * (wordDOf w) ^ 2
        _ ≤ (2 : Int) ^ wordO w * (geoQ (wordL u) (wordO u) a * geoQ (wordL v) (wordO v) b) :=
            Int.mul_le_mul_of_nonneg_left hDsq (int_pow_nonneg 2 (by decide) _)
        _ < (2 : Int) ^ wordO w * ((2 : Int) ^ (a * wordL u) * (3 : Int) ^ (b * wordO v)) :=
            Int.mul_lt_mul_of_pos_left hprod (int_pow_pos 2 (by decide) _)
        _ ≤ ((3 : Int) ^ (a * wordO u) * (2 : Int) ^ (b * wordL v)) * ((2 : Int) ^ (a * wordL u) * (3 : Int) ^ (b * wordO v)) :=
            Int.mul_le_mul_of_nonneg_right haux (Int.le_of_lt (Int.mul_pos (int_pow_pos 2 (by decide) _) (int_pow_pos 3 (by decide) _)))
        _ = (2 : Int) ^ wordL w * (3 : Int) ^ wordO w := by rw [hLw, hOw, Int.pow_add, Int.pow_add]; ac_rfl
  · have huN : wordDOf u < 0 := by omega
    by_cases hvP : 0 < wordDOf v
    · have hprod := int_mul_lt_mul_pos (int_pow_pos 3 (by decide) (a * wordO u)) (Int.le_of_lt hq2_pos)
        (geoQ_lt_pow3 ha huN) (geoQ_lt_pow2 hb hvP)
      have haux : (2 : Int) ^ wordO w ≤ (2 : Int) ^ (a * wordL u) * (3 : Int) ^ (b * wordO v) := by
        rw [hOw, Int.pow_add]
        exact int_mul_le_mul_nonneg (int_pow_nonneg 2 (by decide) _) (int_pow_nonneg 2 (by decide) _)
          (int_pow_le_pow_right (by decide) (Nat.mul_le_mul_left a hOu))
          (int_pow_le_of_le (by decide) (by decide) _)
      calc (2 : Int) ^ wordO w * (wordDOf w) ^ 2
        _ ≤ (2 : Int) ^ wordO w * (geoQ (wordL u) (wordO u) a * geoQ (wordL v) (wordO v) b) :=
            Int.mul_le_mul_of_nonneg_left hDsq (int_pow_nonneg 2 (by decide) _)
        _ < (2 : Int) ^ wordO w * ((3 : Int) ^ (a * wordO u) * (2 : Int) ^ (b * wordL v)) :=
            Int.mul_lt_mul_of_pos_left hprod (int_pow_pos 2 (by decide) _)
        _ ≤ ((2 : Int) ^ (a * wordL u) * (3 : Int) ^ (b * wordO v)) * ((3 : Int) ^ (a * wordO u) * (2 : Int) ^ (b * wordL v)) :=
            Int.mul_le_mul_of_nonneg_right haux (Int.le_of_lt (Int.mul_pos (int_pow_pos 3 (by decide) _) (int_pow_pos 2 (by decide) _)))
        _ = (2 : Int) ^ wordL w * (3 : Int) ^ wordO w := by rw [hLw, hOw, Int.pow_add, Int.pow_add]; ac_rfl
    · exfalso
      have hvN : wordDOf v < 0 := by omega
      have n2 := Int.mul_neg_of_pos_of_neg (int_pow_pos 2 (by decide) (a * wordL u)) (Int.mul_neg_of_pos_of_neg hq2_pos hvN)
      have t1 := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ -wordDOf u by omega) (Int.le_of_lt hq1_pos)
      rw [Int.mul_one] at t1
      have h3ge1 : (1 : Int) ≤ (3 : Int) ^ (b * wordO v) := by
        have := int_pow_pos 3 (by decide) (b * wordO v); omega
      have t2 := Int.mul_le_mul_of_nonneg_right h3ge1 (Int.le_of_lt (Int.mul_pos hq1_pos (show 0 < -wordDOf u by omega)))
      rw [Int.one_mul, Int.mul_neg, Int.mul_neg] at t2
      rw [Int.mul_neg] at t1
      have hle := int_le_of_dvd_pos hq1_pos hq1_dvd; omega

-- ---------------------------------------------------------------------------
-- Theorem C: Universal Exponential Obstruction for Stern–Brocot 2-Circuits
-- ---------------------------------------------------------------------------

private theorem opp_2circuit_SV_sq {Lx Ox Ly Oy a1 b1 a2 b2 : Nat}
    (hLx : Ox ≤ Lx) (_ha1 : 1 ≤ a1) (hb1 : 1 ≤ b1) (_ha2 : 1 ≤ a2) (hb2 : 1 ≤ b2)
    (ha_ge : a2 ≤ a1) (hDy : 0 < wordD Ly Oy) :
    let qy1 := geoQ Ly Oy b1; let qy2 := geoQ Ly Oy b2
    let L := (a1 + a2) * Lx + (b1 + b2) * Ly
    let SV := (3 : Int) ^ (a2 * Ox + b2 * Oy) * qy1 + (2 : Int) ^ (b1 * Ly + a2 * Lx) * qy2
    0 < SV ∧ SV.natAbs ^ 2 * 4 ^ ((a1 + a2) * Ox) < 4 * (2 ^ L) ^ 2 * 3 ^ ((a1 + a2) * Ox) := by
  intro qy1 qy2 L SV
  have hqy1_p : 0 < qy1 := geoQ_pos Ly Oy b1 hb1
  have hqy2_p : 0 < qy2 := geoQ_pos Ly Oy b2 hb2
  have hSV_p : 0 < SV := by
    have p1 := Int.mul_pos (int_pow_pos 3 (by decide) (a2 * Ox + b2 * Oy)) hqy1_p
    have p2 := Int.mul_pos (int_pow_pos 2 (by decide) (b1 * Ly + a2 * Lx)) hqy2_p
    dsimp only [SV]; omega
  refine ⟨hSV_p, ?_⟩
  have hstep : (3 : Int) ^ Oy < (2 : Int) ^ Ly := by unfold wordD at hDy; omega
  have h3_lt_2 : (3 : Int) ^ (b2 * Oy) < (2 : Int) ^ (b2 * Ly) := nat_pow3_lt_pow2_mul hstep b2 hb2
  have ht1 : (3 : Int) ^ (a2 * Ox + b2 * Oy) * qy1 < (3 : Int) ^ (a2 * Ox) * (2 : Int) ^ ((b1 + b2) * Ly) := by
    rw [Int.pow_add 3, Nat.add_mul, Int.pow_add 2, Int.mul_assoc]
    have hm := int_mul_lt_mul_pos (int_pow_pos 2 (by decide) (b2 * Ly)) (Int.le_of_lt hqy1_p) h3_lt_2 (geoQ_lt_pow2 hb1 hDy)
    rw [Int.mul_comm ((2 : Int) ^ (b2 * Ly)) ((2 : Int) ^ (b1 * Ly))] at hm
    exact Int.mul_lt_mul_of_pos_left hm (int_pow_pos 3 (by decide) _)
  have ht2 : (2 : Int) ^ (b1 * Ly + a2 * Lx) * qy2 < (2 : Int) ^ (a2 * Lx) * (2 : Int) ^ ((b1 + b2) * Ly) := by
    rw [Int.pow_add 2 (b1 * Ly), Nat.add_mul, Int.pow_add 2]
    have heq : (2 : Int) ^ (b1 * Ly) * (2 : Int) ^ (a2 * Lx) * qy2 =
        (2 : Int) ^ (a2 * Lx) * ((2 : Int) ^ (b1 * Ly) * qy2) := by ac_rfl
    rw [heq]
    exact Int.mul_lt_mul_of_pos_left (Int.mul_lt_mul_of_pos_left (geoQ_lt_pow2 hb2 hDy) (int_pow_pos 2 (by decide) _))
      (int_pow_pos 2 (by decide) _)
  have hSV_lin : SV.natAbs * 4 ^ (a1 * Ox) < 2 * 2 ^ L * 3 ^ (a1 * Ox) := by
    have hp1 := Int.mul_pos (int_pow_pos 3 (by decide) (a2 * Ox + b2 * Oy)) hqy1_p
    have hp2 := Int.mul_pos (int_pow_pos 2 (by decide) (b1 * Ly + a2 * Lx)) hqy2_p
    have ht1_n : ((3 : Int) ^ (a2 * Ox + b2 * Oy) * qy1).natAbs < 3 ^ (a2 * Ox) * 2 ^ ((b1 + b2) * Ly) := by
      have : ((3 : Int) ^ (a2 * Ox + b2 * Oy) * qy1) < ((3 ^ (a2 * Ox) * 2 ^ ((b1 + b2) * Ly) : Nat) : Int) := by
        simpa [Int.natCast_mul] using ht1
      exact int_pow_natAbs_lt_nat hp1 this
    have ht2_n : ((2 : Int) ^ (b1 * Ly + a2 * Lx) * qy2).natAbs < 2 ^ (a2 * Lx) * 2 ^ ((b1 + b2) * Ly) := by
      have : ((2 : Int) ^ (b1 * Ly + a2 * Lx) * qy2) < ((2 ^ (a2 * Lx) * 2 ^ ((b1 + b2) * Ly) : Nat) : Int) := by
        simpa [Int.natCast_mul] using ht2
      exact int_pow_natAbs_lt_nat hp2 this
    have hsum_n : SV.natAbs < (3 ^ (a2 * Ox) + 2 ^ (a2 * Lx)) * 2 ^ ((b1 + b2) * Ly) := by
      have hSVe : SV.natAbs = ((3 : Int) ^ (a2 * Ox + b2 * Oy) * qy1).natAbs +
          ((2 : Int) ^ (b1 * Ly + a2 * Lx) * qy2).natAbs :=
        int_natAbs_add_of_nonneg (Int.le_of_lt hp1) (Int.le_of_lt hp2)
      rw [hSVe, Nat.add_mul]; exact Nat.add_lt_add ht1_n ht2_n
    have hterm1 : 3 ^ (a2 * Ox) * 4 ^ (a1 * Ox) ≤ 2 ^ ((a1 + a2) * Lx) * 3 ^ (a1 * Ox) := by
      have h4 : 4 ^ (a1 * Ox) = 2 ^ ((a1 + a2) * Ox) * 2 ^ ((a1 - a2) * Ox) := by
        rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.add_mul,
            show 2 * (a1 * Ox) = (2 * a1) * Ox by ac_rfl]
        exact congrArg (2 ^ ·) (congrArg (· * Ox) (by omega))
      have h3e : 3 ^ (a2 * Ox) * 3 ^ ((a1 - a2) * Ox) = 3 ^ (a1 * Ox) := by
        rw [← Nat.pow_add, ← Nat.add_mul]
        exact congrArg (3 ^ ·) (congrArg (· * Ox) (by omega))
      calc 3 ^ (a2 * Ox) * 4 ^ (a1 * Ox)
        _ = 3 ^ (a2 * Ox) * (2 ^ ((a1 + a2) * Ox) * 2 ^ ((a1 - a2) * Ox)) := by rw [h4]
        _ ≤ 3 ^ (a2 * Ox) * (2 ^ ((a1 + a2) * Lx) * 3 ^ ((a1 - a2) * Ox)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul
              (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hLx))
              (Nat.pow_le_pow_left (by decide) _))
        _ = 2 ^ ((a1 + a2) * Lx) * (3 ^ (a2 * Ox) * 3 ^ ((a1 - a2) * Ox)) := by ac_rfl
        _ = 2 ^ ((a1 + a2) * Lx) * 3 ^ (a1 * Ox) := by rw [h3e]
    have hterm2 : 2 ^ (a2 * Lx) * 4 ^ (a1 * Ox) ≤ 2 ^ ((a1 + a2) * Lx) * 3 ^ (a1 * Ox) := by
      have h43 : 4 ^ (a1 * Ox) ≤ 2 ^ (a1 * Lx) * 3 ^ (a1 * Ox) := by
        rw [show (4 : Nat) = 2 * 2 by decide, Nat.mul_pow]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left a1 hLx))
          (Nat.pow_le_pow_left (by decide) _)
      calc 2 ^ (a2 * Lx) * 4 ^ (a1 * Ox)
        _ ≤ 2 ^ (a2 * Lx) * (2 ^ (a1 * Lx) * 3 ^ (a1 * Ox)) := Nat.mul_le_mul_left _ h43
        _ = 2 ^ ((a1 + a2) * Lx) * 3 ^ (a1 * Ox) := by
            rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.add_mul, Nat.add_comm a2 a1]
    have hboth : (3 ^ (a2 * Ox) + 2 ^ (a2 * Lx)) * 4 ^ (a1 * Ox) ≤ 2 * 2 ^ ((a1 + a2) * Lx) * 3 ^ (a1 * Ox) := by
      rw [Nat.add_mul]
      have hadd := Nat.add_le_add hterm1 hterm2
      rwa [show 2 ^ ((a1 + a2) * Lx) * 3 ^ (a1 * Ox) + 2 ^ ((a1 + a2) * Lx) * 3 ^ (a1 * Ox) =
           2 * 2 ^ ((a1 + a2) * Lx) * 3 ^ (a1 * Ox) by rw [← Nat.two_mul, Nat.mul_assoc]] at hadd
    calc SV.natAbs * 4 ^ (a1 * Ox)
      _ < (3 ^ (a2 * Ox) + 2 ^ (a2 * Lx)) * 2 ^ ((b1 + b2) * Ly) * 4 ^ (a1 * Ox) :=
          Nat.mul_lt_mul_of_pos_right hsum_n (Nat.pow_pos (by decide))
      _ = ((3 ^ (a2 * Ox) + 2 ^ (a2 * Lx)) * 4 ^ (a1 * Ox)) * 2 ^ ((b1 + b2) * Ly) := by ac_rfl
      _ ≤ (2 * 2 ^ ((a1 + a2) * Lx) * 3 ^ (a1 * Ox)) * 2 ^ ((b1 + b2) * Ly) :=
          Nat.mul_le_mul_right _ hboth
      _ = 2 * 2 ^ L * 3 ^ (a1 * Ox) := by dsimp only [L]; rw [Nat.pow_add 2 ((a1 + a2) * Lx)]; ac_rfl
  have hsq : (SV.natAbs * 4 ^ (a1 * Ox)) ^ 2 < (2 * 2 ^ L * 3 ^ (a1 * Ox)) ^ 2 :=
    Nat.pow_lt_pow_left hSV_lin (by decide)
  have hratio : 4 ^ ((a1 + a2) * Ox) * (3 ^ (a1 * Ox)) ^ 2 ≤
      (4 ^ (a1 * Ox)) ^ 2 * 3 ^ ((a1 + a2) * Ox) := by
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    have hsplit : a1 * Ox * 2 = (a1 + a2) * Ox + (a1 - a2) * Ox := by
      rw [← Nat.add_mul, show a1 * Ox * 2 = (2 * a1) * Ox by ac_rfl]
      exact congrArg (· * Ox) (by omega)
    rw [hsplit, Nat.pow_add 4, Nat.pow_add 3]
    have hl : 4 ^ ((a1 + a2) * Ox) * (3 ^ ((a1 + a2) * Ox) * 3 ^ ((a1 - a2) * Ox)) =
        (4 ^ ((a1 + a2) * Ox) * 3 ^ ((a1 + a2) * Ox)) * 3 ^ ((a1 - a2) * Ox) := by ac_rfl
    have hr : 4 ^ ((a1 + a2) * Ox) * 4 ^ ((a1 - a2) * Ox) * 3 ^ ((a1 + a2) * Ox) =
        (4 ^ ((a1 + a2) * Ox) * 3 ^ ((a1 + a2) * Ox)) * 4 ^ ((a1 - a2) * Ox) := by ac_rfl
    rw [hl, hr]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  have hfinal : (SV.natAbs ^ 2 * 4 ^ ((a1 + a2) * Ox)) * (4 ^ (a1 * Ox)) ^ 2 <
      (4 * (2 ^ L) ^ 2 * 3 ^ ((a1 + a2) * Ox)) * (4 ^ (a1 * Ox)) ^ 2 := by
    calc (SV.natAbs ^ 2 * 4 ^ ((a1 + a2) * Ox)) * (4 ^ (a1 * Ox)) ^ 2
      _ = (SV.natAbs * 4 ^ (a1 * Ox)) ^ 2 * 4 ^ ((a1 + a2) * Ox) := by rw [Nat.mul_pow]; ac_rfl
      _ < (2 * 2 ^ L * 3 ^ (a1 * Ox)) ^ 2 * 4 ^ ((a1 + a2) * Ox) :=
          Nat.mul_lt_mul_of_pos_right hsq (Nat.pow_pos (by decide))
      _ = (4 * (2 ^ L) ^ 2) * (4 ^ ((a1 + a2) * Ox) * (3 ^ (a1 * Ox)) ^ 2) := by
          rw [Nat.mul_pow, Nat.mul_pow]; ac_rfl
      _ ≤ (4 * (2 ^ L) ^ 2) * ((4 ^ (a1 * Ox)) ^ 2 * 3 ^ ((a1 + a2) * Ox)) :=
          Nat.mul_le_mul_left _ hratio
      _ = (4 * (2 ^ L) ^ 2 * 3 ^ ((a1 + a2) * Ox)) * (4 ^ (a1 * Ox)) ^ 2 := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_right hfinal

private theorem opp_2circuit_SU_sq {Lx Ox Ly Oy a1 b1 a2 b2 : Nat}
    (hLx : Ox ≤ Lx) (ha1 : 1 ≤ a1) (hb1 : 1 ≤ b1) (ha2 : 1 ≤ a2)
    (hb_ge : b1 ≤ b2) (hDx : wordD Lx Ox < 0) (hDy : 0 < wordD Ly Oy) :
    let qx1 := geoQ Lx Ox a1; let qx2 := geoQ Lx Ox a2
    let L := (a1 + a2) * Lx + (b1 + b2) * Ly
    let O := (a1 + a2) * Ox + (b1 + b2) * Oy
    let SU := (3 : Int) ^ (b1 * Oy + a2 * Ox) * qx1 + (2 : Int) ^ (a1 * Lx + b1 * Ly) * qx2
    0 < SU ∧ SU.natAbs ^ 2 * 2 ^ ((a1 + a2) * Ox) * 3 ^ ((b1 + b2) * Oy) <
      4 * 2 ^ L * 3 ^ O * 3 ^ ((a1 + a2) * Ox) := by
  intro qx1 qx2 L O SU
  have hqx1_p : 0 < qx1 := geoQ_pos Lx Ox a1 ha1
  have hqx2_p : 0 < qx2 := geoQ_pos Lx Ox a2 ha2
  have hSU_p : 0 < SU := by
    have p1 := Int.mul_pos (int_pow_pos 3 (by decide) (b1 * Oy + a2 * Ox)) hqx1_p
    have p2 := Int.mul_pos (int_pow_pos 2 (by decide) (a1 * Lx + b1 * Ly)) hqx2_p
    dsimp only [SU]; omega
  refine ⟨hSU_p, ?_⟩
  have h2_lt_3 : (2 : Int) ^ (a1 * Lx) < (3 : Int) ^ (a1 * Ox) :=
    nat_pow2_lt_pow3_mul (by unfold wordD at hDx; omega) a1 ha1
  have h3_lt_2 : (3 : Int) ^ (b1 * Oy) < (2 : Int) ^ (b1 * Ly) :=
    nat_pow3_lt_pow2_mul (by unfold wordD at hDy; omega) b1 hb1
  have hSU_lin : SU.natAbs * 3 ^ ((b1 + b2) * Oy) < 2 * 3 ^ O * 2 ^ (b1 * Ly) := by
    have hp1 := Int.mul_pos (int_pow_pos 3 (by decide) (b1 * Oy + a2 * Ox)) hqx1_p
    have hp2 := Int.mul_pos (int_pow_pos 2 (by decide) (a1 * Lx + b1 * Ly)) hqx2_p
    have ht1 : (3 : Int) ^ (b1 * Oy + a2 * Ox) * qx1 < (3 : Int) ^ (b1 * Oy) * (3 : Int) ^ ((a1 + a2) * Ox) := by
      rw [Int.pow_add 3, Nat.add_mul, Int.pow_add 3, Int.mul_assoc,
          Int.mul_comm ((3 : Int) ^ (a1 * Ox)) ((3 : Int) ^ (a2 * Ox))]
      exact Int.mul_lt_mul_of_pos_left
        (Int.mul_lt_mul_of_pos_left (geoQ_lt_pow3 ha1 hDx) (int_pow_pos 3 (by decide) _))
        (int_pow_pos 3 (by decide) _)
    have ht2 : (2 : Int) ^ (a1 * Lx + b1 * Ly) * qx2 < (2 : Int) ^ (b1 * Ly) * (3 : Int) ^ ((a1 + a2) * Ox) := by
      rw [Int.pow_add 2, Nat.add_mul, Int.pow_add 3,
          Int.mul_comm ((2 : Int) ^ (a1 * Lx)) ((2 : Int) ^ (b1 * Ly)), Int.mul_assoc]
      exact Int.mul_lt_mul_of_pos_left
        (int_mul_lt_mul_pos (int_pow_pos 3 (by decide) _) (Int.le_of_lt hqx2_p) h2_lt_3 (geoQ_lt_pow3 ha2 hDx))
        (int_pow_pos 2 (by decide) _)
    have ht1_n : ((3 : Int) ^ (b1 * Oy + a2 * Ox) * qx1).natAbs < 3 ^ (b1 * Oy) * 3 ^ ((a1 + a2) * Ox) :=
      int_pow_natAbs_lt_nat hp1 (by simpa [Int.natCast_mul] using ht1)
    have ht2_n : ((2 : Int) ^ (a1 * Lx + b1 * Ly) * qx2).natAbs < 2 ^ (b1 * Ly) * 3 ^ ((a1 + a2) * Ox) :=
      int_pow_natAbs_lt_nat hp2 (by simpa [Int.natCast_mul] using ht2)
    have h3n : 3 ^ (b1 * Oy) < 2 ^ (b1 * Ly) := by
      exact_mod_cast h3_lt_2
    have hsum : SU.natAbs < 2 * 2 ^ (b1 * Ly) * 3 ^ ((a1 + a2) * Ox) := by
      have hSUe : SU.natAbs = ((3 : Int) ^ (b1 * Oy + a2 * Ox) * qx1).natAbs +
          ((2 : Int) ^ (a1 * Lx + b1 * Ly) * qx2).natAbs :=
        int_natAbs_add_of_nonneg (Int.le_of_lt hp1) (Int.le_of_lt hp2)
      have h1' : ((3 : Int) ^ (b1 * Oy + a2 * Ox) * qx1).natAbs < 2 ^ (b1 * Ly) * 3 ^ ((a1 + a2) * Ox) :=
        Nat.lt_of_lt_of_le ht1_n (Nat.mul_le_mul_right _ (Nat.le_of_lt h3n))
      have h2m : 2 ^ (b1 * Ly) * 3 ^ ((a1 + a2) * Ox) + 2 ^ (b1 * Ly) * 3 ^ ((a1 + a2) * Ox) =
          2 * 2 ^ (b1 * Ly) * 3 ^ ((a1 + a2) * Ox) := by
        rw [← Nat.two_mul, Nat.mul_assoc]
      rw [hSUe, ← h2m]; exact Nat.add_lt_add h1' ht2_n
    calc SU.natAbs * 3 ^ ((b1 + b2) * Oy)
      _ < (2 * 2 ^ (b1 * Ly) * 3 ^ ((a1 + a2) * Ox)) * 3 ^ ((b1 + b2) * Oy) :=
          Nat.mul_lt_mul_of_pos_right hsum (Nat.pow_pos (by decide))
      _ = 2 * 3 ^ O * 2 ^ (b1 * Ly) := by dsimp only [O]; rw [Nat.pow_add 3 ((a1 + a2) * Ox)]; ac_rfl
  have hsq : (SU.natAbs * 3 ^ ((b1 + b2) * Oy)) ^ 2 < (2 * 3 ^ O * 2 ^ (b1 * Ly)) ^ 2 :=
    Nat.pow_lt_pow_left hSU_lin (by decide)
  have h2b1 : (2 ^ (b1 * Ly)) ^ 2 ≤ 2 ^ ((b1 + b2) * Ly) := by
    rw [← Nat.pow_mul]
    have hle : b1 * Ly * 2 ≤ (b1 + b2) * Ly := by
      have : b1 * 2 ≤ b1 + b2 := by omega
      calc b1 * Ly * 2 = b1 * 2 * Ly := by ac_rfl
        _ ≤ (b1 + b2) * Ly := Nat.mul_le_mul_right Ly this
    exact Nat.pow_le_pow_right (by decide) hle
  have h2L : 2 ^ ((a1 + a2) * Ox) * 2 ^ ((b1 + b2) * Ly) ≤ 2 ^ L := by
    dsimp only [L]; rw [Nat.pow_add 2]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hLx))
  have h3O : (3 ^ O) ^ 2 = 3 ^ O * 3 ^ ((a1 + a2) * Ox) * 3 ^ ((b1 + b2) * Oy) := by
    have hs : (3 ^ O) ^ 2 = 3 ^ O * 3 ^ O := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [hs]; have hOe : 3 ^ O = 3 ^ ((a1 + a2) * Ox) * 3 ^ ((b1 + b2) * Oy) := Nat.pow_add 3 _ _
    rw [Nat.mul_assoc]; exact congrArg (3 ^ O * ·) hOe
  have hfinal : (SU.natAbs ^ 2 * 2 ^ ((a1 + a2) * Ox) * 3 ^ ((b1 + b2) * Oy)) * 3 ^ ((b1 + b2) * Oy) <
      (4 * 2 ^ L * 3 ^ O * 3 ^ ((a1 + a2) * Ox)) * 3 ^ ((b1 + b2) * Oy) := by
    calc (SU.natAbs ^ 2 * 2 ^ ((a1 + a2) * Ox) * 3 ^ ((b1 + b2) * Oy)) * 3 ^ ((b1 + b2) * Oy)
      _ = (SU.natAbs * 3 ^ ((b1 + b2) * Oy)) ^ 2 * 2 ^ ((a1 + a2) * Ox) := by
          rw [Nat.mul_pow, Nat.pow_succ (3 ^ ((b1 + b2) * Oy)), Nat.pow_succ (3 ^ ((b1 + b2) * Oy)),
              Nat.pow_zero, Nat.one_mul]; ac_rfl
      _ < (2 * 3 ^ O * 2 ^ (b1 * Ly)) ^ 2 * 2 ^ ((a1 + a2) * Ox) :=
          Nat.mul_lt_mul_of_pos_right hsq (Nat.pow_pos (by decide))
      _ = 4 * (3 ^ O) ^ 2 * (2 ^ ((a1 + a2) * Ox) * (2 ^ (b1 * Ly)) ^ 2) := by
          rw [Nat.mul_pow, Nat.mul_pow]; ac_rfl
      _ ≤ 4 * (3 ^ O) ^ 2 * 2 ^ L :=
          Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _ h2b1) h2L)
      _ = (4 * 2 ^ L * 3 ^ O * 3 ^ ((a1 + a2) * Ox)) * 3 ^ ((b1 + b2) * Oy) := by
          rw [h3O]; ac_rfl
  exact Nat.lt_of_mul_lt_mul_right hfinal

private theorem combine_PQ_bound {D M P Q x y : Nat}
    (hDP : D ^ 2 ≤ P) (hDQ : D ^ 2 ≤ Q)
    (hP : P * 4 ^ x < 4 * M ^ 2 * 3 ^ x)
    (hQ : Q * 2 ^ x * 3 ^ y < 4 * M ^ 2 * 3 ^ x) :
    2048 ^ (x + y) * D ^ 12 < 4096 * M ^ 12 * 729 ^ (x + y) := by
  have hP5 : (P * 4 ^ x) ^ 5 < (4 * M ^ 2 * 3 ^ x) ^ 5 := Nat.pow_lt_pow_left hP (by decide)
  have hprod : (P * 4 ^ x) ^ 5 * (Q * 2 ^ x * 3 ^ y) < (4 * M ^ 2 * 3 ^ x) ^ 5 * (4 * M ^ 2 * 3 ^ x) :=
    Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.le_of_lt hP5))
      (Nat.mul_lt_mul_of_pos_left hQ (Nat.lt_of_le_of_lt (Nat.zero_le _) hP5))
  have hlhs : 2048 ^ (x + y) * D ^ 12 ≤ (P * 4 ^ x) ^ 5 * (Q * 2 ^ x * 3 ^ y) * 729 ^ y := by
    have hD12 : D ^ 12 ≤ P ^ 5 * Q := by
      have h1 := Nat.mul_le_mul (Nat.pow_le_pow_left hDP 5) hDQ
      have he : (D ^ 2) ^ 5 * D ^ 2 = D ^ 12 := by rw [← Nat.pow_mul, ← Nat.pow_add]
      rwa [he] at h1
    have hy : 2048 ^ y ≤ 3 ^ y * 729 ^ y := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by decide : 2048 ≤ 3 * 729) y
    have hx : (4 ^ x) ^ 5 * 2 ^ x = 2048 ^ x := by
      rw [← Nat.pow_mul, show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul, ← Nat.pow_add,
          show 2 * (x * 5) + x = 11 * x by omega, Nat.pow_mul]
    calc 2048 ^ (x + y) * D ^ 12
      _ = 2048 ^ x * 2048 ^ y * D ^ 12 := by rw [Nat.pow_add]
      _ ≤ 2048 ^ x * (3 ^ y * 729 ^ y) * (P ^ 5 * Q) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hy) hD12
      _ = (P ^ 5 * Q) * ((4 ^ x) ^ 5 * 2 ^ x) * (3 ^ y * 729 ^ y) := by rw [hx]; ac_rfl
      _ = (P * 4 ^ x) ^ 5 * (Q * 2 ^ x * 3 ^ y) * 729 ^ y := by rw [Nat.mul_pow P (4 ^ x) 5]; ac_rfl
  have hrhs : (4 * M ^ 2 * 3 ^ x) ^ 5 * (4 * M ^ 2 * 3 ^ x) * 729 ^ y = 4096 * M ^ 12 * 729 ^ (x + y) := by
    rw [← Nat.pow_succ, Nat.mul_pow, Nat.mul_pow]
    have h4 : (4 : Nat) ^ 6 = 4096 := by decide
    have h3 : ((3 : Nat) ^ x) ^ 6 = 729 ^ x := by
      rw [← Nat.pow_mul, Nat.mul_comm x 6, Nat.pow_mul]
    rw [h4, h3, ← Nat.pow_mul, Nat.pow_add 729 x y]; ac_rfl
  have hlt := Nat.mul_lt_mul_of_pos_right hprod (Nat.pow_pos (n := y) (by decide : 0 < 729))
  rw [hrhs] at hlt
  exact Nat.lt_of_le_of_lt hlhs hlt

private theorem opp_2circuit_bound_core {u v : List Bool} {α β : Nat}
    (hd_or : wordDOf u * wordB v - wordDOf v * wordB u = (2 : Int) ^ α * (3 : Int) ^ β ∨
             wordDOf u * wordB v - wordDOf v * wordB u = -((2 : Int) ^ α * (3 : Int) ^ β))
    (_hLu : 1 ≤ wordL u) (hLv : 1 ≤ wordL v) (hOu : wordO u ≤ wordL u) (_hOv : wordO v ≤ wordL v)
    (hDuN : wordDOf u < 0) (hDvP : 0 < wordDOf v)
    (a1 b1 a2 b2 : Nat) (ha1 : 1 ≤ a1) (hb1 : 1 ≤ b1) (ha2 : 1 ≤ a2) (hb2 : 1 ≤ b2)
    (hOpos_in : 1 ≤ (a1 + a2) * wordO u + (b1 + b2) * wordO v)
    (hdvd : wordDOf (repeatWord u a1 ++ repeatWord v b1 ++ repeatWord u a2 ++ repeatWord v b2) ∣
            wordB (repeatWord u a1 ++ repeatWord v b1 ++ repeatWord u a2 ++ repeatWord v b2)) :
    let w := repeatWord u a1 ++ repeatWord v b1 ++ repeatWord u a2 ++ repeatWord v b2
    2048 ^ (wordO w) * (wordDOf w).natAbs ^ 12 <
      4096 * (max (2 ^ wordL w) (3 ^ wordO w)) ^ 12 * 729 ^ (wordO w) := by
  intro w
  have hLw : wordL w = (a1 + a2) * wordL u + (b1 + b2) * wordL v := by
    simp [w, wordL_append, wordL_repeat, Nat.add_mul]; omega
  have hOw : wordO w = (a1 + a2) * wordO u + (b1 + b2) * wordO v := by
    simp [w, wordO_append, wordO_repeat, Nat.add_mul]; omega
  have hLpos : 1 ≤ wordL w := by rw [hLw]; have := Nat.mul_le_mul (by omega : 1 ≤ b1 + b2) hLv; omega
  have hOpos : 1 ≤ wordO w := by rw [hOw]; exact hOpos_in
  let wswap := repeatWord u a2 ++ repeatWord v b2 ++ repeatWord u a1 ++ repeatWord v b1
  have hswap_rot : rotN (wordL (repeatWord u a1 ++ repeatWord v b1)) w = wswap := by
    have h1 : w = (repeatWord u a1 ++ repeatWord v b1) ++ (repeatWord u a2 ++ repeatWord v b2) := by
      simp [w, List.append_assoc]
    have h2 : wswap = (repeatWord u a2 ++ repeatWord v b2) ++ (repeatWord u a1 ++ repeatWord v b1) := by
      simp [wswap, List.append_assoc]
    rw [h1, h2]; exact rotN_append _ _
  have hDw_swap : wordDOf wswap = wordDOf w := by
    simp [wordDOf, ← hswap_rot, wordL_rotN, wordO_rotN]
  have hdvd_swap : wordDOf wswap ∣ wordB wswap := by
    rw [hDw_swap, ← hswap_rot]; exact (rotN_div_iff w _ hLpos hOpos).mpr hdvd
  have dvd_mul_signed : ∀ {d y : Int},
      d ∣ y * (wordDOf u * wordB v - wordDOf v * wordB u) →
      d ∣ y * ((2 : Int) ^ α * (3 : Int) ^ β) := by
    intro d y hy; rcases hd_or with hp | hn
    · rwa [← hp]
    · rw [hn, Int.mul_neg] at hy; exact Int.dvd_neg.mp hy
  have mk_P : ∀ p1 q1 p2 q2 : Nat,
      let wp := repeatWord u p1 ++ repeatWord v q1 ++ repeatWord u p2 ++ repeatWord v q2
      p1 + p2 = a1 + a2 → q1 + q2 = b1 + b2 → 1 ≤ p1 → 1 ≤ q1 → 1 ≤ p2 → 1 ≤ q2 → p2 ≤ p1 →
      wordDOf wp ∣ wordB wp →
      ∃ P : Nat, (wordDOf w).natAbs ^ 2 ≤ P ∧
        P * 4 ^ ((a1 + a2) * wordO u) < 4 * (max (2 ^ wordL w) (3 ^ wordO w)) ^ 2 * 3 ^ ((a1 + a2) * wordO u) := by
    intro p1 q1 p2 q2 wp hp hq hp1 hq1 hp2 hq2 hpge hdiv
    have hLwp : wordL wp = wordL w := by
      simp only [wp, hLw, wordL_append, wordL_repeat]
      rw [← hp, ← hq, Nat.add_mul, Nat.add_mul]; omega
    have hOwp : wordO wp = wordO w := by
      simp only [wp, hOw, wordO_append, wordO_repeat]
      rw [← hp, ← hq, Nat.add_mul, Nat.add_mul]; omega
    have hDwp : wordDOf wp = wordDOf w := by simp [wordDOf, hLwp, hOwp]
    have hEq : wp = (repeatWord u p1 ++ repeatWord v q1) ++ (repeatWord u p2 ++ repeatWord v q2) := by
      simp [wp, List.append_assoc]
    have hd_full : wordDOf wp ∣
        ((2 : Int) ^ (p1 * wordL u) *
         ((3 : Int) ^ (p2 * wordO u + q2 * wordO v) * geoQ (wordL v) (wordO v) q1 +
          (2 : Int) ^ (q1 * wordL v + p2 * wordL u) * geoQ (wordL v) (wordO v) q2)) *
        (wordDOf u * wordB v - wordDOf v * wordB u) := by
      apply dvd_of_cross hdiv; rw [hEq]
      simp only [wordDOf_append, wordB_append, wordL_append, wordO_append,
                 wordL_repeat, wordO_repeat, wordDOf_repeat, wordB_repeat]
      exact two_circuit_cross_u _ _ _ _ _ _ _ _ p1 q1 p2 q2
    have hSV_dvd := dvd_of_coprime_pow_mul (int_coprime_two_pow _ _ (by rwa [hLwp])) (p1 * wordL u)
      (dvd_cancel_23 (by rwa [hLwp]) (by rwa [hOwp]) rfl α β (dvd_mul_signed hd_full))
    obtain ⟨hSV_pos, hSV_sq⟩ := opp_2circuit_SV_sq hOu hp1 hq1 hp2 hq2 hpge hDvP
    have hle := int_le_of_dvd_pos hSV_pos hSV_dvd
    change (wordDOf wp).natAbs ≤ _ at hle
    rw [hDwp] at hle
    refine ⟨_, Nat.pow_le_pow_left hle 2, ?_⟩
    rw [hp] at hSV_sq
    rw [show (a1 + a2) * wordL u + (q1 + q2) * wordL v = wordL w by rw [hq, ← hLw]] at hSV_sq
    exact Nat.lt_of_lt_of_le hSV_sq
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.le_max_left _ _) 2)))
  have mk_Q : ∀ p1 q1 p2 q2 : Nat,
      let wp := repeatWord u p1 ++ repeatWord v q1 ++ repeatWord u p2 ++ repeatWord v q2
      p1 + p2 = a1 + a2 → q1 + q2 = b1 + b2 → 1 ≤ p1 → 1 ≤ q1 → 1 ≤ p2 → 1 ≤ q2 → q1 ≤ q2 →
      wordDOf wp ∣ wordB wp →
      ∃ Q : Nat, (wordDOf w).natAbs ^ 2 ≤ Q ∧
        Q * 2 ^ ((a1 + a2) * wordO u) * 3 ^ ((b1 + b2) * wordO v) <
          4 * (max (2 ^ wordL w) (3 ^ wordO w)) ^ 2 * 3 ^ ((a1 + a2) * wordO u) := by
    intro p1 q1 p2 q2 wp hp hq hp1 hq1 hp2 hq2 hqge hdiv
    have hLwp : wordL wp = wordL w := by
      simp only [wp, hLw, wordL_append, wordL_repeat]
      rw [← hp, ← hq, Nat.add_mul, Nat.add_mul]; omega
    have hOwp : wordO wp = wordO w := by
      simp only [wp, hOw, wordO_append, wordO_repeat]
      rw [← hp, ← hq, Nat.add_mul, Nat.add_mul]; omega
    have hDwp : wordDOf wp = wordDOf w := by simp [wordDOf, hLwp, hOwp]
    have hEq : wp = (repeatWord u p1 ++ repeatWord v q1) ++ (repeatWord u p2 ++ repeatWord v q2) := by
      simp [wp, List.append_assoc]
    have hd_full : wordDOf wp ∣
        ((3 : Int) ^ (q2 * wordO v) *
         ((3 : Int) ^ (q1 * wordO v + p2 * wordO u) * geoQ (wordL u) (wordO u) p1 +
          (2 : Int) ^ (p1 * wordL u + q1 * wordL v) * geoQ (wordL u) (wordO u) p2)) *
        (wordDOf u * wordB v - wordDOf v * wordB u) := by
      apply dvd_of_cross_neg hdiv; rw [hEq]
      simp only [wordDOf_append, wordB_append, wordL_append, wordO_append,
                 wordL_repeat, wordO_repeat, wordDOf_repeat, wordB_repeat]
      exact two_circuit_cross_v _ _ _ _ _ _ _ _ p1 q1 p2 q2
    have hSU_dvd := dvd_of_coprime_pow_mul (int_coprime_three_pow _ _ (by rwa [hOwp])) (q2 * wordO v)
      (dvd_cancel_23 (by rwa [hLwp]) (by rwa [hOwp]) rfl α β (dvd_mul_signed hd_full))
    obtain ⟨hSU_pos, hSU_sq⟩ := opp_2circuit_SU_sq hOu hp1 hq1 hp2 hqge hDuN hDvP
    have hle := int_le_of_dvd_pos hSU_pos hSU_dvd
    change (wordDOf wp).natAbs ≤ _ at hle
    rw [hDwp] at hle
    refine ⟨_, Nat.pow_le_pow_left hle 2, ?_⟩
    rw [hp, hq, ← hLw, ← hOw] at hSU_sq
    have hMsq : 2 ^ wordL w * 3 ^ wordO w ≤ (max (2 ^ wordL w) (3 ^ wordO w)) ^ 2 := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      exact Nat.mul_le_mul (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    exact Nat.lt_of_lt_of_le hSU_sq
      (Nat.mul_le_mul_right _ (by rw [Nat.mul_assoc 4]; exact Nat.mul_le_mul_left 4 hMsq))
  have ⟨P, hDP, hP⟩ : ∃ P : Nat, (wordDOf w).natAbs ^ 2 ≤ P ∧
      P * 4 ^ ((a1 + a2) * wordO u) < 4 * (max (2 ^ wordL w) (3 ^ wordO w)) ^ 2 * 3 ^ ((a1 + a2) * wordO u) := by
    by_cases hge : a2 ≤ a1
    · exact mk_P a1 b1 a2 b2 rfl rfl ha1 hb1 ha2 hb2 hge hdvd
    · exact mk_P a2 b2 a1 b1 (Nat.add_comm _ _) (Nat.add_comm _ _) ha2 hb2 ha1 hb1 (by omega) hdvd_swap
  have ⟨Q, hDQ, hQ⟩ : ∃ Q : Nat, (wordDOf w).natAbs ^ 2 ≤ Q ∧
      Q * 2 ^ ((a1 + a2) * wordO u) * 3 ^ ((b1 + b2) * wordO v) <
        4 * (max (2 ^ wordL w) (3 ^ wordO w)) ^ 2 * 3 ^ ((a1 + a2) * wordO u) := by
    by_cases hge : b1 ≤ b2
    · exact mk_Q a1 b1 a2 b2 rfl rfl ha1 hb1 ha2 hb2 hge hdvd
    · exact mk_Q a2 b2 a1 b1 (Nat.add_comm _ _) (Nat.add_comm _ _) ha2 hb2 ha1 hb1 (by omega) hdvd_swap
  rw [hOw] at hP hQ ⊢
  exact combine_PQ_bound hDP hDQ hP hQ

theorem sb_2circuit_exp_bound {u v : List Bool} (h : SBPair u v)
    (a1 b1 a2 b2 r : Nat) (ha1 : 1 ≤ a1) (hb1 : 1 ≤ b1) (ha2 : 1 ≤ a2) (hb2 : 1 ≤ b2)
    (hcyc : wordDOf (repeatWord u a1 ++ repeatWord v b1 ++ repeatWord u a2 ++ repeatWord v b2) ∣
            wordB (rotN r (repeatWord u a1 ++ repeatWord v b1 ++ repeatWord u a2 ++ repeatWord v b2))) :
    let w := repeatWord u a1 ++ repeatWord v b1 ++ repeatWord u a2 ++ repeatWord v b2
    (2048 : Nat) ^ (wordO w) * (wordDOf w).natAbs ^ 12 <
      4096 * (max ((2 : Nat) ^ wordL w) ((3 : Nat) ^ wordO w)) ^ 12 * (729 : Nat) ^ (wordO w) := by
  intro w
  obtain ⟨hLu, hLv, hOu, hOv, hOv1, hDu, hDv⟩ := sb_bounds h
  have hLw : wordL w = (a1 + a2) * wordL u + (b1 + b2) * wordL v := by
    simp [w, wordL_append, wordL_repeat, Nat.add_mul]; omega
  have hOw : wordO w = (a1 + a2) * wordO u + (b1 + b2) * wordO v := by
    simp [w, wordO_append, wordO_repeat, Nat.add_mul]; omega
  have hLpos : 1 ≤ wordL w := by rw [hLw]; have := Nat.mul_le_mul (by omega : 1 ≤ b1 + b2) hLv; omega
  have hOpos : 1 ≤ wordO w := by rw [hOw]; have := Nat.mul_le_mul (by omega : 1 ≤ b1 + b2) hOv1; omega
  have hdvd : wordDOf w ∣ wordB w := (rotN_div_iff w r hLpos hOpos).mp hcyc
  by_cases huP : 0 < wordDOf u
  · by_cases hvP : 0 < wordDOf v
    · exact absurd hcyc (sb_same_sign_no_cycle h a1 b1 a2 b2 r ha1 hb1 ha2 hb2 (Or.inl ⟨huP, hvP⟩))
    · have hvN : wordDOf v < 0 := by omega
      obtain ⟨α, β, hd⟩ := sb_det h
      have hdet_swap : wordDOf v * wordB u - wordDOf u * wordB v = -((2 : Int) ^ α * (3 : Int) ^ β) := by omega
      let w' := repeatWord v b1 ++ repeatWord u a2 ++ repeatWord v b2 ++ repeatWord u a1
      have hrot : rotN (wordL (repeatWord u a1)) w = w' := by
        have h1 : w = repeatWord u a1 ++ (repeatWord v b1 ++ repeatWord u a2 ++ repeatWord v b2) := by
          simp [w, List.append_assoc]
        have h2 : w' = (repeatWord v b1 ++ repeatWord u a2 ++ repeatWord v b2) ++ repeatWord u a1 := by
          simp [w', List.append_assoc]
        rw [h1, h2]; exact rotN_append _ _
      have hLw' : wordL w' = wordL w := by rw [← hrot, wordL_rotN]
      have hOw' : wordO w' = wordO w := by rw [← hrot, wordO_rotN]
      have hDw' : wordDOf w' = wordDOf w := by simp [wordDOf, hLw', hOw']
      have hdvd' : wordDOf w' ∣ wordB w' := by
        rw [hDw', ← hrot]; exact (rotN_div_iff w _ hLpos hOpos).mpr hdvd
      have hOpos' : 1 ≤ (b1 + b2) * wordO v + (a2 + a1) * wordO u := by
        have := Nat.mul_le_mul (by omega : 1 ≤ b1 + b2) hOv1; omega
      rw [← hLw', ← hOw', ← hDw']
      exact opp_2circuit_bound_core (Or.inr hdet_swap) hLv hLu hOv hOu hvN huP
        b1 a2 b2 a1 hb1 ha2 hb2 ha1 hOpos' hdvd'
  · have huN : wordDOf u < 0 := by omega
    by_cases hvP : 0 < wordDOf v
    · obtain ⟨α, β, hd⟩ := sb_det h
      have hOpos' : 1 ≤ (a1 + a2) * wordO u + (b1 + b2) * wordO v := by rw [← hOw]; exact hOpos
      exact opp_2circuit_bound_core (Or.inl hd) hLu hLv hOu hOv huN hvP
        a1 b1 a2 b2 ha1 hb1 ha2 hb2 hOpos' hdvd
    · have hvN : wordDOf v < 0 := by omega
      exact absurd hcyc (sb_same_sign_no_cycle h a1 b1 a2 b2 r ha1 hb1 ha2 hb2 (Or.inr ⟨huN, hvN⟩))

-- ---------------------------------------------------------------------------
-- Concrete Kernel-Certified Cycle Witnesses (3n + 1 and 3n - 1)
-- ---------------------------------------------------------------------------

theorem witness_3n_plus_1_10 :
    wordDOf [false, true] = 1 ∧ wordB [false, true] = 2 ∧ wordDOf [false, true] ∣ wordB [false, true] :=
  ⟨by decide, by decide, ⟨2, by decide⟩⟩

theorem witness_3n_minus_1_110 :
    wordDOf [false, true, true] = -1 ∧ wordB [false, true, true] = 10 ∧
      wordDOf [false, true, true] ∣ wordB [false, true, true] :=
  ⟨by decide, by decide, ⟨-10, by decide⟩⟩

theorem witness_3n_minus_1_17 :
    let w := repeatWord [false] 3 ++ repeatWord [true] 4 ++ repeatWord [false] 1 ++ repeatWord [true] 3
    wordDOf w = -139 ∧ wordB w = 18904 ∧ wordDOf w ∣ wordB w :=
  ⟨by decide, by decide, ⟨-136, by decide⟩⟩

end CollatzSBCircuits
