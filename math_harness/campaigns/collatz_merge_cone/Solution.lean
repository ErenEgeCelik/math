/-!
# Information-Recovery & 2-Adic Causality Cone Theorems for Compressed Collatz

Self-contained, zero-Mathlib Lean 4 formalization of Track 36's exact
information-recovery theorems for the compressed Collatz map:
1. Every odd step lands in a 2-to-1 merge gate (`y ≡ 2 (mod 3)`).
2. Every `y ≡ 2 (mod 3)` has two distinct compressed preimages: `2 * y` and `(2 * y - 1) / 3`.
3. Every odd step erases at least 1 bit of backward-tree history (`oddCount k n ≤ mergeCount k n`).
4. Exact Bit-0 Coalescence at step 3 (`collatzIter 3 n = collatzIter 3 (n - 1) ↔ n % 8 = 5`).
5. Exact 1-step 2-adic Causality Cone (`causality_step`).
6. Exact k-step 2-adic Causality Cone (`causality_cone`).
-/

namespace CollatzMergeCone

def collatzT (n : Nat) : Nat :=
  if n % 2 = 1 then (3 * n + 1) / 2 else n / 2

def collatzIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => collatzIter k (collatzT n)

def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => (if n % 2 = 1 then 1 else 0) + oddCount k (collatzT n)

def mergeCount : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
      let nxt := collatzT n
      (if nxt % 3 = 2 then 1 else 0) + mergeCount k nxt

private theorem collatzT_of_odd {x : Nat} (h : x % 2 = 1) : collatzT x = (3 * x + 1) / 2 := by
  unfold collatzT
  simp [h]

private theorem collatzT_of_even {x : Nat} (h : x % 2 = 0) : collatzT x = x / 2 := by
  unfold collatzT
  have hne : ¬ (x % 2 = 1) := by omega
  simp [hne]

theorem odd_step_is_merge (n : Nat) (hodd : n % 2 = 1) : collatzT n % 3 = 2 := by
  unfold collatzT
  simp [hodd]
  omega

theorem merge_has_two_preimages (y : Nat) (h2 : y % 3 = 2) : collatzT (2 * y) = y ∧ collatzT ((2 * y - 1) / 3) = y ∧ (2 * y) ≠ (2 * y - 1) / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [collatzT_of_even (by omega)]
    omega
  · rw [collatzT_of_odd (by omega)]
    omega
  · omega

theorem mergeCount_ge_oddCount (k n : Nat) : oddCount k n ≤ mergeCount k n := by
  induction k generalizing n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    have hrec : oddCount k (collatzT n) ≤ mergeCount k (collatzT n) := ih (collatzT n)
    dsimp only [oddCount, mergeCount]
    split
    · rename_i hodd
      have hmerge : collatzT n % 3 = 2 := odd_step_is_merge n hodd
      split
      · omega
      · contradiction
    · split <;> omega

theorem bit0_coalesce_step3 (n : Nat) (hodd : n % 2 = 1) : collatzIter 3 n = collatzIter 3 (n - 1) ↔ n % 8 = 5 := by
  change collatzT (collatzT (collatzT n)) = collatzT (collatzT (collatzT (n - 1))) ↔ n % 8 = 5
  have hcases : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  cases hcases with
  | inl h8 =>
    have ht1 : collatzT n = (3 * n + 1) / 2 := collatzT_of_odd (by omega)
    have ht2 : collatzT ((3 * n + 1) / 2) = ((3 * n + 1) / 2) / 2 := collatzT_of_even (by omega)
    have ht3 : collatzT (((3 * n + 1) / 2) / 2) = (3 * (((3 * n + 1) / 2) / 2) + 1) / 2 := collatzT_of_odd (by omega)
    have hs1 : collatzT (n - 1) = (n - 1) / 2 := collatzT_of_even (by omega)
    have hs2 : collatzT ((n - 1) / 2) = ((n - 1) / 2) / 2 := collatzT_of_even (by omega)
    have hs3 : collatzT (((n - 1) / 2) / 2) = (((n - 1) / 2) / 2) / 2 := collatzT_of_even (by omega)
    rw [ht1, ht2, ht3, hs1, hs2, hs3]
    constructor <;> intro h <;> omega
  | inr hcases =>
    cases hcases with
    | inl h8 =>
      have ht1 : collatzT n = (3 * n + 1) / 2 := collatzT_of_odd (by omega)
      have ht2 : collatzT ((3 * n + 1) / 2) = (3 * ((3 * n + 1) / 2) + 1) / 2 := collatzT_of_odd (by omega)
      have ht3 : collatzT ((3 * ((3 * n + 1) / 2) + 1) / 2) = ((3 * ((3 * n + 1) / 2) + 1) / 2) / 2 := collatzT_of_even (by omega)
      have hs1 : collatzT (n - 1) = (n - 1) / 2 := collatzT_of_even (by omega)
      have hs2 : collatzT ((n - 1) / 2) = (3 * ((n - 1) / 2) + 1) / 2 := collatzT_of_odd (by omega)
      have hs3 : collatzT ((3 * ((n - 1) / 2) + 1) / 2) = ((3 * ((n - 1) / 2) + 1) / 2) / 2 := collatzT_of_even (by omega)
      rw [ht1, ht2, ht3, hs1, hs2, hs3]
      constructor <;> intro h <;> omega
    | inr hcases =>
      cases hcases with
      | inl h8 =>
        have ht1 : collatzT n = (3 * n + 1) / 2 := collatzT_of_odd (by omega)
        have ht2 : collatzT ((3 * n + 1) / 2) = ((3 * n + 1) / 2) / 2 := collatzT_of_even (by omega)
        have ht3 : collatzT (((3 * n + 1) / 2) / 2) = (((3 * n + 1) / 2) / 2) / 2 := collatzT_of_even (by omega)
        have hs1 : collatzT (n - 1) = (n - 1) / 2 := collatzT_of_even (by omega)
        have hs2 : collatzT ((n - 1) / 2) = ((n - 1) / 2) / 2 := collatzT_of_even (by omega)
        have hs3 : collatzT (((n - 1) / 2) / 2) = (3 * (((n - 1) / 2) / 2) + 1) / 2 := collatzT_of_odd (by omega)
        rw [ht1, ht2, ht3, hs1, hs2, hs3]
        constructor <;> intro h <;> omega
      | inr h8 =>
        have ht1 : collatzT n = (3 * n + 1) / 2 := collatzT_of_odd (by omega)
        have ht2 : collatzT ((3 * n + 1) / 2) = (3 * ((3 * n + 1) / 2) + 1) / 2 := collatzT_of_odd (by omega)
        have ht3 : collatzT ((3 * ((3 * n + 1) / 2) + 1) / 2) = (3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2 := collatzT_of_odd (by omega)
        have hs1 : collatzT (n - 1) = (n - 1) / 2 := collatzT_of_even (by omega)
        have hs2 : collatzT ((n - 1) / 2) = (3 * ((n - 1) / 2) + 1) / 2 := collatzT_of_odd (by omega)
        have hs3 : collatzT ((3 * ((n - 1) / 2) + 1) / 2) = (3 * ((3 * ((n - 1) / 2) + 1) / 2) + 1) / 2 := collatzT_of_odd (by omega)
        rw [ht1, ht2, ht3, hs1, hs2, hs3]
        constructor <;> intro h <;> omega

theorem causality_step (k n m : Nat) (h : n % (2 ^ (k + 1)) = m % (2 ^ (k + 1))) : collatzT n % (2 ^ k) = collatzT m % (2 ^ k) := by
  let r := n % (2 ^ (k + 1))
  let qn := n / (2 ^ (k + 1))
  let qm := m / (2 ^ (k + 1))
  have hn_eq : n = 2 * (2 ^ k * qn) + r := by
    have hdiv : 2 ^ (k + 1) * qn + r = n := Nat.div_add_mod n (2 ^ (k + 1))
    have hmul : 2 ^ (k + 1) * qn = 2 * (2 ^ k * qn) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    rw [hmul] at hdiv
    exact hdiv.symm
  have hm_eq : m = 2 * (2 ^ k * qm) + r := by
    have hdiv : 2 ^ (k + 1) * qm + m % (2 ^ (k + 1)) = m := Nat.div_add_mod m (2 ^ (k + 1))
    have hmul : 2 ^ (k + 1) * qm = 2 * (2 ^ k * qm) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    rw [hmul, ← h] at hdiv
    exact hdiv.symm
  by_cases hr : r % 2 = 1
  · have hn_odd : n % 2 = 1 := by omega
    have hm_odd : m % 2 = 1 := by omega
    rw [collatzT_of_odd hn_odd, collatzT_of_odd hm_odd]
    have hdiv_n : (3 * n + 1) / 2 = 2 ^ k * (3 * qn) + (3 * r + 1) / 2 := by
      have h1 : (3 * n + 1) / 2 = 3 * (2 ^ k * qn) + (3 * r + 1) / 2 := by omega
      rw [h1, ← Nat.mul_assoc, Nat.mul_comm 3 (2 ^ k), Nat.mul_assoc]
    have hdiv_m : (3 * m + 1) / 2 = 2 ^ k * (3 * qm) + (3 * r + 1) / 2 := by
      have h1 : (3 * m + 1) / 2 = 3 * (2 ^ k * qm) + (3 * r + 1) / 2 := by omega
      rw [h1, ← Nat.mul_assoc, Nat.mul_comm 3 (2 ^ k), Nat.mul_assoc]
    rw [hdiv_n, hdiv_m, Nat.mul_add_mod, Nat.mul_add_mod]
  · have hn_even : n % 2 = 0 := by omega
    have hm_even : m % 2 = 0 := by omega
    rw [collatzT_of_even hn_even, collatzT_of_even hm_even]
    have hdiv_n : n / 2 = 2 ^ k * qn + r / 2 := by omega
    have hdiv_m : m / 2 = 2 ^ k * qm + r / 2 := by omega
    rw [hdiv_n, hdiv_m, Nat.mul_add_mod, Nat.mul_add_mod]

theorem causality_cone (k n m : Nat) (h : n % (2 ^ (k + 1)) = m % (2 ^ (k + 1))) : collatzIter k n % 2 = collatzIter k m % 2 := by
  induction k generalizing n m with
  | zero =>
    dsimp only [collatzIter]
    exact h
  | succ k ih =>
    dsimp only [collatzIter]
    exact ih (collatzT n) (collatzT m) (causality_step (k + 1) n m h)

end CollatzMergeCone
