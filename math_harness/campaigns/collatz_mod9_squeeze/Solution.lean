/-!
# Deterministic Mod-9 / 3-Adic Frequency Squeeze for Compressed Collatz

Self-contained, zero-Mathlib Lean 4 formalization of the deterministic mod-9
target frequency bound for compressed Collatz orbits starting at `3 ∤ n`.
-/

namespace CollatzMod9

def collatzT (n : Nat) : Nat :=
  if n % 2 = 1 then (3 * n + 1) / 2 else n / 2

def collatzIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => collatzIter k (collatzT n)

def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => (if n % 2 = 1 then 1 else 0) + oddCount k (collatzT n)

def mod9TargetCount : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
      let nxt := collatzT n
      (if nxt % 9 = 2 ∨ nxt % 9 = 8 then 1 else 0) + mod9TargetCount k nxt

theorem odd_step_mod9 (n : Nat) (hodd : n % 2 = 1) (h3 : n % 3 ≠ 0) : collatzT n % 9 = 2 ∨ collatzT n % 9 = 8 := by
  unfold collatzT
  simp [hodd]
  omega

theorem not_dvd3_preserved (n : Nat) (h3 : n % 3 ≠ 0) : collatzT n % 3 ≠ 0 := by
  unfold collatzT
  split <;> omega

theorem iter_not_dvd3 (k n : Nat) (h3 : n % 3 ≠ 0) : collatzIter k n % 3 ≠ 0 := by
  induction k generalizing n with
  | zero => exact h3
  | succ k ih => exact ih (collatzT n) (not_dvd3_preserved n h3)

theorem mod9_ge_oddCount (k n : Nat) (h3 : n % 3 ≠ 0) : oddCount k n ≤ mod9TargetCount k n := by
  induction k generalizing n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    have hnext3 : collatzT n % 3 ≠ 0 := not_dvd3_preserved n h3
    have hrec : oddCount k (collatzT n) ≤ mod9TargetCount k (collatzT n) := ih (collatzT n) hnext3
    dsimp only [oddCount, mod9TargetCount]
    split
    · rename_i hodd
      have hmod9 : collatzT n % 9 = 2 ∨ collatzT n % 9 = 8 := odd_step_mod9 n hodd h3
      split
      · omega
      · contradiction
    · split <;> omega

theorem mod9_even_cycle_bound (k n : Nat) (h3 : n % 3 ≠ 0) (hodd_lb : 6309 * k ≤ 10000 * oddCount k n) : 6309 * k ≤ 10000 * mod9TargetCount k n := by
  have hle : oddCount k n ≤ mod9TargetCount k n := mod9_ge_oddCount k n h3
  omega

end CollatzMod9
