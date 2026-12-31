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

theorem odd_step_mod9 (n : Nat) (hodd : n % 2 = 1) (h3 : n % 3 ≠ 0) : collatzT n % 9 = 2 ∨ collatzT n % 9 = 8 := by sorry
theorem not_dvd3_preserved (n : Nat) (h3 : n % 3 ≠ 0) : collatzT n % 3 ≠ 0 := by sorry
theorem iter_not_dvd3 (k n : Nat) (h3 : n % 3 ≠ 0) : collatzIter k n % 3 ≠ 0 := by sorry
theorem mod9_ge_oddCount (k n : Nat) (h3 : n % 3 ≠ 0) : oddCount k n ≤ mod9TargetCount k n := by sorry
theorem mod9_even_cycle_bound (k n : Nat) (h3 : n % 3 ≠ 0) (hodd_lb : 6309 * k ≤ 10000 * oddCount k n) : 6309 * k ≤ 10000 * mod9TargetCount k n := by sorry

end CollatzMod9
