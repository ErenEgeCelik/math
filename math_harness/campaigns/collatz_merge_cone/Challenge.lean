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

theorem odd_step_is_merge (n : Nat) (hodd : n % 2 = 1) : collatzT n % 3 = 2 := by sorry
theorem merge_has_two_preimages (y : Nat) (h2 : y % 3 = 2) : collatzT (2 * y) = y ∧ collatzT ((2 * y - 1) / 3) = y ∧ (2 * y) ≠ (2 * y - 1) / 3 := by sorry
theorem mergeCount_ge_oddCount (k n : Nat) : oddCount k n ≤ mergeCount k n := by sorry
theorem bit0_coalesce_step3 (n : Nat) (hodd : n % 2 = 1) : collatzIter 3 n = collatzIter 3 (n - 1) ↔ n % 8 = 5 := by sorry
theorem causality_step (k n m : Nat) (h : n % (2 ^ (k + 1)) = m % (2 ^ (k + 1))) : collatzT n % (2 ^ k) = collatzT m % (2 ^ k) := by sorry
theorem causality_cone (k n m : Nat) (h : n % (2 ^ (k + 1)) = m % (2 ^ (k + 1))) : collatzIter k n % 2 = collatzIter k m % 2 := by sorry

end CollatzMergeCone
