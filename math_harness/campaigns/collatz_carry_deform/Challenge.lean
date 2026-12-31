namespace CarryDeform

theorem three_mul_add_one_eq_two_Tr_add_cr (r n : Nat) (hodd : n % 2 = 1) : 3 * n + 1 = 2 * Tr r n + cr r n := by sorry
theorem two_pow_succ_dvd_cr (r n : Nat) : 2 ^ (r + 1) ∣ cr r n := by sorry
theorem Tr_zero_lt_pow (n L : Nat) (h : n < 2 ^ L) : Tr 0 n < 2 ^ L := by sorry
theorem Tr_one_lt_pow (n L : Nat) (h : n < 2 ^ L) : Tr 1 n < 2 ^ L := by sorry
theorem cr_nMin (r : Nat) : cr r (nMin r) = 2 ^ (r + 1) := by sorry
theorem Tr_even_nMin (k : Nat) : Tr (2 * k) (nMin (2 * k)) = 4 ^ k := by sorry
theorem Tr_odd_nMin (k : Nat) : Tr (2 * k + 1) (nMin (2 * k + 1)) = 0 := by sorry
theorem nMin_le_of_cr_pos (r n : Nat) (hodd : n % 2 = 1) (hpos : 0 < cr r n) : nMin r ≤ n := by sorry
theorem cycle_push_out (r : Nat) (C : List Nat) (_hC : IsCycle r C) (x : Nat) (hx : x ∈ C) (hodd : x % 2 = 1) (hpos : 0 < cr r x) : nMin r ≤ listMax C := by sorry

end CarryDeform
