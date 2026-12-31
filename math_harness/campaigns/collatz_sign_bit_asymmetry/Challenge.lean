namespace CollatzSignBit

theorem initS_plus_eq_minus (n : Nat) (hodd : n % 2 = 1) : initS_plus n = initS_minus n := by sorry
theorem initC_plus_eq_minus_or_two (n : Nat) (hodd : n % 2 = 1) : initC_plus n = initC_minus n ||| 2 := by sorry
theorem Tr_zero_plus_eq_minus (n : Nat) : Tr_plus 0 n = Tr_minus 0 n := by sorry
theorem three_mul_sub_one_conservation (r n : Nat) (hodd : n % 2 = 1) : 3 * n - 1 = 2 * Tr_minus r n + cr_minus r n := by sorry
theorem two_pow_succ_dvd_cr_minus (r n : Nat) : 2 ^ (r + 1) ∣ cr_minus r n := by sorry
theorem cycle_5_7_10_born_at_r2 : Tr_minus 2 5 = 7 ∧ Tr_minus 2 7 = 10 ∧ Tr_minus 2 10 = 5 := by sorry

end CollatzSignBit
