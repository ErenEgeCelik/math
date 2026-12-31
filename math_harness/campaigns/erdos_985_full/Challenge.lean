namespace Erdos985Full

theorem powMod_zero (b m : Nat) : powMod b 0 m = 1 % m := by sorry
theorem primRoot_cert_lt (p q : Nat) (fs : List Nat) (h : isPrimRootCert p q fs = true) : q < p := by sorry
theorem primRoot_cert_prime_q (p q : Nat) (fs : List Nat) (h : isPrimRootCert p q fs = true) : isPrimeCheck q = true := by sorry
theorem primRoot_cert_fermat (p q : Nat) (fs : List Nat) (h : isPrimRootCert p q fs = true) : powMod q (p - 1) p = 1 := by sorry
theorem certified_of_range_covered (lo hi : Nat) (ws : List (Nat × Nat × List Nat)) (hcov : allOddPrimesInRangeCovered lo hi ws = true) (p : Nat) (hlo : lo ≤ p) (hhi : p ≤ hi) (hodd : p % 2 = 1) (hprime : isPrimeCheck p = true) : ∃ q fs, isPrimRootCert p q fs = true := by sorry
theorem range_glue (a b c : Nat) (ws1 ws2 : List (Nat × Nat × List Nat)) (h1 : allOddPrimesInRangeCovered a b ws1 = true) (h2 : allOddPrimesInRangeCovered (b + 1) c ws2 = true) : ∀ p, a ≤ p → p ≤ c → p % 2 = 1 → isPrimeCheck p = true → ∃ q fs, isPrimRootCert p q fs = true := by sorry
theorem erdos985_range_1 : allOddPrimesInRangeCovered 3 300 witnesses_1 = true := by sorry
theorem erdos985_range_2 : allOddPrimesInRangeCovered 301 650 witnesses_2 = true := by sorry
theorem erdos985_range_3 : allOddPrimesInRangeCovered 651 1050 witnesses_3 = true := by sorry
theorem erdos985_range_4 : allOddPrimesInRangeCovered 1051 1450 witnesses_4 = true := by sorry
theorem erdos985_range_5 : allOddPrimesInRangeCovered 1451 1900 witnesses_5 = true := by sorry
theorem erdos985_range_6 : allOddPrimesInRangeCovered 1901 2350 witnesses_6 = true := by sorry
theorem erdos985_range_7 : allOddPrimesInRangeCovered 2351 2791 witnesses_7 = true := by sorry
theorem erdos985_all_odd_primes_le_2791 : ∀ p, 3 ≤ p → p ≤ 2791 → p % 2 = 1 → isPrimeCheck p = true → ∃ q fs, isPrimRootCert p q fs = true := by sorry

end Erdos985Full
