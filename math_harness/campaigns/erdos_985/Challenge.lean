namespace Erdos985

theorem powMod_zero (b m : Nat) : powMod b 0 m = 1 % m := by sorry
theorem primRoot_cert_lt (p q : Nat) (fs : List Nat) (h : isPrimRootCert p q fs = true) : q < p := by sorry
theorem primRoot_cert_prime_q (p q : Nat) (fs : List Nat) (h : isPrimRootCert p q fs = true) : isPrimeCheck q = true := by sorry
theorem primRoot_cert_fermat (p q : Nat) (fs : List Nat) (h : isPrimRootCert p q fs = true) : powMod q (p - 1) p = 1 := by sorry
theorem erdos985_complete_le_300 : allOddPrimesCovered 300 witnesses300 = true := by sorry

end Erdos985
