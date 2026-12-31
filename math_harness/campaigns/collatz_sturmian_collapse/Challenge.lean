namespace CollatzSturmian

/-- Word-concatenation affine parameters `(L, O, B)` for a binary parity word `w : List Bool`
    (`true` = odd step, `false` = even step):
    `D(L, O) = 2^L - 3^O`, and `B(u ++ v) = 3^(O v) * B(u) + 2^(L u) * B(v)`. -/
def wordD (L O : Nat) : Int := (2 : Int) ^ L - (3 : Int) ^ O

/-- Concatenation law on `(L, O, B)` triples:
    `concatParams (L1, O1, B1) (L2, O2, B2) = (L1 + L2, O1 + O2, 3^O2 * B1 + 2^L1 * B2)`. -/
def concatL (L1 L2 : Nat) : Nat := L1 + L2
def concatO (O1 O2 : Nat) : Nat := O1 + O2
def concatB (L1 O2 : Nat) (B1 B2 : Int) : Int :=
  (3 : Int) ^ O2 * B1 + (2 : Int) ^ L1 * B2

/-- Cross-determinant `Δ(u, v) = D(u) * B(v) - D(v) * B(u)`. -/
def crossDet (L1 O1 L2 O2 : Nat) (B1 B2 : Int) : Int :=
  wordD L1 O1 * B2 - wordD L2 O2 * B1

theorem wordD_concat (L1 O1 L2 O2 : Nat) : wordD (L1 + L2) (O1 + O2) = (3 : Int) ^ O2 * wordD L1 O1 + (2 : Int) ^ L1 * wordD L2 O2 := by sorry
theorem crossDet_base : crossDet 1 0 1 1 0 1 = 1 := by sorry
theorem crossDet_step_left (L1 O1 L2 O2 : Nat) (B1 B2 : Int) : crossDet L1 O1 (L1 + L2) (O1 + O2) B1 (concatB L1 O2 B1 B2) = (2 : Int) ^ L1 * crossDet L1 O1 L2 O2 B1 B2 := by sorry
theorem crossDet_step_right (L1 O1 L2 O2 : Nat) (B1 B2 : Int) : crossDet (L1 + L2) (O1 + O2) L2 O2 (concatB L1 O2 B1 B2) B2 = (3 : Int) ^ O2 * crossDet L1 O1 L2 O2 B1 B2 := by sorry
theorem collapse_1swap (L1 O1 L2 O2 : Nat) (B1 B2 delta : Int) : wordD L1 O1 * (concatB L1 O2 B1 B2 + delta) = wordD (L1 + L2) (O1 + O2) * B1 + (2 : Int) ^ L1 * crossDet L1 O1 L2 O2 B1 B2 + wordD L1 O1 * delta := by sorry

end CollatzSturmian
