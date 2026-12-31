/-!
# Stern–Brocot Determinant Invariant & 1-Swap Collapsing Identity (Tracks 37 & 39)

Self-contained, zero-Mathlib core Lean 4.37.1 formalization over signed integers (`Int`),
covering both the `3n + 1` (`D > 0`) and `3n - 1` (`D < 0`) regimes:
1. `wordD_concat`: affine denominator concatenation identity for `D(L, O) = 2^L - 3^O`.
2. `crossDet_base`: base determinant `Δ("0", "1") = 1`.
3. `crossDet_step_left`: Stern–Brocot left step `(u, v) ↦ (u, uv)` scales `Δ` by `2^L1`.
4. `crossDet_step_right`: Stern–Brocot right step `(u, v) ↦ (uv, v)` scales `Δ` by `3^O2`.
5. `collapse_1swap`: exact 1-swap collapsing identity reducing `D(u) * (B(uv) + δ)` mod `D(uv)`
   to the 3-term `S`-unit expression `2^L1 * Δ(u, v) + D(u) * δ`.
-/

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

theorem wordD_concat (L1 O1 L2 O2 : Nat) : wordD (L1 + L2) (O1 + O2) = (3 : Int) ^ O2 * wordD L1 O1 + (2 : Int) ^ L1 * wordD L2 O2 := by
  unfold wordD
  rw [Int.pow_add, Int.pow_add, Int.mul_sub, Int.mul_sub]
  rw [Int.mul_comm ((3 : Int) ^ O2) ((2 : Int) ^ L1)]
  rw [Int.mul_comm ((3 : Int) ^ O2) ((3 : Int) ^ O1)]
  omega

theorem crossDet_base : crossDet 1 0 1 1 0 1 = 1 := by
  decide

theorem crossDet_step_left (L1 O1 L2 O2 : Nat) (B1 B2 : Int) : crossDet L1 O1 (L1 + L2) (O1 + O2) B1 (concatB L1 O2 B1 B2) = (2 : Int) ^ L1 * crossDet L1 O1 L2 O2 B1 B2 := by
  unfold crossDet concatB
  rw [wordD_concat, Int.mul_add, Int.add_mul, Int.mul_sub]
  rw [Int.mul_left_comm (wordD L1 O1) ((3 : Int) ^ O2) B1]
  rw [Int.mul_left_comm (wordD L1 O1) ((2 : Int) ^ L1) B2]
  rw [Int.mul_assoc ((3 : Int) ^ O2) (wordD L1 O1) B1]
  rw [Int.mul_assoc ((2 : Int) ^ L1) (wordD L2 O2) B1]
  omega

theorem crossDet_step_right (L1 O1 L2 O2 : Nat) (B1 B2 : Int) : crossDet (L1 + L2) (O1 + O2) L2 O2 (concatB L1 O2 B1 B2) B2 = (3 : Int) ^ O2 * crossDet L1 O1 L2 O2 B1 B2 := by
  unfold crossDet concatB
  rw [wordD_concat, Int.add_mul, Int.mul_add, Int.mul_sub]
  rw [Int.mul_assoc ((3 : Int) ^ O2) (wordD L1 O1) B2]
  rw [Int.mul_assoc ((2 : Int) ^ L1) (wordD L2 O2) B2]
  rw [Int.mul_left_comm (wordD L2 O2) ((3 : Int) ^ O2) B1]
  rw [Int.mul_left_comm (wordD L2 O2) ((2 : Int) ^ L1) B2]
  omega

theorem collapse_1swap (L1 O1 L2 O2 : Nat) (B1 B2 delta : Int) : wordD L1 O1 * (concatB L1 O2 B1 B2 + delta) = wordD (L1 + L2) (O1 + O2) * B1 + (2 : Int) ^ L1 * crossDet L1 O1 L2 O2 B1 B2 + wordD L1 O1 * delta := by
  have h : wordD L1 O1 * concatB L1 O2 B1 B2 - wordD (L1 + L2) (O1 + O2) * B1 =
      (2 : Int) ^ L1 * crossDet L1 O1 L2 O2 B1 B2 :=
    crossDet_step_left L1 O1 L2 O2 B1 B2
  rw [Int.mul_add]
  omega

end CollatzSturmian
