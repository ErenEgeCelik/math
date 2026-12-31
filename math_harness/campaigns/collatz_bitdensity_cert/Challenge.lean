namespace CollatzBitDensity

/-- Elementary `Nat` maximum (avoids external `Max` instance dependencies). -/
def natMax (a b : Nat) : Nat :=
  if a ≤ b then b else a

/-- Single-step weighted binary lift operator at state `s`:
    `w0 s * v (next0 s) + w1 s * v (next1 s)`. -/
def stepSum (w0 w1 next0 next1 : Nat → Nat) (v : Nat → Nat) (s : Nat) : Nat :=
  w0 s * v (next0 s) + w1 s * v (next1 s)

/-- `L`-step iterated weighted sum of an operator `T`. -/
def iterSum (T : (Nat → Nat) → Nat → Nat) : Nat → (Nat → Nat) → Nat → Nat
  | 0, v, s => v s
  | L + 1, v, s => T (iterSum T L v) s

/-! ### Exact `S_3 = (Z/8Z) × {1, 3}` Collatz 2-Adic Lift Automaton (Track 5 / Track 40) -/

def certN : Nat := 16
def certD : Nat := 100
def certUa : Nat := 35
def certUb : Nat := 45
def certW0 : Nat := 855
def certW1 : Nat := 1097
def certWD : Nat := 1000
def certRnum : Nat := 99790
def certRden : Nat := 100000

/-- Positive integer Perron–Frobenius potential vector `v` on `S_3` (16 states). -/
def certV : Nat → Nat
  | 0  => 1000
  | 1  => 1074
  | 2  => 1040
  | 3  => 1091
  | 4  => 1017
  | 5  => 1073
  | 6  => 1067
  | 7  => 1098
  | 8  => 1021
  | 9  => 1078
  | 10 => 1012
  | 11 => 1100
  | 12 => 1039
  | 13 => 1039
  | 14 => 1051
  | 15 => 1109
  | _  => 1000

/-- Single compressed Collatz transition on `S_3 = (Z/8Z) × {1, 3}` from `(gi, y)`. -/
def stepState (gi y : Nat) : Nat :=
  let cp := (if y % 2 = 0 then y / 2 else (3 * y + 1) / 2) % 8
  let gp := if y % 2 = 0 then gi else 1 - gi
  gp * 8 + cp

/-- Odd-step parity bit `e_0(s, a) ∈ {0, 1}` for bit `b = 0` at state `s < 16` and lift `a < 4`. -/
def collatzE0 (s a : Nat) : Nat :=
  (s % 8 + 8 * (a % 2)) % 2

/-- Next state `ns_0(s, a) < 16` for bit `b = 0` at state `s < 16` and lift `a < 4`. -/
def collatzNext0 (s a : Nat) : Nat :=
  stepState (s / 8) (s % 8 + 8 * (a % 2))

/-- Odd-step parity bit `e_1(s, a) ∈ {0, 1}` for bit `b = 1` at state `s < 16` and lift `a < 4`. -/
def collatzE1 (s a : Nat) : Nat :=
  let g1 := (if s / 8 = 0 then 1 else 3) + 8 * (a / 2)
  (s % 8 + 8 * (a % 2) + g1) % 2

/-- Next state `ns_1(s, a) < 16` for bit `b = 1` at state `s < 16` and lift `a < 4`. -/
def collatzNext1 (s a : Nat) : Nat :=
  let g1 := (if s / 8 = 0 then 1 else 3) + 8 * (a / 2)
  stepState (s / 8) (s % 8 + 8 * (a % 2) + g1)

def weightOfBit (e : Nat) : Nat :=
  if e = 1 then certW1 else certW0

def collatzW0 (u a s : Nat) : Nat :=
  (certD - u) * weightOfBit (collatzE0 s a)

def collatzW1 (u a s : Nat) : Nat :=
  u * weightOfBit (collatzE1 s a)

def collatzActionStep (u a : Nat) (v : Nat → Nat) (s : Nat) : Nat :=
  stepSum (collatzW0 u a) (collatzW1 u a) (fun x => collatzNext0 x a) (fun x => collatzNext1 x a) v s

/-- Adversarial 1-step tilted Perron–Frobenius operator on `S_3` at bit-density `p = u / 100`:
    maximizes over all 4 2-adic lifts `a ∈ {0, 1, 2, 3}`. -/
def collatzMaxStep (u : Nat) (v : Nat → Nat) (s : Nat) : Nat :=
  natMax
    (natMax (collatzActionStep u 0 v s) (collatzActionStep u 1 v s))
    (natMax (collatzActionStep u 2 v s) (collatzActionStep u 3 v s))

theorem tilted_iter_bound (N R_num R_den : Nat) (T : (Nat → Nat) → Nat → Nat) (v : Nat → Nat) (h_mono : ∀ f g : Nat → Nat, (∀ x, x < N → f x ≤ g x) → (∀ s, s < N → T f s ≤ T g s)) (h_scale : ∀ (c : Nat) (f : Nat → Nat) (s : Nat), s < N → T (fun x => c * f x) s = c * T f s) (h_step : ∀ s, s < N → T v s * R_den ≤ R_num * v s) : ∀ (L s : Nat), s < N → iterSum T L v s * (R_den ^ L) ≤ (R_num ^ L) * v s := by sorry

theorem stepSum_tilted_iter_bound (N R_num R_den : Nat) (w0 w1 next0 next1 v : Nat → Nat) (h_closed : ∀ s, s < N → next0 s < N ∧ next1 s < N) (h_step : ∀ s, s < N → stepSum w0 w1 next0 next1 v s * R_den ≤ R_num * v s) : ∀ (L s : Nat), s < N → iterSum (stepSum w0 w1 next0 next1) L v s * (R_den ^ L) ≤ (R_num ^ L) * v s := by sorry

theorem strict_contraction_of_lt (R_num R_den L : Nat) (h_lt : R_num < R_den) (hL : 1 ≤ L) : R_num ^ L < R_den ^ L := by sorry

theorem interval_convex_bound (D u_a u_b u A B M : Nat) (hu_a : u_a ≤ u) (hu_b : u ≤ u_b) (hD : u_b ≤ D) (ha : (D - u_a) * A + u_a * B ≤ M) (hb : (D - u_b) * A + u_b * B ≤ M) : (D - u) * A + u * B ≤ M := by sorry

theorem cert_all_pos : ∀ s, s < certN → 0 < certV s := by sorry

theorem cert_ratio_lt : certRnum < certRden := by sorry

theorem cert_contraction : ∀ u s, certUa ≤ u → u ≤ certUb → s < certN → collatzMaxStep u certV s ≤ certRnum * certV s := by sorry

theorem collatz_bitdensity_exp_decay (u L s : Nat) (hua : certUa ≤ u) (hub : u ≤ certUb) (hs : s < certN) : iterSum (collatzMaxStep u) L certV s ≤ (certRnum ^ L) * certV s ∧ (1 ≤ L → iterSum (collatzMaxStep u) L certV s < (certRden ^ L) * certV s) := by sorry

end CollatzBitDensity
