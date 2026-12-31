/- Frozen standalone challenge for Campaign #11 (collatz_sturmian_collision).
   Pure core `import Init`. 11 target theorems cleared by blind critic PASS. -/
import Init

namespace SingleRunLaurent

abbrev Word := List Bool

def twos (w : Word) : Nat := 2 ^ w.length

def threes : Word → Nat
  | [] => 1
  | a :: w => (if a then 3 else 1) * threes w

def B : Word → Nat
  | [] => 0
  | a :: w => (if a then threes w else 0) + 2 * B w

def Reject (w : Word) : Prop := ¬ (twos w - threes w ∣ B w)
def Cuts (w : Word) : Prop := ∀ u v : Word, w = u ++ v → Reject (v ++ u)

end SingleRunLaurent

namespace SturmianCollision

abbrev Word := List Nat

def Valid (w : Word) : Prop := w ≠ [] ∧ ∀ e ∈ w, 0 < e

def E (w : Word) : Nat := w.sum
def B : Word → Nat
  | [] => 0
  | e :: t => 3 ^ t.length + 2 ^ e * B t

def D (w : Word) : Int := (2 : Int) ^ E w - (3 : Int) ^ w.length
def M (w : Word) : Nat := max (2 ^ E w) (3 ^ w.length)
def expand (w : Word) : List Bool :=
  (w.map fun e => true :: List.replicate (e - 1) false).flatten

def OddPos (x : Nat) : Prop := 0 < x ∧ x % 2 = 1

def Walk (d : Int) : Word → Nat → Nat → Prop
  | [], x, y => x = y
  | e :: t, x, y => ∃ z : Nat, OddPos z ∧
      3 * (x : Int) + d = (2 : Int) ^ e * (z : Int) ∧ Walk d t z y

def Cycle (d : Int) (w : Word) : Prop :=
  Valid w ∧ ∃ x : Nat, OddPos x ∧ Walk d w x x

def ReducedCycle (d : Int) (w : Word) : Prop :=
  Valid w ∧ ∃ x : Nat, OddPos x ∧ Nat.gcd x d.natAbs = 1 ∧ Walk d w x x

def rot (w : Word) (j : Nat) : Word := w.drop j ++ w.take j

def Primitive (w : Word) : Prop :=
  ∀ i j : Nat, i < w.length → j < w.length → rot w i = rot w j → i = j

def Params (L O : Nat) : Prop := 2 ≤ O ∧ O < L ∧ Nat.gcd L O = 1

def mech (L O : Nat) : Word :=
  (List.range O).map fun j => (j + 1) * L / O - j * L / O

def Sturmian (w : Word) (L O : Nat) : Prop :=
  Params L O ∧ ∃ j : Nat, j < O ∧ w = rot (mech L O) j

def Balanced (w : Word) (b : Nat) : Prop :=
  ∀ j r : Nat, j < w.length → r ≤ w.length →
    w.length * E ((rot w j).take r) ≤ E w * r + w.length * b

def ComplexityLE (w : Word) (k bound : Nat) : Prop :=
  ∃ vs : List Word, vs.length ≤ bound ∧
    ∀ j : Nat, j < w.length → (rot w j).take k ∈ vs

def Poly (w : Word) (C degree : Nat) : Prop :=
  ∀ k : Nat, 1 ≤ k → k < w.length → ComplexityLE w k (C * k ^ degree)

theorem cuts_iff_no_cycle :
  ∀ w : Word, Valid w → (SingleRunLaurent.Cuts (expand w) ↔ ¬ Cycle 1 w)
 := by
  sorry
theorem factor_collision_divisibility :
  ∀ (d : Int) (w v u₁ u₂ : Word) (i j : Nat), Cycle d w →
    i < w.length → j < w.length →
    rot w i = v ++ u₁ → rot w j = v ++ u₂ →
    D w ∣ d * ((B u₁ : Int) - (B u₂ : Int))
 := by
  sorry
theorem sturmian_factor_collision :
  ∀ (w : Word) (L O : Nat), Sturmian w L O →
    Valid w ∧ w.length = O ∧ E w = L ∧ Primitive w ∧
    ∃ (i j : Nat) (v : Word), i < O ∧ j < O ∧ i ≠ j ∧ v.length = O - 2 ∧
      rot w i = v ++ [L / O, L / O + 1] ∧
      rot w j = v ++ [L / O + 1, L / O] ∧
      (B (rot w j) : Int) - (B (rot w i) : Int) = (2 : Int) ^ (E v + L / O)
 := by
  sorry
theorem sturmian_gap_dvd :
  ∀ (d : Int) (w : Word) (L O : Nat), Sturmian w L O → Cycle d w → D w ∣ d
 := by
  sorry
theorem no_sturmian_collatz_cycle :
  ∀ (w : Word) (L O : Nat), Sturmian w L O → ¬ Cycle 1 w
 := by
  sorry
theorem sturmian_3n_minus_1_unique :
  ∀ (w : Word) (L O : Nat), Sturmian w L O →
    (Cycle (-1) w ↔ O = 2 ∧ L = 3)
 := by
  sorry
theorem sturmian_3n_pm_5_unique :
  ∀ (d : Int) (w : Word) (L O : Nat), d.natAbs = 5 → Sturmian w L O →
    (ReducedCycle d w ↔ d = 5 ∧ O = 3 ∧ L = 5)
 := by
  sorry
theorem no_sturmian_3n_pm_7 :
  ∀ (d : Int) (w : Word) (L O : Nat), d.natAbs = 7 → Sturmian w L O →
    ¬ ReducedCycle d w
 := by
  sorry
theorem signed_classification :
  ∀ (d : Int) (w : Word) (L O : Nat), (d.natAbs = 5 ∨ d.natAbs = 7) →
    Sturmian w L O → (Cycle d w ↔
      (d = 5 ∧ O = 3 ∧ L = 5) ∨ (d < 0 ∧ O = 2 ∧ L = 3))
 := by
  sorry
theorem balanced_factor_collision_bound :
  ∀ (w : Word) (b k j : Nat), Valid w → Balanced w b →
    k ≤ w.length → j < w.length →
    3 ^ (k + 1) * B ((rot w j).take (w.length - k)) ≤
      (w.length - k) * 2 ^ b * M w
 := by
  sorry
theorem complexity_gap_bridge :
  ∀ (d : Int) (w : Word) (C degree b k K : Nat),
    Cycle d w → Primitive w → Balanced w b → Poly w C degree →
    1 ≤ k → k < w.length → M w ≤ 2 ^ K * (D w).natAbs →
    d.natAbs * w.length * 2 ^ (b + K) ≤ 3 ^ (k + 1) →
    w.length ≤ C * k ^ degree
 := by
  sorry
end SturmianCollision
