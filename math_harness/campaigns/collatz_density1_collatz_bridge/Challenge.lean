import Init

namespace CollatzDensity1Bridge

def collatz (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def collatzMinus (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n - 1

def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iter f k (f n)

def Reaches (f : Nat → Nat) (target n : Nat) : Prop :=
  ∃ k, iter f k n = target

def ReachesBelow (f : Nat → Nat) (M n : Nat) : Prop :=
  ∃ k, iter f k n < M

def IsPeriodic (f : Nat → Nat) (x : Nat) : Prop :=
  ∃ j, 0 < j ∧ iter f j x = x

def OddN (n : Nat) : Prop := n % 2 = 1

def v2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n % 2 = 0 then 1 + v2Aux fuel (n / 2) else 0

def v2 (n : Nat) : Nat := v2Aux n n

def syr (n : Nat) : Nat :=
  (3 * n + 1) / 2 ^ v2 (3 * n + 1)

def valSum : List Nat → Nat
  | [] => 0
  | a :: w => a + valSum w

def invStepRel (a R x : Nat) : Prop :=
  0 < a ∧ OddN x ∧ 3 * x + 1 = 2 ^ a * R

def AdmissibleFrom (R : Nat) : List Nat → Nat → Prop
  | [], x => R = x
  | a :: w, x => ∃ u, invStepRel a R u ∧ AdmissibleFrom u w x

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

def ZeroDensity (E : Nat → Prop) : Prop :=
  ∀ d, 0 < d → ∃ N0, ∀ N, N0 ≤ N →
    ∀ L : List Nat, L.Nodup → (∀ x ∈ L, x < N ∧ E x) → d * L.length < N

def PosLowerDensity (S : Nat → Prop) : Prop :=
  ∃ c N0, 0 < c ∧ ∀ N, N0 ≤ N →
    ∃ L : List Nat, L.Nodup ∧ (∀ x ∈ L, x < N ∧ S x) ∧ N ≤ c * L.length

theorem three_pow_succ_not_dvd_four_pow_sub_one (q c : Nat) (hc : 0 < c) (hcq : c < 3 ^ q) :
    ¬ (3 ^ (q + 1) ∣ 4 ^ c - 1) := by
  sorry

theorem repunit_hits_all_mod_three_pow (c a q r : Nat) (hc : c % 3 = 1) :
    ∃ v, a ≤ v ∧ v < a + 3 ^ q ∧ ((4 ^ v * c - 1) / 3) % (3 ^ q) = r % (3 ^ q) := by
  sorry

theorem isPeriodic_eq_of_image_eq (f : Nat → Nat) (x y : Nat)
    (hx : IsPeriodic f x) (hy : IsPeriodic f y) (h : f x = f y) : x = y := by
  sorry

theorem exists_nonperiodic_seed_mod_three_pow (t a q r : Nat)
    (ht : 0 < t) (h3 : t % 3 ≠ 0) (ha : 1 ≤ a) :
    ∃ M e, OddN M ∧ 0 < M ∧ ¬ IsPeriodic syr M ∧
      3 * M + 1 = 2 ^ e * t ∧ 2 ^ (2 * a) * t ≤ 3 * M + 1 ∧
      M % (3 ^ q) = r % (3 ^ q) := by
  sorry

theorem distinct_admissible_words_distinct_sources (R x : Nat) (u v : List Nat)
    (hR : 0 < R) (hodd : OddN R) (hper : ¬ IsPeriodic syr R)
    (hu : AdmissibleFrom R u x) (hv : AdmissibleFrom R v x) : u = v := by
  sorry

theorem admissible_distinct_words_distinct_endpoints (R x y : Nat) (u v : List Nat)
    (hR : 0 < R) (hodd : OddN R) (hper : ¬ IsPeriodic syr R)
    (hu : AdmissibleFrom R u x) (hv : AdmissibleFrom R v y) (huv : u ≠ v) : x ≠ y := by
  sorry

theorem exact_source_charge_bound (R X E : Nat) (W : List (List Nat))
    (hW : ∀ w ∈ W, valSum w ≤ E ∧ ∃ x, X ≤ x ∧ AdmissibleFrom R w x) :
    X * sumNat (W.map (fun w => 3 ^ w.length * 2 ^ (E - valSum w))) ≤ R * 2 ^ E * W.length := by
  sorry

theorem posLowerDensity_not_zeroDensity (S E : Nat → Prop)
    (hS : PosLowerDensity S) (hsub : ∀ n, S n → E n) : ¬ ZeroDensity E := by
  sorry

theorem density1_below_M_implies_collatz (M : Nat)
    (hPosCone : ∀ t, 0 < t → t % 3 ≠ 0 → PosLowerDensity (fun n => Reaches collatz t n))
    (hBelow : ∀ y, 0 < y → y < M → Reaches collatz 1 y)
    (hDens1 : ZeroDensity (fun n => 0 < n ∧ ¬ ReachesBelow collatz M n)) :
    ∀ x, 0 < x → Reaches collatz 1 x := by
  sorry

theorem collatzMinus_three_basins_disjoint (n : Nat) :
    (Reaches collatzMinus 1 n → ¬ Reaches collatzMinus 5 n ∧ ¬ Reaches collatzMinus 17 n) ∧
    (Reaches collatzMinus 5 n → ¬ Reaches collatzMinus 17 n) := by
  sorry

theorem collatzMinus_not_density1_reaches_one
    (hPosConeMinus : ∀ t, 0 < t → t % 3 ≠ 0 → PosLowerDensity (fun n => Reaches collatzMinus t n)) :
    ¬ ZeroDensity (fun n => 0 < n ∧ ¬ Reaches collatzMinus 1 n) := by
  sorry

end CollatzDensity1Bridge
