import Init

namespace Erdos273Smooth

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def IsSevenSmooth (n : Nat) : Prop :=
  ∃ a b c d, n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d

def InEven7Box (A B C D n : Nat) : Prop :=
  ∃ a b c d, 1 ≤ a ∧ a < A ∧ b < B ∧ c < C ∧ d < D ∧
    n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d

def IsErdos273Modulus (m : Nat) : Prop :=
  4 ≤ m ∧ IsPrime (m + 1)

def IsCoveringSystem (S : List (Nat × Nat)) : Prop :=
  (∀ p ∈ S, 0 < p.2) ∧
  (S.map Prod.snd).Nodup ∧
  ∀ n : Nat, ∃ p ∈ S, n % p.2 = p.1 % p.2

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

def coveredBy (Core : List (Nat × Nat)) (n : Nat) : Bool :=
  Core.any (fun p => decide (n % p.2 = p.1 % p.2))

def uncovList (Core : List (Nat × Nat)) (Lh par : Nat) : List Nat :=
  (List.range Lh).filter (fun x => !coveredBy Core (2 * x + par))

def maxHit (E : List Nat) (gh : Nat) : Nat :=
  (List.range gh).foldl
    (fun best r => Nat.max best (E.filter (fun x => x % gh == r)).length) 0

def mxVal (E : List Nat) (g : Nat) : Nat :=
  (g / 2) * maxHit E (g / 2)

theorem erdos273_modulus_even (m : Nat) (hm : IsErdos273Modulus m) :
    m % 2 = 0 := by
  sorry

theorem covering_reciprocal_sum_ge_one (S : List (Nat × Nat)) (M : Nat)
    (hcov : IsCoveringSystem S)
    (hdvd : ∀ p ∈ S, p.2 ∣ M) :
    M ≤ sumNat (S.map (fun p => M / p.2)) := by
  sorry

theorem selfridge_p3_covering_exists :
    ∃ S, IsCoveringSystem S ∧ ∀ p ∈ S, 2 ≤ p.2 ∧ IsPrime (p.2 + 1) ∧ IsSevenSmooth p.2 := by
  sorry

theorem seven_smooth_box_tail_bound (T : List Nat) (M : Nat)
    (hnd : T.Nodup)
    (hmem : ∀ n ∈ T, n % 2 = 0 ∧ IsSevenSmooth n ∧ ¬ InEven7Box 10 6 4 4 n)
    (hdvd : ∀ n ∈ T, n ∣ M) :
    16 * 2 ^ 10 * 3 ^ 6 * 5 ^ 4 * 7 ^ 4 * sumNat (T.map (fun n => M / n)) ≤
      35 * M * (2 * 3 ^ 6 * 5 ^ 4 * 7 ^ 4 + 2 ^ 10 * 5 ^ 4 * 7 ^ 4 +
                2 ^ 10 * 3 ^ 6 * 7 ^ 4 + 2 ^ 10 * 3 ^ 6 * 5 ^ 4) := by
  sorry

theorem parity_dual_covering_ineq
    (Core BoxRest TailRest : List (Nat × Nat)) (Lh M a b : Nat)
    (hLh : 0 < Lh)
    (hLM : 2 * Lh ∣ M)
    (hcov : IsCoveringSystem (Core ++ BoxRest ++ TailRest))
    (hCoreDvd : ∀ p ∈ Core, p.2 ∣ 2 * Lh)
    (hBoxEven : ∀ p ∈ BoxRest, p.2 % 2 = 0)
    (hDvdM : ∀ p ∈ BoxRest ++ TailRest, p.2 ∣ M) :
    let L := 2 * Lh
    let E0 := uncovList Core Lh 0
    let E1 := uncovList Core Lh 1
    M * (a * E0.length + b * E1.length) ≤
      sumNat (BoxRest.map (fun p =>
        let g := Nat.gcd p.2 L
        (M / p.2) * Nat.max (2 * a * mxVal E0 g) (2 * b * mxVal E1 g))) +
      L * Nat.max a b * sumNat (TailRest.map (fun p => M / p.2)) := by
  sorry

theorem no_7smooth_erdos273_covering (S : List (Nat × Nat))
    (hcov : IsCoveringSystem S)
    (h273 : ∀ p ∈ S, IsErdos273Modulus p.2)
    (hsm : ∀ p ∈ S, IsSevenSmooth p.2) : False := by
  sorry

end Erdos273Smooth
