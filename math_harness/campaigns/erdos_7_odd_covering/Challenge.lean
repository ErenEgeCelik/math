namespace Erdos7

abbrev Cong := Nat × Nat

def hits (c : Cong) (x : Nat) : Bool :=
  decide (x % c.2 = c.1 % c.2)

def coveredBy : List Cong → Nat → Bool
  | [], _ => false
  | c :: cs, x => hits c x || coveredBy cs x

def countPred (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countPred p n + if p n then 1 else 0

def countCovered (cs : List Cong) (N : Nat) : Nat :=
  countPred (coveredBy cs) N

def sumCap : List Cong → Nat → Nat
  | [], _ => 0
  | c :: cs, M => M / c.2 + sumCap cs M

def ValidFor (M : Nat) : List Cong → Prop
  | [] => True
  | c :: cs => 0 < c.2 ∧ c.2 ∣ M ∧ ValidFor M cs

def pool315 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : List Cong :=
  [(a1, 3), (a2, 5), (a3, 7), (a4, 9), (a5, 15), (a6, 21),
   (a7, 35), (a8, 45), (a9, 63), (a10, 105), (a11, 315)]

theorem countCovered_single_le (a m M : Nat) (hm : 0 < m) (hdvd : m ∣ M) :
    countCovered [(a, m)] M ≤ M / m := by sorry

theorem countCovered_union_le (cs : List Cong) (M : Nat) (hvalid : ValidFor M cs) :
    countCovered cs M ≤ sumCap cs M := by sorry

theorem covering_reciprocal_obstruction (cs : List Cong) (M : Nat)
    (hvalid : ValidFor M cs) (hcov : countCovered cs M = M) :
    M ≤ sumCap cs M := by sorry

theorem pool_315_impossible (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) :
    ¬ (∀ x : Nat, coveredBy (pool315 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) x = true) := by sorry

end Erdos7
