namespace Erdos7CRT

abbrev Cong := Nat × Nat

def hits (c : Cong) (x : Nat) : Bool :=
  decide (x % c.2 = c.1 % c.2)

def coveredBy : List Cong → Nat → Bool
  | [], _ => false
  | c :: cs, x => hits c x || coveredBy cs x

def coprimeTo (M x : Nat) : Bool :=
  decide (Nat.gcd x M = 1)

def countPred (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countPred p n + if p n then 1 else 0

def countCoprime (M N : Nat) : Nat :=
  countPred (coprimeTo M) N

def countCoprimeCovered (M : Nat) (cs : List Cong) (N : Nat) : Nat :=
  countPred (fun x => coprimeTo M x && coveredBy cs x) N

def hasModInvAux (m d : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => decide ((m * k) % d = 1 % d) || hasModInvAux m d k

def hasModInv (m d : Nat) : Bool :=
  hasModInvAux m d d

def findUnitDiv (q m : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 =>
    if decide (q % (d + 1) = 0) && hasModInv m (d + 1) then d + 1
    else findUnitDiv q m d

def coprimeCap (M m : Nat) : Nat :=
  let q := M / m
  let d := findUnitDiv q m q
  (q / d) * countCoprime d d

def sumCoprimeCap (M : Nat) : List Cong → Nat
  | [] => 0
  | c :: cs => coprimeCap M c.2 + sumCoprimeCap M cs

def ValidFor (M : Nat) : List Cong → Prop
  | [] => True
  | c :: cs => 0 < c.2 ∧ c.2 ∣ M ∧ ValidFor M cs

def pool945Comp (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat) : List Cong :=
  [(a1, 9), (a2, 15), (a3, 21), (a4, 27), (a5, 35), (a6, 45),
   (a7, 63), (a8, 105), (a9, 135), (a10, 189), (a11, 315), (a12, 945)]

def pool1575Comp (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat) : List Cong :=
  [(a1, 9), (a2, 15), (a3, 21), (a4, 25), (a5, 35), (a6, 45), (a7, 63),
   (a8, 75), (a9, 105), (a10, 175), (a11, 225), (a12, 315), (a13, 525), (a14, 1575)]

theorem coprime_single_le (M a m : Nat) (hm : 0 < m) (hdvd : m ∣ M) :
    countCoprimeCovered M [(a, m)] M ≤ coprimeCap M m := by sorry

theorem coprime_union_le (M : Nat) (cs : List Cong) (hvalid : ValidFor M cs) :
    countCoprimeCovered M cs M ≤ sumCoprimeCap M cs := by sorry

theorem coprime_covering_obstruction (M : Nat) (cs : List Cong)
    (hvalid : ValidFor M cs)
    (hcov : ∀ x, x < M → Nat.gcd x M = 1 → coveredBy cs x = true) :
    countCoprime M M ≤ sumCoprimeCap M cs := by sorry

theorem pool_945_coprime_impossible (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat) :
    ¬ (∀ x, x < 945 → Nat.gcd x 945 = 1 →
      coveredBy (pool945Comp a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) x = true) := by sorry

theorem pool_1575_coprime_impossible (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat) :
    ¬ (∀ x, x < 1575 → Nat.gcd x 1575 = 1 →
      coveredBy (pool1575Comp a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14) x = true) := by sorry

end Erdos7CRT
