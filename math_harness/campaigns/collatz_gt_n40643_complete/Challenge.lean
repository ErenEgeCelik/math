import Init

namespace GtN40643

def betaW : List Nat → Nat
  | [] => 0
  | e :: w => e + betaW w

def dateAt (w : List Nat) (i : Nat) : Nat :=
  betaW (w.take i)

def OddN (x : Nat) : Prop := x % 2 = 1

def syrStep (x e z : Nat) : Prop :=
  OddN x ∧ 0 < e ∧ OddN z ∧ 3 * x + 1 = 2 ^ e * z

def Run (x : Nat) : List Nat → Nat → Prop
  | [], z => x = z ∧ OddN x
  | e :: w, z => ∃ u, syrStep x e u ∧ Run u w z

def Lock (p c x y : Nat) : Prop :=
  c * (y + 1) = p * (x + 1)

def orbitAt (x : Nat) : List Nat → Nat → Nat
  | [], _ => x
  | _, 0 => x
  | e :: w, i + 1 => orbitAt ((3 * x + 1) / 2 ^ e) w i

def rawAt (x : Nat) (w : List Nat) (i : Nat) : Nat :=
  2 ^ dateAt w i * orbitAt x w i

def t2Host : List Nat → List Nat
  | [] => []
  | s :: rest => List.replicate s 1 ++ [1, 1, 1, 8, 1] ++ t2Host rest

def t2Visitor : List Nat → List Nat
  | [] => []
  | s :: rest => List.replicate s 1 ++ [3, 2, 2, 2, 3] ++ t2Visitor rest

def host89 : List (Bool × Nat) → List Nat
  | [] => []
  | (b, s) :: rest => List.replicate s 1 ++ [1, 1, 1, if b then 9 else 8, 1] ++ host89 rest

def vis19 : List (Bool × Nat) → List Nat
  | [] => []
  | (b, s) :: rest =>
      List.replicate s 1 ++ (if b then [2, 2, 3, 3, 3] else [2, 2, 3, 1, 4]) ++ vis19 rest

def altHostAux : Bool → List Nat → List Nat
  | _, [] => []
  | false, s :: rest => List.replicate s 1 ++ [1, 1, 1, 8, 1, 1] ++ altHostAux true rest
  | true, s :: rest => List.replicate s 1 ++ [1, 1, 9, 1, 1, 1] ++ altHostAux false rest

def altVisAux : Bool → List Nat → List Nat
  | _, [] => []
  | false, s :: rest => List.replicate s 1 ++ [2, 2, 2, 1, 3, 2] ++ altVisAux true rest
  | true, s :: rest => List.replicate s 1 ++ [4, 2, 1, 1, 2, 5] ++ altVisAux false rest

def altHost (slacks : List Nat) : List Nat := altHostAux false slacks
def altVis (slacks : List Nat) : List Nat := altVisAux false slacks

def finalLag (n : Nat) : Nat := if n % 2 = 0 then 3 else 2
def finalDen (n : Nat) : Nat := if n % 2 = 0 then 72 else 36

theorem t2_schedule_date_identity (slacks : List Nat) (i : Nat)
    (hi : i + 4 ≤ (t2Host slacks).length) :
    1536 * 2 ^ dateAt (t2Host slacks) i
      + 128 * 2 ^ dateAt (t2Host slacks) (i + 1)
      + 32 * 2 ^ dateAt (t2Host slacks) (i + 2)
      + 8 * 2 ^ dateAt (t2Host slacks) (i + 3)
      + 3 * 2 ^ dateAt (t2Host slacks) (i + 4)
      = 1016 * 2 ^ dateAt (t2Visitor slacks) (i + 1) := by
  sorry

theorem t2_schedule_div_127 (slacks : List Nat) (i : Nat)
    (hi : i + 4 ≤ (t2Host slacks).length) :
    127 ∣ 1536 * 2 ^ dateAt (t2Host slacks) i
      + 128 * 2 ^ dateAt (t2Host slacks) (i + 1)
      + 32 * 2 ^ dateAt (t2Host slacks) (i + 2)
      + 8 * 2 ^ dateAt (t2Host slacks) (i + 3)
      + 3 * 2 ^ dateAt (t2Host slacks) (i + 4) := by
  sorry

theorem t2_schedule_raw_orbit_identity (slacks : List Nat) (x0 xend R : Nat)
    (hRun : Run x0 (t2Host slacks) xend)
    (hTrail : Run xend [1, 1, 1] R) :
    ∃ y0 yend,
      OddN y0 ∧ 0 < y0 ∧ Lock 7 8 x0 y0 ∧
      Run y0 (t2Visitor slacks) yend ∧
      OddN yend ∧ 0 < yend ∧ Lock 7 8 xend yend ∧
      ∀ i, i + 4 ≤ (t2Host slacks).length →
        1536 * rawAt x0 (t2Host slacks) i
          + 128 * rawAt x0 (t2Host slacks) (i + 1)
          + 32 * rawAt x0 (t2Host slacks) (i + 2)
          + 8 * rawAt x0 (t2Host slacks) (i + 3)
          + 3 * rawAt x0 (t2Host slacks) (i + 4)
          = 1016 * rawAt y0 (t2Visitor slacks) (i + 1) := by
  sorry

theorem t2_schedule_degree_lt_4_impossible
    (c0 c1 c2 c3 D : Int) (shiftH shiftV : Nat) (hD : D ≠ 0) :
    ¬ (∀ (slacks : List Nat) (i : Nat),
      i + shiftH + 4 ≤ (t2Host slacks).length →
      i + shiftV + 1 ≤ (t2Visitor slacks).length →
      c0 * (2 ^ dateAt (t2Host slacks) (i + shiftH) : Int)
        + c1 * (2 ^ dateAt (t2Host slacks) (i + shiftH + 1) : Int)
        + c2 * (2 ^ dateAt (t2Host slacks) (i + shiftH + 2) : Int)
        + c3 * (2 ^ dateAt (t2Host slacks) (i + shiftH + 3) : Int)
        = D * (2 ^ dateAt (t2Visitor slacks) (i + shiftV) : Int)) := by
  sorry

theorem cover_19_24_arbitrary_padded_89 (steps : List (Bool × Nat)) (x0 xend R : Nat)
    (hRun : Run x0 (host89 steps) xend)
    (hDiv3 : 3 ∣ x0 + 1)
    (hTrail : Run xend [1, 1, 1] R) :
    ∃ y0 yend,
      OddN y0 ∧ 0 < y0 ∧ Lock 19 24 x0 y0 ∧
      Run y0 (vis19 steps) yend ∧
      OddN yend ∧ 0 < yend ∧ Lock 19 24 xend yend ∧
      betaW (vis19 steps) = betaW (host89 steps) ∧
      (vis19 steps).length = (host89 steps).length := by
  sorry

theorem cover_25_72_alternating_89 (slacks : List Nat) (x0 xend R : Nat)
    (hRun : Run x0 (altHost slacks) xend)
    (hDiv9 : 9 ∣ x0 + 1)
    (hTrail : Run xend (List.replicate (finalLag slacks.length) 1) R) :
    ∃ y0 yend,
      OddN y0 ∧ 0 < y0 ∧ Lock 25 72 x0 y0 ∧
      Run y0 (altVis slacks) yend ∧
      OddN yend ∧ 0 < yend ∧ Lock 25 (finalDen slacks.length) xend yend ∧
      (altVis slacks).length = (altHost slacks).length ∧
      betaW (altVis slacks) + 3 = betaW (altHost slacks) + finalLag slacks.length ∧
      72 * 2 ^ betaW (altVis slacks) * (yend + 1)
        = 25 * 2 ^ betaW (altHost slacks) * (xend + 1) := by
  sorry

end GtN40643
