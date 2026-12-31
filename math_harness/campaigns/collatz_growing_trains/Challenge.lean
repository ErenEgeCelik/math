import Std

namespace GrowingTrains

def betaW : List Nat → Nat
  | [] => 0
  | e :: w => e + betaW w

def rW : List Nat → Nat
  | [] => 0
  | e :: w => 3 ^ w.length + 2 ^ e * rW w

def OddN (x : Nat) := x % 2 = 1

def syrStep (x e z : Nat) : Prop :=
  OddN x ∧ 0 < e ∧ OddN z ∧ 3 * x + 1 = 2 ^ e * z

def Run (x : Nat) : List Nat → Nat → Prop
  | [], z => x = z ∧ OddN x
  | e :: w, z => ∃ u, syrStep x e u ∧ Run u w z

def Lock (p c x y : Nat) := c * (y + 1) = p * (x + 1)

def A (a : Nat) := 2 ^ (a - 1) - 1

def E (a ap p d k n : Nat) (w : List Nat) :=
  3 ^ n * (p * A a + d * 3 ^ k) = d * 2 ^ (ap - 1) * (2 ^ betaW w + rW w)

structure Block (m k a x t u X Z R : Nat) : Prop where
  shared : Run x (List.replicate m 1) t
  last : Run t (List.replicate k 1) u
  exit : syrStep u a X
  first : syrStep X 1 Z
  more : Run Z (List.replicate k 1) R

def Rides (m p c x t Z : Nat) (word : List Nat) :=
  ∃ y v z, OddN y ∧ 0 < y ∧ Lock p c x y ∧
    Run y (List.replicate m 1) v ∧ Lock p c t v ∧ Run v word z ∧
    OddN z ∧ 0 < z ∧ Lock p c Z z

theorem wordEq {x z : Nat} {w : List Nat} (h : Run x w z) :
    3 ^ w.length * x + rW w = 2 ^ betaW w * z := by sorry

theorem onesDiv {x z m : Nat} (h : Run x (List.replicate m 1) z) :
    2 ^ (m + 1) ∣ x + 1 := by sorry

theorem sizeBound {a ap p d k n : Nat} {w : List Nat}
    (hap : 2 ≤ ap) (hw : ∀ e ∈ w, 0 < e) (hlen : w.length = k + n)
    (he : E a ap p d k n w) : d * 3 ^ k ≤ p * A a := by sorry

theorem exitTwo {ap p d k n : Nat} {w : List Nat}
    (hap : 2 ≤ ap) (hw : ∀ e ∈ w, 0 < e) (hlen : w.length = k + n)
    (he : E 2 ap p d k n w) : d * 2 ^ k ≤ p := by sorry

theorem theoremE {a ap p d k n j x y u X Z v z : Nat} {w : List Nat}
    (ha : 2 ≤ a) (hap : 2 ≤ ap) (hlen : w.length = k + n)
    (lag : ap + betaW w = a + n + j)
    (ride : Lock p (d * 2 ^ k) x y) (h : Run x (List.replicate k 1) u)
    (step : syrStep u a X) (next : Run X (List.replicate n 1) Z)
    (leave : syrStep y ap v) (tail : Run v w z) :
    Lock p (d * 2 ^ j) Z z ↔ E a ap p d k n w := by sorry

theorem realize {x z : Nat} {w : List Nat} (hz : OddN z)
    (hw : ∀ e ∈ w, 0 < e) (h : 3 ^ w.length * x + rW w = 2 ^ betaW w * z) :
    Run x w z := by sorry

theorem transitionIff {a ap p d k n j x y u X Z R : Nat} {w : List Nat}
    (ha : 2 ≤ a) (hap : 2 ≤ ap) (hp : 0 < p) (hd : 0 < d)
    (hc : Nat.Coprime d 2) (hw : ∀ e ∈ w, 0 < e)
    (hlen : w.length = k + n) (lag : ap + betaW w = a + n + j)
    (ride : Lock p (d * 2 ^ k) x y) (h : Run x (List.replicate k 1) u)
    (step : syrStep u a X) (next : Run X (List.replicate n 1) Z)
    (more : Run Z (List.replicate j 1) R) (reduced : Nat.Coprime d p) :
    E a ap p d k n w ↔
      ∃ z, OddN z ∧ 0 < z ∧ Lock p (d * 2 ^ j) Z z ∧ Run y (ap :: w) z := by sorry

theorem ride7at8 {m x t u X Z R : Nat}
    (b : Block m 3 8 x t u X Z R) :
    Rides m 7 8 x t Z [3, 2, 2, 2, 3] := by sorry

theorem ride31at8 {m x t u X Z R : Nat}
    (b : Block m 5 8 x t u X Z R) :
    Rides m 31 32 x t Z [3, 2, 1, 1, 1, 1, 5] := by sorry

theorem ride25at9 {m x t u X Z R : Nat}
    (b : Block m 5 9 x t u X Z R) :
    Rides m 25 32 x t Z [2, 2, 2, 1, 1, 2, 5] := by sorry

theorem ride19at8 {m x t u X Z R : Nat}
    (b : Block m 3 8 x t u X Z R) (dx : 3 ∣ x + 1) :
    Rides m 19 24 x t Z [2, 2, 3, 1, 4] := by sorry

theorem ride19at9 {m x t u X Z R : Nat}
    (b : Block m 3 9 x t u X Z R) (dx : 3 ∣ x + 1) :
    Rides m 19 24 x t Z [2, 2, 3, 3, 3] := by sorry

theorem ride7at3 {m x t u X Z R : Nat}
    (b : Block m 0 3 x t u X Z R) (dx : 9 ∣ x + 1) :
    Rides m 7 9 x t Z [2, 2] := by sorry

theorem adjacentFour {p d k j ap n : Nat} {w : List Nat}
    (cheap : p < d * 2 ^ k) (hap : 2 ≤ ap) (hw : ∀ e ∈ w, 0 < e)
    (hlen : w.length = j + n) (he : E 4 ap p d j n w) : j ≤ k + 1 := by sorry

theorem prefixScoreTransfer {p c Z z N0 B0 N B : Nat} (hl : Lock p c Z z) :
    (c * 2 ^ B0) * (2 ^ B * (z + 1) * 3 ^ (N0 + N)) =
    (p * 3 ^ N0) * (2 ^ (B0 + B) * (Z + 1) * 3 ^ N) := by sorry

theorem delayedJoinStrict {p c Z z N0 B0 N B : Nat}
    (hl : Lock p c Z z) (hcheap : p * 3 ^ N0 < c * 2 ^ B0) :
    2 ^ B * (z + 1) * 3 ^ (N0 + N) < 2 ^ (B0 + B) * (Z + 1) * 3 ^ N := by sorry

end GrowingTrains
