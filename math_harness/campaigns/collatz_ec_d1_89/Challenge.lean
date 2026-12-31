import Std

namespace EcD189

def betaW : List Nat → Nat
  | [] => 0
  | e :: w => e + betaW w

def rW : List Nat → Nat
  | [] => 0
  | e :: w => 3 ^ w.length + 2 ^ e * rW w

def OddN (x : Nat) := x % 2 = 1

def A (a : Nat) := 2 ^ (a - 1) - 1

def E (a ap p d k n : Nat) (w : List Nat) :=
  3 ^ n * (p * A a + d * 3 ^ k) = d * 2 ^ (ap - 1) * (2 ^ betaW w + rW w)

def HasD1Exit (a p k : Nat) : Prop :=
  ∃ ap n : Nat, ∃ w : List Nat,
    2 ≤ ap ∧ (∀ e ∈ w, 0 < e) ∧ w.length = k + n ∧
    ap + betaW w = a + n + k ∧ E a ap p 1 k n w

-- Each guarded declaration elaborates its statement independently of the solution.

/--
error: Proof supplied in Solution.lean.
p k : Nat
hp : 0 < p
ho : OddN p
hc : p < 2 ^ k
he : HasD1Exit 8 p k
⊢ 1 ≤ k ∧ k ≤ 11
-/
#guard_msgs in
theorem d1_k_bound_8 {p k : Nat}
    (hp : 0 < p) (ho : OddN p) (hc : p < 2 ^ k) (he : HasD1Exit 8 p k) :
    1 ≤ k ∧ k ≤ 11 := by
  fail "Proof supplied in Solution.lean."

/--
error: Proof supplied in Solution.lean.
p k : Nat
hp : 0 < p
ho : OddN p
hc : p < 2 ^ k
he : HasD1Exit 9 p k
⊢ 1 ≤ k ∧ k ≤ 13
-/
#guard_msgs in
theorem d1_k_bound_9 {p k : Nat}
    (hp : 0 < p) (ho : OddN p) (hc : p < 2 ^ k) (he : HasD1Exit 9 p k) :
    1 ≤ k ∧ k ≤ 13 := by
  fail "Proof supplied in Solution.lean."

/--
error: Proof supplied in Solution.lean.
⊢ ∀ (p k : Nat), 0 < p → OddN p → p < 2 ^ k → (HasD1Exit 8 p k ↔ p = 7 ∧ k = 3 ∨ p = 31 ∧ k = 5)
-/
#guard_msgs in
theorem cheapD1At8Classification :
    ∀ p k : Nat, 0 < p → OddN p → p < 2 ^ k →
      (HasD1Exit 8 p k ↔ (p = 7 ∧ k = 3) ∨ (p = 31 ∧ k = 5)) := by
  fail "Proof supplied in Solution.lean."

-- The length is part of the transition grammar. The return-lag equality is absent.
/--
error: Proof supplied in Solution.lean.
ap p k n : Nat
w : List Nat
hpair : p = 7 ∧ k = 3 ∨ p = 31 ∧ k = 5
hap : 2 ≤ ap
hw : ∀ (e : Nat), e ∈ w → 0 < e
hlen : w.length = k + n
⊢ ¬E 9 ap p 1 k n w
-/
#guard_msgs in
theorem noExit9AnyLag_7_31 {ap p k n : Nat} {w : List Nat}
    (hpair : (p = 7 ∧ k = 3) ∨ (p = 31 ∧ k = 5))
    (hap : 2 ≤ ap) (hw : ∀ e ∈ w, 0 < e) (hlen : w.length = k + n) :
    ¬ E 9 ap p 1 k n w := by
  fail "Proof supplied in Solution.lean."

/--
error: Proof supplied in Solution.lean.
⊢ ∀ (p k : Nat), 0 < p → OddN p → p < 2 ^ k → HasD1Exit 8 p k → HasD1Exit 9 p k → False
-/
#guard_msgs in
theorem noCheapD1Cover89 :
    ∀ p k : Nat, 0 < p → OddN p → p < 2 ^ k →
      HasD1Exit 8 p k → HasD1Exit 9 p k → False := by
  fail "Proof supplied in Solution.lean."

end EcD189
