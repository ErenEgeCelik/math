import Std

namespace GtSchreier

def extGcd (a b : Nat) : Int × Int :=
  if _h : b = 0 then
    (1, 0)
  else
    let (u, v) := extGcd b (a % b)
    (v, u - (a / b : Int) * v)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero _h)

def modInv (a N : Nat) : Nat :=
  (((extGcd a N).1 % (N : Int) + (N : Int)) % (N : Int)).toNat

def OddN (x : Nat) : Prop := x % 2 = 1

def syrStep (x e z : Nat) : Prop :=
  OddN x ∧ 0 < e ∧ OddN z ∧ 3 * x + 1 = 2 ^ e * z

def Run (x : Nat) : List Nat → Nat → Prop
  | [], z => x = z ∧ OddN x
  | e :: w, z => ∃ u, syrStep x e u ∧ Run u w z

inductive Block where
  | low | high8 | high9
  deriving DecidableEq

def Block.word : Block → List Nat
  | .low => [1, 2, 1]
  | .high8 => [1, 8, 1]
  | .high9 => [1, 9, 1]

def hostWord (bs : List Block) : List Nat := bs.flatMap Block.word

def BlockRel (N a : Nat) (z Z : Nat) : Prop :=
  (2 ^ (a + 2) * Z) % N = (27 * z + 57) % N

theorem uniqueMod19_oneStateFixedPoint {N z : Nat}
    (h2 : Nat.Coprime N 2) (h3 : Nat.Coprime N 3)
    (fix8 : BlockRel N 8 z z) (fix9 : BlockRel N 9 z z) :
    N ∣ 19 ∧ N ∣ z := by
  sorry

def Tblock (N a z : Nat) : Nat :=
  ((27 * z + 57) * modInv (2 ^ (a + 2)) N) % N

def TblockInv (N a w : Nat) : Nat :=
  ((2 ^ (a + 2) * w + (N - 57 % N)) * modInv 27 N) % N

theorem closed_bijection_inv {N : Nat} {f g : Fin N → Fin N}
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x)
    {Ω : Fin N → Prop} (hcl : ∀ x, Ω x → Ω (f x)) :
    ∀ x, Ω x → Ω (g x) := by
  sorry

def fH8 (N : Nat) (hN : 0 < N) (x : Fin N) : Fin N :=
  ⟨Tblock N 8 x.val, Nat.mod_lt _ hN⟩

def gH8 (N : Nat) (hN : 0 < N) (x : Fin N) : Fin N :=
  ⟨TblockInv N 8 x.val, Nat.mod_lt _ hN⟩

def fH9 (N : Nat) (hN : 0 < N) (x : Fin N) : Fin N :=
  ⟨Tblock N 9 x.val, Nat.mod_lt _ hN⟩

def gH9 (N : Nat) (hN : 0 < N) (x : Fin N) : Fin N :=
  ⟨TblockInv N 9 x.val, Nat.mod_lt _ hN⟩

theorem doubling_from_H8_H9 {N : Nat} (hN : 0 < N) (h2 : Nat.Coprime N 2)
    (h3 : Nat.Coprime N 3) (w : Fin N) :
    (fH8 N hN (gH9 N hN w)).val = (2 * w.val) % N := by
  sorry

theorem commutator_translation {N : Nat} (hN : 0 < N) (h2 : Nat.Coprime N 2)
    (h3 : Nat.Coprime N 3) (w : Fin N) :
    (fH8 N hN (gH9 N hN (fH8 N hN (fH9 N hN (gH8 N hN (gH8 N hN w)))))).val =
      (w.val + 57 * modInv (2 ^ 10) N) % N := by
  sorry

theorem schreierSingleSCC_coprime114 {N : Nat} (hN : 0 < N)
    (h2 : Nat.Coprime N 2) (h3 : Nat.Coprime N 3) (h19 : Nat.Coprime N 19)
    {Ω : Fin N → Prop} (hne : ∃ x0, Ω x0)
    (hc8 : ∀ x, Ω x → Ω (fH8 N hN x)) (hc9 : ∀ x, Ω x → Ω (fH9 N hN x)) :
    ∀ x : Fin N, Ω x := by
  sorry

theorem schreierMod19_twoOrbits :
    (Tblock 19 2 0 = 0 ∧ Tblock 19 8 0 = 0 ∧ Tblock 19 9 0 = 0) ∧
    (∀ (Ω : Fin 19 → Prop),
      (∀ x, Ω x → Ω ⟨Tblock 19 2 x.val, Nat.mod_lt _ (by decide)⟩) →
      (∃ x0 : Fin 19, x0.val ≠ 0 ∧ Ω x0) →
      ∀ x : Fin 19, x.val ≠ 0 → Ω x) := by
  sorry

theorem constantSlopeLowerBound {n : Nat} (hn : 0 < n) {c p : Int} (hc : 0 < c)
    (S : Fin n → Int) (dL d8 : Fin n → Fin n) (RL R8 : Fin n → Int)
    (hRL : ∀ i, 19 ≤ RL i) (hR8 : ∀ i, 19 ≤ R8 i)
    (eqL : ∀ i, 16 * S (dL i) = 27 * S i + 2 * c * RL i - 57 * p)
    (eq8 : ∀ i, 1024 * S (d8 i) = 27 * S i + 2 * c * R8 i - 57 * p) :
    2 * c ≤ 3 * p := by
  sorry

theorem arbitraryMod19_survives_anyFiniteBlockWord (bs : List Block) (rem : Nat) (hrem : rem < 19) :
    ∃ x X : Nat, 0 < x ∧ x % 19 = rem ∧ Run x (hostWord bs) X := by
  sorry

inductive M2State where
  | s0
  | s1
  deriving DecidableEq

def M2State.next : M2State → Block → M2State
  | _, .low => .s0
  | _, .high8 => .s1
  | _, .high9 => .s1

def M2State.word : M2State → Block → List Nat
  | .s0, .low => [1, 1, 2]
  | .s0, .high8 => [2, 5, 1]
  | .s0, .high9 => [2, 6, 1]
  | .s1, .low => [3, 1, 2]
  | .s1, .high8 => [4, 5, 1]
  | .s1, .high9 => [4, 6, 1]

def M2Locked : M2State → Nat → Nat → Prop
  | .s0, x, y => (76 : Int) * y = 47 * x - 33
  | .s1, x, y => (19 : Int) * y = 47 * x - 14

def M2Word : M2State → List Block → List Nat
  | _, [] => []
  | st, b :: bs => st.word b ++ M2Word (st.next b) bs

def M2EndState : M2State → List Block → M2State
  | st, [] => st
  | st, b :: bs => M2EndState (st.next b) bs

theorem newTwoStateMod19Cover_47_76 (bs : List Block) :
    ∃ x y X Y : Nat, 0 < y ∧ y < x ∧
      Run x (hostWord bs) X ∧ Run y (M2Word .s0 bs) Y ∧
      M2Locked .s0 x y ∧ M2Locked (M2EndState .s0 bs) X Y ∧
      ¬ syrStep y 1 x := by
  sorry

structure Orbit where
  x : Nat → Nat
  e : Nat → Nat
  B : Nat → Nat
  odd : ∀ i, x i % 2 = 1
  gap : ∀ i, 0 < e i
  step : ∀ i, 3 * x i + 1 = 2 ^ e i * x (i + 1)
  base : B 0 = 0
  accum : ∀ i, B (i + 1) = B i + e i

def raw (X : Orbit) (i : Nat) : Nat := 2 ^ X.B i * X.x i

def BoundedRaw (X : Orbit) : Prop := ∃ K : Nat, ∀ i, raw X i ≤ K * 3 ^ i

def InhomRide (X Y : Orbit) (P C Smax : Nat) : Prop :=
  ∀ n, ∃ i j p c : Nat, ∃ s : Int,
    n ≤ i ∧ n ≤ j ∧ 0 < p ∧ 0 < c ∧ s.natAbs ≤ Smax ∧
    (c : Int) * (Y.x j : Int) = (p : Int) * (X.x i : Int) + s ∧
    C * 2 ^ Y.B j * 3 ^ i * p = P * 2 ^ X.B i * 3 ^ j * c

theorem inhomRide_merge_forces_dyadic3_ratio {X Y : Orbit} {P C Smax i0 j0 : Nat}
    (hP : 0 < P) (hC : 0 < C) (fin : BoundedRaw X)
    (ride : InhomRide X Y P C Smax) (hm : X.x i0 = Y.x j0) :
    P * (2 ^ X.B i0 * 3 ^ j0) = (2 ^ Y.B j0 * 3 ^ i0) * C := by
  sorry

theorem inhomRide_noMerge_of_mod19 {X Y : Orbit} {P C Smax : Nat}
    (hP : 0 < P) (hC : 0 < C) (h19C : 19 ∣ C) (h19P : ¬ 19 ∣ P)
    (fin : BoundedRaw X) (ride : InhomRide X Y P C Smax) :
    ∀ i j, X.x i ≠ Y.x j := by
  sorry

end GtSchreier
