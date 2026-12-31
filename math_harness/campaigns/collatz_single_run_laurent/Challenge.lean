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

def repWord (u : Word) : Nat → Word
  | 0 => []
  | n + 1 => u ++ repWord u n

def ones : Word → Nat
  | [] => 0
  | a :: w => (if a then 1 else 0) + ones w

def Reject (w : Word) : Prop := ¬ (twos w - threes w ∣ B w)
def Cuts (w : Word) : Prop := ∀ u v : Word, w = u ++ v → Reject (v ++ u)
def tile (g : Nat) : Word := true :: List.replicate g false
def gapsWord (gs : List Nat) : Word := (gs.map tile).flatten

theorem small_power_gap : ∀ L O a : Nat, 0 < O → O < 5000 → 3^O < 2^L →
    5*L < 8*O → 2*O ≤ L+a → 2^L ≤ 2^a * (2^L - 3^O) := by
  exact ?proof

theorem power_gap : ∀ L O a : Nat, 0 < O → 3^O < 2^L → 5*L < 8*O →
    2*O ≤ L+a → 2^L ≤ 2^a * (2^L - 3^O) := by
  exact ?proof

theorem no_single_run : ∀ (a : Nat) (gs : List Nat), 1 ≤ a → gs ≠ [] →
    (∀ g ∈ gs, 1 ≤ g) → Cuts (repWord [true] a ++ gapsWord gs) := by
  exact ?proof

theorem no_ordered_region_v2 : ∀ a b c : Nat, 1 ≤ a → 1 ≤ b+c →
    Cuts (repWord [true] a ++ repWord [true,false,false] c ++ repWord [true,false] b) ∧
    Cuts (repWord [true] a ++ repWord [true,false] b ++ repWord [true,false,false] c) := by
  exact ?proof

end SingleRunLaurent
