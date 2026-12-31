import Init

namespace MCircuitLaurent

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

def circWord (rs : List (Nat × Nat)) : Word :=
  (rs.map fun r => List.replicate r.1 true ++ List.replicate r.2 false).flatten

def goodCircs (rs : List (Nat × Nat)) : Prop :=
  rs ≠ [] ∧ ∀ r ∈ rs, 1 ≤ r.1 ∧ 1 ≤ r.2

def geomNum (p q m : Nat) : Nat :=
  ((List.range m).map fun i => p^i * q^(m-i)).sum

def capacity (n : Nat) : Nat := 2^n / (2*(10*n+1))

def longWord (bs : List (Nat × List Nat)) : Word :=
  (bs.map fun b => repWord [true] b.1 ++ gapsWord b.2).flatten

def goodLong (bs : List (Nat × List Nat)) : Prop :=
  ∀ b ∈ bs, 1 ≤ b.1 ∧ b.2 ≠ [] ∧ ∀ g ∈ b.2, 1 ≤ g

def excess (bs : List (Nat × List Nat)) : Nat := (bs.map Prod.fst).sum

theorem no_m_circuit_bounded (rs : List (Nat × Nat)) (p q b n : Nat)
    (hr : goodCircs rs) (hq : 0 < q) (ht : 3^q < 2^p)
    (hb : rs.length ≤ 2^b) (hn : 36 ≤ n) (hj : ∃ j : Nat, n = 6^j)
    (hover : geomNum p q rs.length * (52*(6*n)+5+b) ≤
      (capacity n + 1) * q^rs.length)
    (hbig : geomNum p q rs.length * (52*n+5+b) ≤
      ones (circWord rs) * q^rs.length) :
    Cuts (circWord rs) := by
  exact ?proof

theorem no_m_long_bounded (bs : List (Nat × List Nat)) (p q b n : Nat)
    (hm : 1 ≤ bs.length) (hg : goodLong bs) (hq : 0 < q) (ht : 3^q < 2^p)
    (hb : bs.length ≤ 2^b) (hn : 36 ≤ n) (hj : ∃ j : Nat, n = 6^j)
    (hover : 5 * geomNum p q bs.length * (52*(6*n)+5+b) ≤
      (capacity n + 1) * (2 * q^bs.length))
    (hbig : 5 * geomNum p q bs.length * (52*n+5+b) ≤
      ones (longWord bs) * (2 * q^bs.length)) :
    Cuts (longWord bs) := by
  exact ?proof

theorem sixth_power_gap : ∀ L O s : Nat, 5001 ≤ O → 3^O < 2^L →
    5*L < 8*O → 2*O < 5*s → 2^L ≤ 2^(s/6) * (2^L - 3^O) := by
  exact ?proof

theorem three_run_projection (bs : List (Nat × List Nat))
    (hm : bs.length = 3) (hg : goodLong bs)
    (hd : threes (longWord bs) < twos (longWord bs))
    (hc : twos (longWord bs) - threes (longWord bs) ∣ B (longWord bs)) :
    2^(excess bs / 6) * (twos (longWord bs) - threes (longWord bs)) <
      twos (longWord bs) := by
  exact ?proof

theorem no_three_run (bs : List (Nat × List Nat))
    (hm : bs.length = 3) (hg : goodLong bs) : Cuts (longWord bs) := by
  exact ?proof

end MCircuitLaurent
