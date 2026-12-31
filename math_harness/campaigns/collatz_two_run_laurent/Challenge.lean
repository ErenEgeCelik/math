import Init

namespace TwoRunLaurent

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

def block (a : Nat) (gs : List Nat) := repWord [true] a ++ gapsWord gs
def twoRun (a b : Nat) (gs hs : List Nat) : Word := block a gs ++ block b hs
def gapHalf (u : Word) := (twos u + B u - threes u) / 2
def numerator (b : Nat) (u v : Word) :=
  3^b * threes v * gapHalf u + 2^b * twos u * gapHalf v
def P (a b : Nat) (gs hs : List Nat) := twos (twoRun a b gs hs)
def D (a b : Nat) (gs hs : List Nat) := P a b gs hs - threes (twoRun a b gs hs)

theorem two_run_coupling (a b : Nat) (gs hs : List Nat)
    (hab : b ≤ a) (hb : 1 ≤ b) (hu : gs ≠ []) (hv : hs ≠ [])
    (hg : ∀ g ∈ gs, 1 ≤ g) (hh : ∀ g ∈ hs, 1 ≤ g)
    (hd : 0 < D a b gs hs)
    (hna : D a b gs hs ≤ numerator b (gapsWord gs) (gapsWord hs))
    (hnb : D a b gs hs ≤ numerator a (gapsWord hs) (gapsWord gs)) :
    2^(a+b) * D a b gs hs < min (2^a + 2^b) (3^b) * P a b gs hs ∧
    2^((a+b)/3) * D a b gs hs < P a b gs hs ∧
    (17 ≤ a+b → 112 * D a b gs hs < P a b gs hs) := by
  exact ?proof

theorem third_power_gap : ∀ L O s : Nat, 91 ≤ O → 3^O < 2^L →
    5*L < 8*O → 2*O < 5*s → 2^L ≤ 2^(s/3) * (2^L - 3^O) := by
  exact ?proof

theorem no_two_run : ∀ (a b : Nat) (gs hs : List Nat),
    1 ≤ a → 1 ≤ b → gs ≠ [] → hs ≠ [] →
    (∀ g ∈ gs, 1 ≤ g) → (∀ g ∈ hs, 1 ≤ g) →
    Cuts (twoRun a b gs hs) := by
  exact ?proof

end TwoRunLaurent
