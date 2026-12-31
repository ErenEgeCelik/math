import Init

-- A frozen declaration records the proposition without supplying a proof.
macro "frozen " "theorem " name:ident args:bracketedBinder* " : " result:term
    " := " "target" : command =>
  `(set_option linter.unusedVariables false in
    def $name : Prop := ∀ $args*, $result)

namespace Ret3Hybrid

def geom (P Q : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => Q ^ n + P * geom P Q n

def numerator (P Q : Nat) : List Nat → Nat
  | [] => 0
  | b :: bs => b * Q ^ bs.length + P * numerator P Q bs

abbrev Word := List Bool

def twos (w : Word) : Nat := 2 ^ w.length

def threes : Word → Nat
  | [] => 1
  | a :: w => (if a then 3 else 1) * threes w

def B : Word → Nat
  | [] => 0
  | a :: w => (if a then threes w else 0) + 2 * B w

def padZero (m : Nat) (w : Word) : Word := List.replicate m false ++ w

def B85 (w : Word) : Prop := w.length = 8 ∧ w.count true = 5

def Mixed (bs : List Nat) : Prop := ∃ a ∈ bs, ∃ b ∈ bs, a ≠ b

def CarryStep (P Q b x y : Nat) : Prop :=
  (x = b ∧ y = b) ∨
  (∃ k, 0 < k ∧ x = b + P * k ∧ y = b + Q * k) ∨
  (∃ k, 0 < k ∧ b = x + P * k ∧ b = y + Q * k)

-- A tile tag is true for 1100 and false for 110.
def tile (long : Bool) : Word := if long then [true, true, false, false] else [true, true, false]

def piece (g : List Bool) : Word := (g.map tile).flatten

def GroupedPiece (g : List Bool) : Prop :=
  g.getLast? = some true ∧ 1 ≤ g.count true ∧ g.count true ≤ 13 ∧
  9 ^ (g.count false + g.count true) < 8 ^ g.count false * 16 ^ g.count true

frozen theorem mixed_has_pos_neg_splice {P Q lo hi : Nat}
    (hq : 0 < Q) (hPQ : Q < P) (hc : Nat.Coprime P Q)
    (bs : List Nat) (hr : ∀ b ∈ bs, lo ≤ b ∧ b ≤ hi) (hm : Mixed bs)
    (hd : geom P Q bs.length ∣ numerator P Q bs) :
    ∃ b_pos ∈ bs, ∃ b_neg ∈ bs, ∃ c d r s : Nat,
      1 ≤ r ∧ 1 ≤ s ∧ lo < c ∧ c < hi ∧
      c = b_pos + Q * r ∧ c + P * s = b_neg ∧ d = b_neg - Q * s ∧
      ∃ b_next ∈ bs, ∃ z, CarryStep P Q b_next d z := target

frozen theorem no_mixed_B85 (ws : List Word)
    (hw : ∀ w ∈ ws, B85 w) (hm : Mixed (ws.map B)) :
    ¬ (geom 256 243 ws.length ∣ numerator 256 243 (ws.map B)) := target

frozen theorem no_cycle_B85 (ws : List Word)
    (hne : ws ≠ []) (hw : ∀ w ∈ ws, B85 w) :
    ¬ (twos ws.flatten - threes ws.flatten ∣ B ws.flatten) := target

frozen theorem no_cycle_padded_B85 (m : Nat) (ws : List Word)
    (hne : ws ≠ []) (hw : ∀ w ∈ ws, B85 w) :
    ¬ (twos (ws.map (padZero m)).flatten - threes (ws.map (padZero m)).flatten ∣
      B (ws.map (padZero m)).flatten) := target

frozen theorem no_grouped_110_1100 (gs : List (List Bool))
    (hne : gs ≠ []) (hg : ∀ g ∈ gs, GroupedPiece g) :
    ¬ (twos (gs.map piece).flatten - threes (gs.map piece).flatten ∣
      B (gs.map piece).flatten) := target

end Ret3Hybrid
