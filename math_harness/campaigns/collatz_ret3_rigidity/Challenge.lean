import Init

namespace Ret3

def first (h q y z : Nat) := h * y + (h + h * q) * z
def second (h q y z : Nat) := h * h * y + (h + h * q) * (h + h * q) * z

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

def repWord (u : Word) : Nat → Word
  | 0 => []
  | n + 1 => u ++ repWord u n

theorem ap_det (h q : Nat) :
    h * ((h + h * q) * (h + h * q)) - (h * h) * (h + h * q) =
    h * (h * q) * (h + h * q) := by sorry

theorem ap_missing_row (m h q y z : Nat) (hw : m ∣ first h q y z) :
    m ∣ second h q y z ↔ m ∣ (h * q) * (h + h * q) * z := by sorry

theorem factor (P Q n : Nat) : geom P Q n ∣ P ^ n - Q ^ n := by sorry

theorem rigidity {P Q lo hi : Nat} (hp : 0 < P) (hq : 0 < Q)
    (hc : Nat.Coprime P Q) (hw : hi < lo + P)
    (bs : List Nat) (hr : ∀ b ∈ bs, lo ≤ b ∧ b ≤ hi)
    (hd : geom P Q bs.length ∣ numerator P Q bs) :
    ∃ c, ∀ b ∈ bs, b = c := by sorry

theorem no_mixed {P Q lo hi : Nat} (hp : 0 < P) (hq : 0 < Q)
    (hc : Nat.Coprime P Q) (hw : hi < lo + P)
    (bs : List Nat) (hr : ∀ b ∈ bs, lo ≤ b ∧ b ≤ hi)
    (hm : ∃ x ∈ bs, ∃ y ∈ bs, x ≠ y) :
    ¬ (P ^ bs.length - Q ^ bs.length ∣ numerator P Q bs) := by sorry

theorem block_bridge {P Q : Nat} (ws : List Word)
    (he : ∀ w ∈ ws, twos w = P ∧ threes w = Q) :
    twos ws.flatten = P ^ ws.length ∧ threes ws.flatten = Q ^ ws.length ∧
    B ws.flatten = numerator P Q (ws.map B) := by sorry

theorem no_mixed_word {P Q lo hi : Nat} (hp : 0 < P) (hq : 0 < Q)
    (hc : Nat.Coprime P Q) (hw : hi < lo + P)
    (ws : List Word) (he : ∀ w ∈ ws, twos w = P ∧ threes w = Q)
    (hr : ∀ w ∈ ws, lo ≤ B w ∧ B w ≤ hi)
    (hm : ∃ u ∈ ws, ∃ v ∈ ws, B u ≠ B v) :
    ¬ (twos ws.flatten - threes ws.flatten ∣ B ws.flatten) := by sorry

theorem signed_bound {D Bv R U V K : Nat}
    (he : D + R * U = Bv + R * V) (hc : Nat.Coprime D R)
    (hd : D ∣ Bv) (hu : U < K) (hv : V < K) (hne : U ≠ V) :
    D < K := by sorry

theorem ap_gap_bound {D Bv U V K M b : Nat}
    (he : D + (2 * 3 ^ b) * U = Bv + (2 * 3 ^ b) * V)
    (hc : Nat.Coprime D (2 * 3 ^ b)) (hd : D ∣ Bv)
    (hu : U < K) (hv : V < K) (hne : U ≠ V)
    (hm : 3 ^ b * K ≤ M) : 3 ^ b * D < M := by sorry

theorem no_ordered_region {a b c : Nat}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hac : a ≤ 3 * c) (hcb : c ≤ b) :
    let w := repWord [true] a ++ repWord [true, false, false] c ++ repWord [true, false] b
    ¬ (twos w - threes w ∣ B w) := by sorry

end Ret3
