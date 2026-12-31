import Init

namespace Ret3Coupled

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

def padZero (m : Nat) (w : Word) : Word := List.replicate m false ++ w

theorem factor (P Q n : Nat) : geom P Q n ∣ P ^ n - Q ^ n := by sorry

theorem block_bridge {P Q : Nat} (ws : List Word)
    (he : ∀ w ∈ ws, twos w = P ∧ threes w = Q) :
    twos ws.flatten = P ^ ws.length ∧ threes ws.flatten = Q ^ ws.length ∧
    B ws.flatten = numerator P Q (ws.map B) := by sorry

theorem rigidity_coupled {P Q lo hi : Nat}
    (hq : 0 < Q) (hPQ : Q < P) (hc : Nat.Coprime P Q)
    (hw : hi < lo + (P + Q)) (bs : List Nat)
    (hr : ∀ b ∈ bs, lo ≤ b ∧ b ≤ hi)
    (hd : geom P Q bs.length ∣ numerator P Q bs) :
    ∃ c, ∀ b ∈ bs, b = c := by sorry

theorem no_mixed_coupled_word {P Q lo hi : Nat}
    (hq : 0 < Q) (hPQ : Q < P) (hc : Nat.Coprime P Q)
    (hw : hi < lo + (P + Q)) (ws : List Word)
    (he : ∀ w ∈ ws, twos w = P ∧ threes w = Q)
    (hr : ∀ w ∈ ws, lo ≤ B w ∧ B w ≤ hi)
    (hm : ∃ u ∈ ws, ∃ v ∈ ws, B u ≠ B v) :
    ¬ (twos ws.flatten - threes ws.flatten ∣ B ws.flatten) := by sorry

theorem two_digit_gap {P Q lo hi : Nat}
    (hq : 0 < Q) (hPQ : Q < P) (hc : Nat.Coprime P Q)
    (hw : hi ≤ lo + P * Q) (bs : List Nat)
    (hr : ∀ b ∈ bs, b = lo ∨ b = hi)
    (ha : lo ∈ bs) (hb : hi ∈ bs) (hlt : lo < hi)
    (hd : geom P Q bs.length ∣ numerator P Q bs) :
    P + Q ∣ hi - lo := by sorry

theorem no_mixed_two_digit_word {P Q : Nat} (u v : Word)
    (hq : 0 < Q) (hPQ : Q < P) (hc : Nat.Coprime P Q)
    (hlt : B u < B v) (hw : B v ≤ B u + P * Q)
    (hgap : ¬ (P + Q ∣ B v - B u)) (ws : List Word)
    (he : ∀ w ∈ ws, twos w = P ∧ threes w = Q)
    (hr : ∀ w ∈ ws, w = u ∨ w = v) (ha : u ∈ ws) (hb : v ∈ ws) :
    ¬ (twos ws.flatten - threes ws.flatten ∣ B ws.flatten) := by sorry

theorem edge_exclusion_two_digit {P Q lo hi : Nat}
    (hq : 0 < Q) (hPQ : Q < P) (hc : Nat.Coprime P Q)
    (bs : List Nat) (hr : ∀ b ∈ bs, b = lo ∨ b = hi)
    (ha : lo ∈ bs) (hb : hi ∈ bs) (hlt : lo < hi)
    (hedge : ∀ j : Nat, 1 ≤ j → j * P < hi - lo → ¬ (Q ∣ hi - lo - j * P)) :
    ¬ (geom P Q bs.length ∣ numerator P Q bs) := by sorry

def low258 : Word := [true,true,true,true,false,true,false,false]
def mid258 : Word := [true,true,true,true,false,false,true,false]
def high258 : Word := [true,false,true,true,false,true,false,true]

theorem no_mixed_width258_family (ws : List Word)
    (hr : ∀ w ∈ ws, w = low258 ∨ w = mid258 ∨ w = high258)
    (ha : low258 ∈ ws) (hb : high258 ∈ ws) :
    ¬ (twos ws.flatten - threes ws.flatten ∣ B ws.flatten) := by sorry

def low1477 : Word := [true,true,true,true,true,false,false,false]
def high1477 : Word := [false,false,false,true,true,true,true,true]

theorem no_mixed_padded_1477_family (m : Nat) (ws : List Word)
    (hr : ∀ w ∈ ws, w = padZero m low1477 ∨ w = padZero m high1477)
    (ha : padZero m low1477 ∈ ws) (hb : padZero m high1477 ∈ ws) :
    ¬ (twos ws.flatten - threes ws.flatten ∣ B ws.flatten) := by sorry

theorem sharpness_witness :
    (∀ P Q a : Nat, Q < P → P - Q ∣ a + P →
      P ^ 2 - Q ^ 2 ∣ numerator P Q [a, a + P + Q]) ∧
    (8 ^ 2 - 3 ^ 2 ∣ numerator 8 3 [2, 13]) := by sorry

theorem crt_interval_sound (s mid t : Word) (x : Nat) (hx : 0 < x)
    (w : Word) (hw : w = s ++ mid ++ t)
    (hpos : threes w < twos w) (hcycle : (twos w - threes w) * x = B w) :
    3 ^ (w.count true) - 2 ^ (w.count true) ≤ (twos w - threes w) * x ∧
    (twos w - threes w) * x ≤
      2 ^ (w.length - w.count true) * (3 ^ (w.count true) - 2 ^ (w.count true)) ∧
    2 ^ s.length ∣ 3 ^ (s.count true) * x + B s ∧
    3 ^ (t.count true) ∣ 2 ^ t.length * x - B t := by sorry

end Ret3Coupled
