namespace CollatzSBCircuits

def wordL (w : List Bool) : Nat := w.length

def wordO : List Bool → Nat
  | [] => 0
  | false :: t => wordO t
  | true :: t => wordO t + 1

def wordB : List Bool → Int
  | [] => 0
  | false :: t => 2 * wordB t
  | true :: t => (3 : Int) ^ (wordO t) + 2 * wordB t

def wordD (L O : Nat) : Int := (2 : Int) ^ L - (3 : Int) ^ O

def wordDOf (w : List Bool) : Int := wordD (wordL w) (wordO w)

def geoQ (L O : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => (3 : Int) ^ O * geoQ L O k + (2 : Int) ^ (k * L)

def repeatWord (u : List Bool) : Nat → List Bool
  | 0 => []
  | k + 1 => u ++ repeatWord u k

def rotOne : List Bool → List Bool
  | [] => []
  | b :: t => t ++ [b]

def rotN : Nat → List Bool → List Bool
  | 0, w => w
  | r + 1, w => rotN r (rotOne w)

inductive SBPair : List Bool → List Bool → Prop where
  | base : SBPair [false] [true]
  | left {u v : List Bool} : SBPair u v → SBPair u (u ++ v)
  | right {u v : List Bool} : SBPair u v → SBPair (u ++ v) v

theorem rotN_div_iff (w : List Bool) (r : Nat) (hL : 1 ≤ wordL w) (hO : 1 ≤ wordO w) :
    wordDOf w ∣ wordB (rotN r w) ↔ wordDOf w ∣ wordB w := by sorry

theorem sb_1circuit_duality {u v : List Bool} (h : SBPair u v) (a b : Nat) :
    let w := repeatWord u a ++ repeatWord v b
    (∃ α β : Nat,
      wordDOf u * wordB w - wordDOf w * wordB u =
        (2 : Int) ^ (a * wordL u) * geoQ (wordL v) (wordO v) b * ((2 : Int) ^ α * (3 : Int) ^ β) ∧
      wordDOf v * wordB w - wordDOf w * wordB v =
        -((3 : Int) ^ (b * wordO v) * geoQ (wordL u) (wordO u) a * ((2 : Int) ^ α * (3 : Int) ^ β))) := by sorry

theorem sb_2circuit_duality {u v : List Bool} (h : SBPair u v) (a1 b1 a2 b2 : Nat) :
    let w := repeatWord u a1 ++ repeatWord v b1 ++ repeatWord u a2 ++ repeatWord v b2
    let Lu := wordL u; let Ou := wordO u; let Lv := wordL v; let Ov := wordO v
    let qv1 := geoQ Lv Ov b1; let qv2 := geoQ Lv Ov b2
    let qu1 := geoQ Lu Ou a1; let qu2 := geoQ Lu Ou a2
    (∃ α β : Nat,
      wordDOf u * wordB w - wordDOf w * wordB u =
        ((2 : Int) ^ (a1 * Lu) * ((3 : Int) ^ (a2 * Ou + b2 * Ov) * qv1 + (2 : Int) ^ (b1 * Lv + a2 * Lu) * qv2)) *
          ((2 : Int) ^ α * (3 : Int) ^ β) ∧
      wordDOf v * wordB w - wordDOf w * wordB v =
        -(((3 : Int) ^ (b2 * Ov) * ((3 : Int) ^ (b1 * Ov + a2 * Ou) * qu1 + (2 : Int) ^ (a1 * Lu + b1 * Lv) * qu2)) *
          ((2 : Int) ^ α * (3 : Int) ^ β))) := by sorry

theorem sb_same_sign_no_cycle {u v : List Bool} (h : SBPair u v)
    (a1 b1 a2 b2 r : Nat) (ha1 : 1 ≤ a1) (hb1 : 1 ≤ b1) (ha2 : 1 ≤ a2) (hb2 : 1 ≤ b2)
    (hsign : (0 < wordDOf u ∧ 0 < wordDOf v) ∨ (wordDOf u < 0 ∧ wordDOf v < 0)) :
    ¬ (wordDOf (repeatWord u a1 ++ repeatWord v b1 ++ repeatWord u a2 ++ repeatWord v b2) ∣
       wordB (rotN r (repeatWord u a1 ++ repeatWord v b1 ++ repeatWord u a2 ++ repeatWord v b2))) := by sorry

theorem sb_1circuit_exp_bound {u v : List Bool} (h : SBPair u v)
    (a b r : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcyc : wordDOf (repeatWord u a ++ repeatWord v b) ∣ wordB (rotN r (repeatWord u a ++ repeatWord v b))) :
    let w := repeatWord u a ++ repeatWord v b
    (2 : Int) ^ (wordO w) * (wordDOf w) ^ 2 < (2 : Int) ^ (wordL w) * (3 : Int) ^ (wordO w) := by sorry

theorem sb_2circuit_exp_bound {u v : List Bool} (h : SBPair u v)
    (a1 b1 a2 b2 r : Nat) (ha1 : 1 ≤ a1) (hb1 : 1 ≤ b1) (ha2 : 1 ≤ a2) (hb2 : 1 ≤ b2)
    (hcyc : wordDOf (repeatWord u a1 ++ repeatWord v b1 ++ repeatWord u a2 ++ repeatWord v b2) ∣
            wordB (rotN r (repeatWord u a1 ++ repeatWord v b1 ++ repeatWord u a2 ++ repeatWord v b2))) :
    let w := repeatWord u a1 ++ repeatWord v b1 ++ repeatWord u a2 ++ repeatWord v b2
    (2048 : Nat) ^ (wordO w) * (wordDOf w).natAbs ^ 12 <
      4096 * (max ((2 : Nat) ^ wordL w) ((3 : Nat) ^ wordO w)) ^ 12 * (729 : Nat) ^ (wordO w) := by sorry

theorem witness_3n_plus_1_10 :
    wordDOf [false, true] = 1 ∧ wordB [false, true] = 2 ∧ wordDOf [false, true] ∣ wordB [false, true] := by sorry

theorem witness_3n_minus_1_110 :
    wordDOf [false, true, true] = -1 ∧ wordB [false, true, true] = 10 ∧
      wordDOf [false, true, true] ∣ wordB [false, true, true] := by sorry

theorem witness_3n_minus_1_17 :
    let w := repeatWord [false] 3 ++ repeatWord [true] 4 ++ repeatWord [false] 1 ++ repeatWord [true] 3
    wordDOf w = -139 ∧ wordB w = 18904 ∧ wordDOf w ∣ wordB w := by sorry

end CollatzSBCircuits
