import Std

/-!
# Divisibility tests for parity words

The word order is chronological. The first bit has weight one in the
power of two. The function `gap` takes the absolute value after signed
subtraction, so its arguments can appear in either order.

The two-block argument uses a signed determinant. The necklace argument
transports divisibility to an equal-weight rotation. The AP argument
works at the original offset, with no rotation hypothesis.
-/

namespace CyclotomicAP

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

def ones : Word → Nat
  | [] => 0
  | a :: w => (if a then 1 else 0) + ones w

def gap (x y : Nat) := ((x : Int) - y).natAbs

-- For positive n the powers of 2 and 3 in n both have exponent ≤ n.
-- The gcd removes both prime parts at once. This also gives core23 0 = 0.
def core23 (n : Nat) := n / Nat.gcd n (6 ^ n)

def delta (u v : Word) : Nat :=
  ((B u : Int) * ((twos v : Int) - threes v) -
   (B v : Int) * ((twos u : Int) - threes u)).natAbs

def posAP (g m k t : Nat) :=
  (List.range k).map fun j => (t + j * m) % g

def apWord (u v : Word) (g m k t : Nat) : Word :=
  ((List.range g).map fun i => if i ∈ posAP g m k t then v else u).flatten

def spike (j : Nat) : Word := true :: List.replicate j false

def totalD (u v : Word) (a b : Nat) :=
  gap (twos u ^ a * twos v ^ b) (threes u ^ a * threes v ^ b)

def commonD (u v : Word) (a b : Nat) :=
  Nat.gcd (gap (twos u ^ a) (threes u ^ a)) (gap (twos v ^ b) (threes v ^ b))

theorem telescope (P Q n : Nat) :
    P ^ n + Q * geom P Q n = Q ^ n + P * geom P Q n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    calc
      _ = P * (P ^ n + Q * geom P Q n) + Q * Q ^ n := by
        simp only [geom, Nat.pow_succ, Nat.mul_add]
        ac_rfl
      _ = P * (Q ^ n + P * geom P Q n) + Q * Q ^ n := by rw [ih]
      _ = _ := by
        rw [geom, Nat.pow_succ]
        ac_rfl

theorem threes_append (u v : Word) : threes (u ++ v) = threes u * threes v := by
  induction u with
  | nil => simp [threes]
  | cons a u ih => rw [List.cons_append, threes, ih, threes, Nat.mul_assoc]

theorem B_append (u v : Word) : B (u ++ v) = B u * threes v + twos u * B v := by
  induction u with
  | nil => simp [twos, B]
  | cons a u ih =>
    rw [List.cons_append, B, B, threes_append, ih]
    cases a <;> simp only [twos, List.length_cons, Nat.pow_succ, Bool.false_eq_true,
      ↓reduceIte, Nat.zero_add, Nat.mul_add, Nat.add_mul] <;> ac_rfl

theorem block_bridge {P Q : Nat} (ws : List Word)
    (he : ∀ w ∈ ws, twos w = P ∧ threes w = Q) :
    twos ws.flatten = P ^ ws.length ∧ threes ws.flatten = Q ^ ws.length ∧
    B ws.flatten = numerator P Q (ws.map B) := by
  induction ws with
  | nil => simp [twos, threes, B, numerator]
  | cons w ws ih =>
    obtain ⟨hp, hq⟩ := he w (by simp)
    obtain ⟨ip, iq, ib⟩ := ih (fun x hx => he x (List.mem_cons_of_mem _ hx))
    have ta : twos (w ++ ws.flatten) = twos w * twos ws.flatten := by
      simp only [twos, List.length_append, Nat.pow_add]
    rw [List.flatten_cons, List.length_cons, ta, threes_append, B_append, hp, hq,
        ip, iq, ib, List.map_cons, numerator, List.length_map, Nat.pow_succ, Nat.pow_succ]
    exact ⟨Nat.mul_comm _ _, Nat.mul_comm _ _, rfl⟩

theorem count_append (u v : Word) : ones (u ++ v) = ones u + ones v := by
  induction u with
  | nil => simp [ones]
  | cons a u ih => rw [List.cons_append, ones, ih, ones, Nat.add_assoc]

theorem three (w : Word) : threes w = 3 ^ ones w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [ones, threes, ih, Nat.pow_add]

theorem pair23 (x y : Nat) : Nat.Coprime (2 ^ x) (3 ^ y) :=
  (show Nat.Coprime 2 3 by decide).pow x y

theorem oddThree (w : Word) : threes w % 2 = 1 := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [threes] <;> omega

theorem digit_inj (u v : Word) (hl : u.length = v.length)
    (ho : ones u = ones v) (h : B u = B v) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons x u ih =>
    cases v with
    | nil => simp at hl
    | cons y v =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      have ou := oddThree u
      have ov := oddThree v
      cases x <;> cases y <;> simp [ones, B] at h ho
      · rw [ih v hl ho (by omega)]
      · omega
      · omega
      · rw [three, three, ho] at h
        rw [ih v hl ho (by omega)]

theorem digit_lt (w : Word) : B w < twos w * threes w := by
  induction w with
  | nil => decide
  | cons x w ih =>
    have ht : threes w ≤ twos w * threes w :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))
    have he : twos (x :: w) = 2 * twos w := by simp [twos, Nat.pow_succ']
    rw [he, B, threes]
    cases x <;> simp <;> grind

theorem digit_pos (w : Word) : 0 < B w ↔ 0 < ones w := by
  induction w with
  | nil => simp [B, ones]
  | cons x w ih =>
    have ht : 0 < threes w := by rw [three]; exact Nat.pow_pos (by decide)
    cases x <;> simp [B, ones] <;> omega

theorem gap_iff {n a b : Nat} : n ∣ gap a b ↔ a % n = b % n := by
  rw [gap, ← Int.natCast_dvd_natCast, Int.dvd_natAbs, Int.dvd_iff_emod_eq_zero,
    ← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.natCast_emod, ← Int.natCast_emod,
    Int.natCast_inj]

theorem gap_mul (x a b : Nat) : gap (x*a) (x*b) = x * gap a b := by
  rw [gap, Int.natCast_mul, Int.natCast_mul, ← Int.mul_sub, Int.natAbs_mul,
    Int.natAbs_natCast, gap]

theorem gap_coprime {a b : Nat} (h : Nat.Coprime a b) :
    Nat.Coprime (gap a b) a ∧ Nat.Coprime (gap a b) b := by
  unfold Nat.Coprime
  rcases Nat.le_total a b with l|l
  · rw [show gap a b = b-a by unfold gap; omega, Nat.gcd_sub_self_left l,
      Nat.gcd_self_sub_left l]
    exact ⟨h.symm, h⟩
  · rw [show gap a b = a-b by unfold gap; omega, Nat.gcd_self_sub_left l,
      Nat.gcd_sub_self_left l]
    exact ⟨h.symm, h⟩

theorem mmul {n a b x y : Nat} (h : a%n = b%n) (k : x%n = y%n) :
    (a*x)%n = (b*y)%n := by rw [Nat.mul_mod, h, k, ← Nat.mul_mod]

theorem madd {n a b x y : Nat} (h : a%n = b%n) (k : x%n = y%n) :
    (a+x)%n = (b+y)%n := by rw [Nat.add_mod, h, k, ← Nat.add_mod]

theorem mpow {n a b : Nat} (h : a%n = b%n) (k : Nat) :
    a^k%n = b^k%n := by rw [Nat.pow_mod, h, ← Nat.pow_mod]

theorem mcancel {n a b x : Nat} (hc : Nat.Coprime n x)
    (h : x*a%n = x*b%n) : a%n = b%n := by
  rw [← gap_iff, gap_mul] at h
  exact gap_iff.mp (hc.dvd_of_dvd_mul_left h)

theorem quotient {n a b : Nat} (hn : 0 < n) (h : n ∣ a*b) :
    n / Nat.gcd n a ∣ b := by
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_left a hn)
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  exact Nat.dvd_gcd_mul_iff_dvd_mul.mpr h

theorem gap_factor (P Q n : Nat) : geom P Q n ∣ gap (P^n) (Q^n) := by
  have ht := telescope P Q n
  apply gap_iff.mpr
  exact Nat.mod_eq_mod_iff.mpr ⟨Q, P, ht⟩

theorem geom_pos {P Q n : Nat} (hq : 0 < Q) (hn : 0 < n) : 0 < geom P Q n := by
  cases n with
  | zero => omega
  | succ n => rw [geom]; exact Nat.add_pos_left (Nat.pow_pos hq) _

-- Sharp digit interval, retaining the factor 2^q until the last step.
theorem scaled_digits (w : Word) :
    2^ones w ≤ twos w ∧ threes w ≤ B w + 2^ones w ∧
    2^ones w * B w + twos w * 2^ones w ≤ twos w * threes w := by
  induction w with
  | nil => decide
  | cons x w ih =>
    have e : twos (x::w) = 2*twos w := by simp [twos, Nat.pow_succ']
    obtain ⟨h1,h2,h3⟩ := ih
    have h4 := Nat.mul_le_mul_right (threes w) h1
    rw [e, ones, B, threes]
    cases x <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.one_mul,
      Nat.pow_add, Nat.pow_one] <;> grind only

theorem digit_interval {w : Word} {p q : Nat} (hl : w.length = p) (ho : ones w = q)
    (hle : q ≤ p) :
    3^q - 2^q ≤ B w ∧ B w ≤ 2^(p-q) * (3^q - 2^q) := by
  have h := scaled_digits w
  rw [three, twos, hl, ho] at h
  refine ⟨by omega, ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a := 2) (n := q) (by decide))
  rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hle, Nat.mul_sub]
  omega

theorem digit_width {u v : Word} {p q : Nat}
    (hu : u.length = p ∧ ones u = q) (hv : v.length = p ∧ ones v = q) (hle : q ≤ p) :
    gap (B u) (B v) ≤ (2^(p-q) - 1) * (3^q - 2^q) := by
  have x := digit_interval hu.1 hu.2 hle
  have y := digit_interval hv.1 hv.2 hle
  rw [Nat.sub_mul, Nat.one_mul, gap]
  omega

-- Two repeated blocks. All subtractions inside the determinant are signed.
theorem rep_eval (w : Word) (n : Nat) :
    twos (repWord w n) = twos w ^ n ∧ threes (repWord w n) = threes w ^ n ∧
    B (repWord w n) = B w * geom (twos w) (threes w) n := by
  induction n with
  | zero => simp [repWord, B, twos, threes, geom]
  | succ n ih =>
    have ta : twos (w ++ repWord w n) = twos w * twos (repWord w n) := by
      simp [twos, Nat.pow_add]
    rw [repWord, ta, threes_append, B_append, ih.1, ih.2.1, ih.2.2,
        Nat.pow_succ', Nat.pow_succ', geom, Nat.mul_add]
    exact ⟨rfl, rfl, by ac_rfl⟩

theorem signed_geom (P Q n : Nat) :
    ((P : Int) - Q) * geom P Q n = (↑(P^n) : Int) - ↑(Q^n) := by
  have h := congrArg Int.ofNat (telescope P Q n)
  change (↑(P ^ n + Q * geom P Q n) : Int) = ↑(Q ^ n + P * geom P Q n) at h
  rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul] at h
  rw [Int.sub_mul]
  omega

theorem det_identity (x y A C U V S T X Y : Int)
    (h : A * X = U - V) (k : C * Y = S - T) :
    (U - V) * (x*C - y*A) * T =
      (x*X*T + U*(y*Y)) * (A*C) - (U*S - V*T) * (y*A) := by
  calc
    _ = (A*X)*(x*C)*T + U*(y*A)*(C*Y) - (U*S-V*T)*(y*A) := by
      rw [h, k]; grind only
    _ = _ := by grind only

theorem gcd_cross {U V S T : Nat} (hc : Nat.Coprime U V) :
    Nat.gcd (gap (U*S) (V*T)) (gap U V) = Nat.gcd (gap U V) (gap S T) := by
  rw [Nat.gcd_comm (gap U V) (gap S T), Nat.gcd_left_eq_iff]
  intro k hk
  have hv := (gap_coprime hc).2.coprime_dvd_left hk
  have e := mmul (gap_iff.mp hk) (show S % k = S % k from rfl)
  rw [gap_iff, gap_iff, e]
  exact ⟨mcancel hv, fun h => mmul rfl h⟩

theorem pow_pair (w : Word) (n : Nat) : Nat.Coprime (twos w ^ n) (threes w ^ n) := by
  rw [three]
  exact (pair23 w.length (ones w)).pow n n

theorem cross_raw (u v : Word) (a b : Nat)
    (hdiv : totalD u v a b ∣ B (repWord u a ++ repWord v b)) :
    totalD u v a b ∣ gap (twos u ^ a) (threes u ^ a) * delta u v := by
  obtain ⟨h1,h2,h3⟩ := rep_eval u a
  obtain ⟨_,h4,h5⟩ := rep_eval v b
  rw [B_append, h1, h4, h3, h5] at hdiv
  have hc : Nat.Coprime (twos u^a * twos v^b) (threes u^a * threes v^b) := by
    rw [three, three]
    unfold twos
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
        ← Nat.pow_add, ← Nat.pow_add]
    exact pair23 _ _
  have ht : Nat.Coprime (totalD u v a b) (threes v ^ b) :=
    (gap_coprime hc).2.coprime_dvd_right (Nat.dvd_mul_left _ _)
  apply ht.dvd_of_dvd_mul_right
  rw [gap, delta, ← Int.natAbs_mul, ← Int.natAbs_natCast (threes v ^ b),
      ← Int.natAbs_mul, ← Int.natCast_dvd_natCast, Int.dvd_natAbs]
  rw [det_identity _ _ _ _ _ _ _ _ _ _ (signed_geom _ _ _) (signed_geom _ _ _)]
  apply Int.dvd_sub
  · apply Int.dvd_mul_of_dvd_left
    simpa only [Int.natCast_add, Int.natCast_mul] using Int.natCast_dvd_natCast.mpr hdiv
  · apply Int.dvd_mul_of_dvd_left
    unfold totalD gap
    rw [Int.natCast_mul, Int.natCast_mul]
    exact Int.natAbs_dvd_self

theorem base_dvd_pow {x n : Nat} (h : 0 < n) : x ∣ x^n := by
  simpa using Nat.pow_dvd_pow x (show 1 ≤ n from h)

theorem strip_core {d n : Nat} (h : d ∣ n) (hc : Nat.Coprime d 6) : d ∣ core23 n := by
  unfold core23
  have f := Nat.gcd_dvd_left n (6^n)
  rw [Nat.dvd_div_iff_mul_dvd f]
  exact ((hc.pow_right n).coprime_dvd_right (Nat.gcd_dvd_right _ _)).symm.mul_dvd_of_dvd_of_dvd f h

theorem two_block_cross_det_div {u v : Word} {a b : Nat}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hD : 0 < totalD u v a b)
    (hdiv : totalD u v a b ∣ B (repWord u a ++ repWord v b)) :
    totalD u v a b / commonD u v a b ∣ core23 (delta u v) := by
  have h := quotient hD (cross_raw u v a b hdiv)
  unfold totalD at h
  rw [gcd_cross (pow_pair u a)] at h
  by_cases hz : ones u = 0 ∧ ones v = 0
  · have hu : B u = 0 := by have := digit_pos u; omega
    have hv : B v = 0 := by have := digit_pos v; omega
    simp [delta, hu, hv, core23]
  apply strip_core h
  have hlen (w : Word) (hw : 0 < ones w) : 0 < w.length := by
    cases w <;> simp_all [ones]
  have hp : 2 ∣ twos u ^ a * twos v ^ b := by
    rcases Nat.eq_zero_or_pos (ones u) with e|e
    · exact Nat.dvd_mul_left_of_dvd (Nat.dvd_trans (base_dvd_pow (hlen v (by omega)))
        (base_dvd_pow hb)) _
    · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_trans (base_dvd_pow (hlen u e))
        (base_dvd_pow ha)) _
  have hq : 3 ∣ threes u ^ a * threes v ^ b := by
    rw [three, three]
    rcases Nat.eq_zero_or_pos (ones u) with e|e
    · exact Nat.dvd_mul_left_of_dvd (Nat.dvd_trans (base_dvd_pow (show 0 < ones v by omega))
        (base_dvd_pow hb)) _
    · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_trans (base_dvd_pow e) (base_dvd_pow ha)) _
  have hc : Nat.Coprime (twos u^a * twos v^b) (threes u^a * threes v^b) := by
    rw [three, three]
    unfold twos
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
        ← Nat.pow_add, ← Nat.pow_add]
    exact pair23 _ _
  obtain ⟨cx,cy⟩ := gap_coprime hc
  exact ((cx.coprime_dvd_right hp).mul_right (cy.coprime_dvd_right hq)).coprime_div_left
    (by
      rw [← gcd_cross (pow_pair u a)]
      exact Nat.gcd_dvd_left _ _)

-- Each expansion of D gives one of the two strict lower bounds.
theorem positive_box {U V S T : Nat}
    (hv : 0 < V) (ht : 0 < T) (h1 : V < U) (h2 : T < S)
    (hc : Nat.Coprime U V) :
    0 < gap (U*S) (V*T) ∧
    max U S < gap (U*S) (V*T) / Nat.gcd (gap U V) (gap S T) := by
  have h3 := Nat.mul_lt_mul_of_pos_right h1 ht
  have h4 := Nat.mul_lt_mul_of_pos_left h2 hv
  have h5 := Nat.mul_lt_mul_of_pos_left h2 (show 0 < U by omega)
  have e : gap (U*S) (V*T) = U*S - V*T := by unfold gap; omega
  have f : gap U V = U-V := by unfold gap; omega
  have g : gap S T = S-T := by unfold gap; omega
  refine ⟨by omega, ?_⟩
  have hd : Nat.gcd (gap U V) (gap S T) ∣ gap (U*S) (V*T) := by
    rw [← gcd_cross hc]
    exact Nat.gcd_dvd_left _ _
  apply Nat.lt_of_mul_lt_mul_right (a := Nat.gcd (gap U V) (gap S T))
  rw [Nat.div_mul_cancel hd, f, g, e]
  rcases Nat.le_total U S with h|h
  · rw [Nat.max_eq_right h]
    have w := Nat.mul_le_mul_left S (Nat.gcd_le_left (S-T) (Nat.sub_pos_of_lt h1))
    rw [Nat.mul_sub, Nat.mul_comm S U, Nat.mul_comm S V] at w
    omega
  · rw [Nat.max_eq_left h]
    have w := Nat.mul_le_mul_left U (Nat.gcd_le_right (U-V) (Nat.sub_pos_of_lt h2))
    rw [Nat.mul_sub] at w
    omega

theorem positive_exclude {u v : Word} {a b : Nat}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hu : threes u < twos u) (hv : threes v < twos v)
    (hd : 0 < delta u v) (hle : delta u v ≤ max (twos u ^ a) (twos v ^ b)) :
    ¬ (twos u ^ a * twos v ^ b - threes u ^ a * threes v ^ b ∣
        B (repWord u a ++ repWord v b)) := by
  intro h
  have pa : 0 < threes u ^ a := by rw [three]; exact Nat.pow_pos (Nat.pow_pos (by decide))
  have pb : 0 < threes v ^ b := by rw [three]; exact Nat.pow_pos (Nat.pow_pos (by decide))
  have h1 := Nat.pow_lt_pow_left hu (show a ≠ 0 by omega)
  have h2 := Nat.pow_lt_pow_left hv (show b ≠ 0 by omega)
  obtain ⟨pos, box⟩ := positive_box pa pb h1 h2 (pow_pair u a)
  have h3 := Nat.mul_lt_mul_of_pos_right h1 pb
  have h4 := Nat.mul_lt_mul_of_pos_left h2 (show 0 < twos u^a by omega)
  have e : totalD u v a b = twos u ^ a * twos v ^ b - threes u ^ a * threes v ^ b := by
    unfold totalD gap; omega
  rw [← e] at h
  have q := quotient pos (cross_raw u v a b h)
  rw [gcd_cross (pow_pair u a)] at q
  exact Nat.not_le_of_gt (Nat.lt_of_le_of_lt hle box) (Nat.le_of_dvd hd q)

theorem zeros (n : Nat) : threes (List.replicate n false) = 1 ∧
    B (List.replicate n false) = 0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => simp [List.replicate_succ, threes, B, ih.1, ih.2]

theorem spike_eval (j : Nat) :
    twos (spike j) = 2^(j+1) ∧ threes (spike j) = 3 ∧ B (spike j) = 1 := by
  simp [spike, twos, threes, B, (zeros j).1, (zeros j).2]

theorem no_positive_two_block_10j_10k {j k a b : Nat}
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hne : j ≠ k) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ¬ (2^(a*(j+1) + b*(k+1)) - 3^(a+b) ∣
        B (repWord (spike j) a ++ repWord (spike k) b)) := by
  obtain ⟨pj,qj,bj⟩ := spike_eval j
  obtain ⟨pk,qk,bk⟩ := spike_eval k
  have hj' : 3 < twos (spike j) := by
    rw [pj]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ j+1 by omega)
  have hk' : 3 < twos (spike k) := by
    rw [pk]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k+1 by omega)
  have ne : twos (spike j) ≠ twos (spike k) := by
    rw [pj, pk]
    rcases Nat.lt_or_gt_of_ne hne with l|l
    · exact Nat.ne_of_lt (Nat.pow_lt_pow_of_lt (by decide) (by omega))
    · exact Ne.symm (Nat.ne_of_lt (Nat.pow_lt_pow_of_lt (by decide) (by omega)))
  have de : delta (spike j) (spike k) = gap (twos (spike k)) (twos (spike j)) := by
    rw [delta, bj, bk, qj, qk, gap]
    simp
    <;> omega
  rw [Nat.pow_add, Nat.mul_comm a, Nat.mul_comm b, Nat.pow_mul, Nat.pow_mul,
      Nat.pow_add 3 a b, ← pj, ← pk, ← qj]
  rw [show threes (spike j) ^ b = threes (spike k) ^ b by rw [qj, qk]]
  apply positive_exclude ha hb (by omega) (by omega)
  · rw [de]; unfold gap; omega
  · have x := Nat.le_pow (a := twos (spike j)) ha
    have y := Nat.le_pow (a := twos (spike k)) hb
    rw [de]; unfold gap; omega

theorem no_positive_two_block_u_zero {u : Word} {a b : Nat}
    (hu : 3 ^ ones u < 2 ^ u.length) (ho : 1 ≤ ones u) (ha : 2 ≤ a) (hb : 1 ≤ b) :
    ¬ (2^(a*u.length + b) - 3^(a*ones u) ∣ B (repWord u a ++ repWord [false] b)) := by
  have h : threes u < twos u := by rw [three]; exact hu
  have de : delta u [false] = B u := by
    change ((B u : Int) * (2-1) - 0 * _).natAbs = B u
    simp
  have bound := Nat.le_trans (Nat.le_of_lt (digit_lt u)) (Nat.mul_le_mul_left (twos u) (Nat.le_of_lt h))
  have p := Nat.pow_le_pow_right (Nat.pow_pos (by decide : 0 < 2) : 0 < twos u) ha
  rw [Nat.pow_succ, Nat.pow_one] at p
  have res := positive_exclude (u := u) (v := [false]) (a := a) (b := b)
    (by omega) hb h (by decide) (by rw [de]; exact (digit_pos u).mpr ho)
    (by rw [de]; exact Nat.le_trans (Nat.le_trans bound p) (Nat.le_max_left _ _))
  rw [Nat.pow_add, Nat.mul_comm a, Nat.mul_comm a, Nat.pow_mul, Nat.pow_mul]
  rw [show twos [false] = 2 by rfl, show threes [false] = 1 by rfl,
      Nat.one_pow, Nat.mul_one, three] at res
  exact res

-- The two endpoints of the sliding half-window are complementary.
theorem discrete_crossing (f : Nat → Nat) (q n : Nat)
    (step : ∀ i, f i ≤ f (i+1) + 1 ∧ f (i+1) ≤ f i + 1)
    (ends : (f 0 ≤ q ∧ q ≤ f n) ∨ (f n ≤ q ∧ q ≤ f 0)) :
    ∃ i, i ≤ n ∧ f i = q := by
  induction n with
  | zero => exact ⟨0, Nat.le_refl _, by omega⟩
  | succ n ih =>
    by_cases h : f (n+1) = q
    · exact ⟨_, Nat.le_refl _, h⟩
    have := step n
    obtain ⟨i, hi, he⟩ := ih (by omega)
    exact ⟨i, by omega, he⟩

theorem take_step (w : Word) (i : Nat) :
    ones (w.take i) ≤ ones (w.take (i+1)) ∧ ones (w.take (i+1)) ≤ ones (w.take i) + 1 := by
  rw [List.take_add, count_append]
  have h (z : Word) : ones (z.take 1) ≤ 1 := by
    cases z with
    | nil => decide
    | cons x xs => cases x <;> simp [ones]
  have := h (w.drop i)
  omega

theorem necklace_halving_exists (w : Word) {p q : Nat}
    (hl : w.length = 2*p) (ho : ones w = 2*q) :
    ∃ x y u v : Word, w = x ++ y ∧ y ++ x = u ++ v ∧
      u.length = p ∧ v.length = p ∧ ones u = q ∧ ones v = q := by
  let a := w.take p
  let b := w.drop p
  have e : a ++ b = w := List.take_append_drop _ _
  have la : a.length = p := by simp [a, hl]; omega
  have lb : b.length = p := by simp [b, hl]; omega
  have s : ones a + ones b = 2*q := by rw [← count_append, e, ho]
  let f := fun i => ones (a.drop i) + ones (b.take i)
  have part (z : Word) (i : Nat) : ones (z.take i) + ones (z.drop i) = ones z := by
    rw [← count_append, List.take_append_drop]
  have step (i : Nat) : f i ≤ f (i+1)+1 ∧ f (i+1) ≤ f i+1 := by
    have := take_step a i
    have := take_step b i
    have := part a i
    have := part a (i+1)
    unfold f; omega
  have f0 : f 0 = ones a := by simp [f, ones]
  have fp : f p = ones b := by
    simp [f, List.drop_of_length_le (Nat.le_of_eq la), List.take_of_length_le (Nat.le_of_eq lb), ones]
  obtain ⟨i, hi, hf⟩ := discrete_crossing f q p step (by omega)
  refine ⟨a.take i, a.drop i ++ b, a.drop i ++ b.take i, b.drop i ++ a.take i,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← List.append_assoc, List.take_append_drop, e]
  · simp only [List.append_assoc, ← List.append_assoc (b.take i) (b.drop i),
      List.take_append_drop]
  · rw [List.length_append, List.length_drop (i := i), List.length_take (i := i), la, lb]; omega
  · rw [List.length_append, List.length_drop (i := i), List.length_take (i := i), la, lb]; omega
  · rw [count_append]; exact hf
  · have := part a i
    have := part b i
    rw [count_append]; unfold f at hf; omega

theorem halving_phi2_div {u v : Word} {p q : Nat}
    (hu : u.length = p ∧ ones u = q) (hv : v.length = p ∧ ones v = q)
    (hdiv : gap (2^(2*p)) (3^(2*q)) ∣ B (u ++ v)) :
    2^p + 3^q ∣ gap (B u) (B v) := by
  rw [Nat.mul_comm 2 p, Nat.mul_comm 2 q, Nat.pow_mul, Nat.pow_mul, B_append,
      three, hv.2, twos, hu.1] at hdiv
  have hd : 2^p + 3^q ∣ B u * 3^q + 2^p * B v := by
    have h := Nat.dvd_trans (gap_factor (2^p) (3^q) 2) hdiv
    simpa [geom, Nat.add_comm] using h
  have hc : Nat.Coprime (2^p + 3^q) (3^q) := by
    rw [Nat.Coprime, Nat.gcd_add_self_left]; exact pair23 _ _
  apply gap_iff.mpr
  apply mcancel hc
  obtain ⟨z, hz⟩ := hd
  apply Nat.mod_eq_mod_iff.mpr
  exact ⟨B v, z, by grind only⟩

-- Transport the cycle hypothesis to the split supplied by the sliding window.
theorem rotation_div (x y : Word)
    (hdiv : gap (twos (x ++ y)) (threes (x ++ y)) ∣ B (x ++ y)) :
    gap (twos (y ++ x)) (threes (y ++ x)) ∣ B (y ++ x) := by
  have ta (u v : Word) : twos (u ++ v) = twos u * twos v := by
    simp [twos, Nat.pow_add]
  have co : Nat.Coprime (twos (x ++ y)) (threes (x ++ y)) := by
    rw [three]; exact pair23 _ _
  rw [ta, threes_append] at co hdiv
  rw [ta, threes_append, Nat.mul_comm (twos y), Nat.mul_comm (threes y)]
  have hc := (gap_coprime co).1.coprime_dvd_right (Nat.dvd_mul_right (twos x) (twos y))
  apply hc.dvd_of_dvd_mul_left
  have d := Nat.dvd_mul_left_of_dvd hdiv (threes x)
  rw [B_append] at d ⊢
  rw [Nat.dvd_iff_mod_eq_zero] at d ⊢
  refine Eq.trans ?_ d
  have e := gap_iff.mp (Nat.dvd_refl (gap (twos x * twos y) (threes x * threes y)))
  rw [Nat.mul_add, Nat.mul_add (threes x), Nat.add_comm ((threes x) * (B x * threes y)),
      ← Nat.mul_assoc (twos x) (twos y), Nat.mul_comm (B x) (threes y),
      ← Nat.mul_assoc (threes x) (threes y)]
  exact madd (by ac_rfl) (mmul e rfl)

theorem necklace_phi2 (w : Word) {p q : Nat}
    (hl : w.length = 2*p) (ho : ones w = 2*q)
    (hdiv : gap (2^w.length) (3^ones w) ∣ B w) :
    ∃ x y u v : Word, w = x ++ y ∧ y ++ x = u ++ v ∧
      u.length = p ∧ v.length = p ∧ ones u = q ∧ ones v = q ∧
      2^p + 3^q ∣ gap (B u) (B v) := by
  obtain ⟨x,y,u,v,hw,hr,lu,lv,ou,ov⟩ := necklace_halving_exists w hl ho
  refine ⟨x,y,u,v,hw,hr,lu,lv,ou,ov,halving_phi2_div ⟨lu,ou⟩ ⟨lv,ov⟩ ?_⟩
  rw [← three, hw] at hdiv
  have h := rotation_div x y hdiv
  rw [hr, twos, three, List.length_append, count_append, lu, lv, ou, ov,
    ← Nat.two_mul, ← Nat.two_mul] at h
  exact h

-- Finite sums in the order of their index list.
def sigma (l : List Nat) (f : Nat → Nat) := (l.map f).sum

theorem scons (x : Nat) (l : List Nat) (f : Nat → Nat) :
    sigma (x::l) f = f x + sigma l f := by simp [sigma]

theorem smap (l : List Nat) (u f : Nat → Nat) :
    sigma (l.map u) f = sigma l (fun i => f (u i)) := by simp [sigma, Function.comp_def]

theorem scongr {l : List Nat} {f g : Nat → Nat} (h : ∀ i ∈ l, f i = g i) :
    sigma l f = sigma l g := congrArg List.sum (List.map_congr_left h)

theorem sscale (l : List Nat) (x : Nat) (f : Nat → Nat) :
    x * sigma l f = sigma l (fun i => x * f i) := by
  induction l with
  | nil => simp [sigma]
  | cons i l ih => rw [scons, scons, Nat.mul_add, ih]

theorem sadd (l : List Nat) (f g : Nat → Nat) :
    sigma l f + sigma l g = sigma l (fun i => f i + g i) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [scons, scons, scons, ← ih]; ac_rfl

theorem smod {l : List Nat} {f g : Nat → Nat} {n : Nat}
    (h : ∀ i ∈ l, f i % n = g i % n) : sigma l f % n = sigma l g % n := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [scons, scons]
    exact madd (h i (by simp)) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem sperm {l r : List Nat} (h : l.Perm r) (f : Nat → Nat) : sigma l f = sigma r f := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [scons, scons, ih]
  | swap x y l => rw [scons, scons, scons, scons]; ac_rfl
  | trans _ _ ih ik => exact ih.trans ik

theorem restricted {s : List Nat} (hs : s.Nodup) {g : Nat}
    (hb : ∀ i ∈ s, i < g) (f : Nat → Nat) :
    sigma s f = sigma (List.range g) (fun i => if i ∈ s then f i else 0) := by
  let p := fun i => decide (i ∈ s)
  have nd : ((List.range g).filter p).Nodup := List.Pairwise.filter p List.nodup_range
  have perm : s.Perm ((List.range g).filter p) := by
    apply (List.perm_ext_iff_of_nodup hs nd).mpr
    intro i
    simp only [List.mem_filter, List.mem_range, p, decide_eq_true_eq]
    exact ⟨fun h => ⟨hb i h,h⟩, And.right⟩
  rw [sperm perm f]
  suffices ∀ l : List Nat, sigma (l.filter p) f = sigma l (fun i => if i ∈ s then f i else 0)
    from this _
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.filter_cons, scons]
    by_cases h : x ∈ s <;> simp [p, h, scons, show sigma (l.filter (fun i => decide (i ∈ s))) f =
        sigma l (fun i => if i ∈ s then f i else 0) from ih]

def wt (P Q g i : Nat) := P^i * Q^(g-1-i)

theorem num_range (P Q g : Nat) (f : Nat → Nat) :
    numerator P Q ((List.range g).map f) =
      sigma (List.range g) (fun i => f i * wt P Q g i) := by
  induction g generalizing f with
  | zero => rfl
  | succ g ih =>
    rw [List.range_succ_eq_map, List.map_cons, numerator, List.length_map,
        List.length_map, List.length_range, List.map_map, ih, scons, smap, sscale]
    congr 1
    · simp [wt]
    · apply scongr
      intro i _
      simp only [Function.comp_apply, wt, Nat.pow_succ', Nat.succ_sub_one,
        show g - i.succ = g-1-i by omega]
      ac_rfl

theorem geom_sum (P Q g : Nat) : geom P Q g = sigma (List.range g) (wt P Q g) := by
  have h (l : List Nat) : numerator P Q (l.map (fun _ => 1)) = geom P Q l.length := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.map_cons, numerator, List.length_map, ih,
        List.length_cons, geom, Nat.one_mul]
  have e := h (List.range g)
  rw [List.length_range, num_range] at e
  simpa only [Nat.one_mul] using e.symm

theorem mixed_sum (P Q g x y : Nat) {s : List Nat}
    (hs : s.Nodup) (hb : ∀ i ∈ s, i < g) :
    numerator P Q ((List.range g).map (fun i => if i ∈ s then y else x)) +
      x * sigma s (wt P Q g) = x * geom P Q g + y * sigma s (wt P Q g) := by
  rw [num_range, restricted hs hb, geom_sum, sscale, sscale, sscale, sadd, sadd]
  apply scongr
  intro i _
  by_cases e : i ∈ s <;> simp [e, Nat.add_comm]

theorem ap_nodup {g m k : Nat} (t : Nat) (hg : 0 < g)
    (hk : k ≤ g / Nat.gcd g m) : (posAP g m k t).Nodup := by
  unfold posAP List.Nodup
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ List.nodup_range
  intro i j hi hj ne e
  rw [List.mem_range] at hi hj
  have w : g ∣ gap (t + i*m) (t + j*m) := gap_iff.mpr e
  have ee : gap (t + i*m) (t + j*m) = m * gap i j := by
    rw [← gap_mul, Nat.mul_comm m i, Nat.mul_comm m j]
    unfold gap; omega
  rw [ee] at w
  have z := Nat.le_of_dvd (show 0 < gap i j by unfold gap; omega) (quotient hg w)
  unfold gap at z; omega

theorem ap_bound {g m k t : Nat} (hg : 0 < g) : ∀ i ∈ posAP g m k t, i < g := by
  intro i hi
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
  exact Nat.mod_lt _ hg

theorem full_perm {c s : Nat} (hc : 0 < c) (h : Nat.Coprime c s) :
    (posAP c s c 0).Perm (List.range c) := by
  have nd := ap_nodup (m := s) (k := c) 0 hc (by simp [h.gcd_eq_one])
  have sub : posAP c s c 0 ⊆ List.range c :=
    fun _ hi => List.mem_range.mpr (ap_bound hc _ hi)
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro i
  refine ⟨fun e => sub e, fun e => ?_⟩
  apply Classical.byContradiction
  intro hn
  have big : (i :: posAP c s c 0).Nodup := List.nodup_cons.mpr ⟨hn,nd⟩
  have bad := big.length_le_of_subset (l₂ := List.range c) (by
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact e
    · exact sub hj)
  simp [posAP] at bad
  exact Nat.not_succ_le_self c bad

theorem multi_perm {c s : Nat} (hc : 0 < c) (h : Nat.Coprime c s)
    (l : Nat) (f : Nat → Nat) :
    sigma (posAP c s (c*l) 0) f = l * sigma (List.range c) f := by
  induction l with
  | zero => simp [posAP, sigma]
  | succ l ih =>
    have e : posAP c s (c*l.succ) 0 = posAP c s (c*l) 0 ++ posAP c s c 0 := by
      unfold posAP
      rw [Nat.mul_succ, List.range_add, List.map_append, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, Nat.zero_add, Nat.add_mul, Nat.mul_assoc,
        Nat.mul_add_mod]
    have app (x y : List Nat) : sigma (x ++ y) f = sigma x f + sigma y f := by
      simp [sigma]
    rw [e, app, ih, sperm (full_perm hc h), Nat.succ_mul]

-- Reduction of a homogeneous monomial at its wrapped exponent.
theorem wrap_term {P Q g n : Nat} (hg : 0 < g) (h : P^g%n = Q^g%n)
    (i L : Nat) (hi : i ≤ L) :
    (Q^L * wt P Q g (i%g))%n = (Q^(g-1) * (P^i * Q^(L-i)))%n := by
  have hb := Nat.mod_lt i hg
  have e : P^i%n = (P^(i%g) * Q^(g*(i/g)))%n := by
    calc
      _ = (P^(i%g) * P^(g*(i/g)))%n := by rw [← Nat.pow_add, Nat.mod_add_div]
      _ = _ := by
        rw [Nat.pow_mul P g, Nat.pow_mul Q g]
        exact mmul rfl (mpow h _)
  refine Eq.trans ?_ (mmul rfl (mmul e rfl)).symm
  have ex : L + (g-1-i%g) = g-1 + (g*(i/g) + (L-i)) := by
    have := Nat.mod_add_div i g; omega
  unfold wt
  rw [Nat.mul_left_comm (Q^L), ← Nat.pow_add, ex, Nat.pow_add, Nat.pow_add Q (g*(i/g))]
  ac_rfl

theorem wrap_sum {P Q g n : Nat} (hg : 0 < g) (h : P^g%n = Q^g%n)
    (m k t : Nat) :
    (Q^(t + (k-1)*m) * sigma (posAP g m k t) (wt P Q g))%n =
    (Q^(g-1) * (P^t * geom (P^m) (Q^m) k))%n := by
  rw [posAP, smap, geom_sum, sscale, sscale, sscale]
  apply smod
  intro i hi
  rw [List.mem_range] at hi
  have e := Nat.mul_le_mul_right m (show i ≤ k-1 by omega)
  rw [wrap_term hg h _ _ (by omega)]
  have r : t+(k-1)*m-(t+i*m) = m*(k-1-i) := by
    rw [Nat.mul_comm m, Nat.sub_mul (k-1) i m]; omega
  rw [r, Nat.pow_add P, Nat.mul_comm i m, Nat.pow_mul P m, Nat.pow_mul Q m, wt]
  ac_rfl

-- Substitute A = P^d, B = Q^d and s = m/d. The two exponents on Q
-- become d*(c-1) and (k-1)*m. No valuation formula is needed.
theorem permutation_congruence {A B c s k : Nat} (hc : 0 < c)
    (h : Nat.Coprime c s) (hd : c ∣ k) :
    (B^(c-1) * geom (A^s) (B^s) k) % gap (A^c) (B^c) =
    (B^((k-1)*s) * (k/c) * geom A B c) % gap (A^c) (B^c) := by
  have w := wrap_sum hc (gap_iff.mp (Nat.dvd_refl (gap (A^c) (B^c)))) s k 0
  have e := multi_perm hc h (k/c) (wt A B c)
  rw [Nat.mul_div_cancel' hd, ← geom_sum] at e
  rw [e, Nat.zero_add, Nat.pow_zero, Nat.one_mul, ← Nat.mul_assoc] at w
  exact w.symm

-- Euclid on exponents, cancelling a power of Q at each remainder step.
theorem power_gcd {P Q n a b : Nat} (hc : Nat.Coprime n Q)
    (ha : P^a%n = Q^a%n) (hb : P^b%n = Q^b%n) :
    P^(Nat.gcd a b)%n = Q^(Nat.gcd a b)%n := by
  induction a, b using Nat.gcd.induction with
  | H0 b => rw [Nat.gcd_zero_left]; exact hb
  | H1 a b _ ih =>
    rw [Nat.gcd_rec]
    apply ih _ ha
    apply mcancel (hc.pow_right (a*(b/a)))
    have e := mpow ha (b/a)
    rw [← Nat.pow_mul, ← Nat.pow_mul] at e
    refine (mmul e.symm rfl).trans ?_
    rw [← Nat.pow_add, ← Nat.pow_add, Nat.add_comm (a*(b/a)), Nat.mod_add_div]
    exact hb

theorem geom_add (P Q a b : Nat) :
    geom P Q (a+b) = Q^b * geom P Q a + P^a * geom P Q b := by
  induction a with
  | zero => simp [geom]
  | succ a ih =>
    rw [Nat.succ_add, geom, ih, geom, Nat.pow_add, Nat.pow_succ]
    simp only [Nat.mul_add]
    ac_rfl

theorem geom_prod (P Q a b : Nat) :
    geom P Q (a*b) = geom P Q a * geom (P^a) (Q^a) b := by
  induction b with
  | zero => simp [geom]
  | succ b ih =>
    rw [Nat.mul_succ, Nat.add_comm (a*b), geom_add, ih, geom, Nat.pow_mul,
        Nat.mul_add (geom P Q a)]
    ac_rfl

theorem geom_count {P Q : Nat} (hp : 0 < P) (hq : 0 < Q) (n : Nat) :
    n ≤ geom P Q n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [geom]
    have := Nat.le_mul_of_pos_left (geom P Q n) hp
    have := Nat.pow_pos (n := n) hq
    omega

theorem amgm (a b : Nat) : 2 * a * b ≤ a*a+b*b := by
  rcases Nat.le_total a b with h|h
  · have := Nat.mul_le_mul_left (b-a) h
    rw [Nat.sub_mul, Nat.sub_mul] at this
    have := Nat.mul_le_mul_right a h
    have := Nat.mul_le_mul_right b h
    grind
  · have := Nat.mul_le_mul_left (a-b) h
    rw [Nat.sub_mul, Nat.sub_mul] at this
    have := Nat.mul_le_mul_right a h
    have := Nat.mul_le_mul_right b h
    grind

-- Endpoint AM-GM and a separate bound on all interior monomials.
theorem size_tail {P Q t r : Nat} (hp : 0 < P) (hq : 0 < Q) (ht : 0 < t)
    (hr : 2 ≤ r) (hg : 3 ≤ t*r) :
    r * (P*Q) ≤ geom (P^t) (Q^t) r := by
  obtain ⟨n, en⟩ : ∃ n, r = n+2 := ⟨r-2, by omega⟩
  subst r
  have hex : 2 ≤ t*(n+1) := by
    rw [Nat.mul_add, Nat.mul_one]
    rw [Nat.mul_add, Nat.mul_two] at hg
    omega
  have e (A B : Nat) : geom A B (n+2) =
      (A^(n+1) + B^(n+1)) + (A*B)*geom A B n := by
    have f := telescope A B n
    have g := congrArg (fun x => A*x) f
    change A * (A^n + B * geom A B n) = A * (B^n + A * geom A B n) at g
    rw [geom, geom, Nat.pow_succ A n]
    grind only
  have pa := Nat.pow_le_pow_right hp hex
  have pb := Nat.pow_le_pow_right hq hex
  rw [Nat.pow_succ, Nat.pow_one] at pa pb
  have ends : 2*(P*Q) ≤ (P^t)^(n+1) + (Q^t)^(n+1) := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.mul_assoc]
    exact Nat.le_trans (amgm _ _) (Nat.add_le_add pa pb)
  have mid := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_pow (a := P) ht) (Nat.le_pow (a := Q) ht))
      (geom_count (P := P^t) (Q := Q^t) (Nat.pow_pos hp) (Nat.pow_pos hq) n)
  rw [e, Nat.add_mul, Nat.add_comm (n*(P*Q)), Nat.mul_comm n]
  exact Nat.add_le_add ends mid

theorem size_from_bound {P Q d c g k h : Nat}
    (hp : 0 < P) (hq : 0 < Q) (hg : 3 ≤ g) (hd : 0 < d) (hc : 0 < c)
    (hcg : c ∣ g/d) (hdg : d ∣ g) (hck : c ∣ k) (hk : 0 < k) (hkg : k < g/d)
    (hh : h ∣ geom P Q g) (bound : h ∣ (k/c) * geom (P^d) (Q^d) c) :
    P*Q < geom P Q g / h := by
  let r := g/d/c
  have er : c*r = g/d := Nat.mul_div_cancel' hcg
  have eg : d*c*r = g := by rw [Nat.mul_assoc, er, Nat.mul_div_cancel' hdg]
  have ek := Nat.mul_div_cancel' hck
  have hl : k/c < r := Nat.lt_of_mul_lt_mul_left (a := c) (by rw [ek, er]; exact hkg)
  have hk' : 0 < k/c := Nat.div_pos (Nat.le_of_dvd hk hck) hc
  have mid := geom_pos (P := P^d) (Q := Q^d) (Nat.pow_pos hq) hc
  have hle := Nat.le_of_dvd (Nat.mul_pos hk' mid) bound
  have tail := size_tail hp hq (Nat.mul_pos hd hc) (show 2 ≤ r by omega) (by rw [eg]; exact hg)
  apply Nat.lt_of_mul_lt_mul_right (a := h)
  rw [Nat.div_mul_cancel hh]
  calc
    P*Q*h ≤ P*Q*(k/c * geom (P^d) (Q^d) c) := Nat.mul_le_mul_left _ hle
    _ = geom (P^d) (Q^d) c * (k/c * (P*Q)) := by ac_rfl
    _ < geom (P^d) (Q^d) c * (r * (P*Q)) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hl (Nat.mul_pos hp hq)) mid
    _ ≤ geom P Q (d*c) * geom (P^(d*c)) (Q^(d*c)) r := by
      rw [geom_prod]
      exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (geom_pos hq hd)) tail
    _ = geom P Q g := by rw [← geom_prod, eg]

theorem geom_coprime {P Q g : Nat} (h : Nat.Coprime P Q) (hg : 0 < g) :
    Nat.Coprime (geom P Q g) P ∧ Nat.Coprime (geom P Q g) Q := by
  obtain ⟨x,y⟩ := gap_coprime (h.pow g g)
  have d := gap_factor P Q g
  exact ⟨(x.coprime_dvd_left d).coprime_dvd_right (base_dvd_pow hg),
    (y.coprime_dvd_left d).coprime_dvd_right (base_dvd_pow hg)⟩

theorem exponent_gcd {g m k d : Nat} (hd : d = Nat.gcd g m) (hp : 0 < d) :
    Nat.gcd g (m*k) = d * Nat.gcd (g/d) k := by
  have co : Nat.Coprime (g/d) (m/d) := by
    subst d; exact Nat.coprime_div_gcd_div_gcd hp
  have eg : d*(g/d) = g := Nat.mul_div_cancel' (hd ▸ Nat.gcd_dvd_left _ _)
  have em : d*(m/d) = m := Nat.mul_div_cancel' (hd ▸ Nat.gcd_dvd_right _ _)
  calc
    _ = Nat.gcd (d*(g/d)) (d*(m/d*k)) := by rw [← Nat.mul_assoc, em, eg]
    _ = _ := by rw [Nat.gcd_mul_left, co.symm.gcd_mul_left_cancel_right]

theorem lower_mod {a b n d : Nat} (hd : d ∣ n) (h : a % n = b % n) :
    a % d = b % d := by
  rw [← Nat.mod_mod_of_dvd a hd, ← Nat.mod_mod_of_dvd b hd, h]

-- Reduce both geometric sums modulo their gcd. Euclid gives the
-- smaller period d*c. The permutation congruence then removes the stride.
theorem cyclic_ap_gcd_bound {P Q g m k d c : Nat}
    (hp : 0 < P) (hq : 0 < Q) (co : Nat.Coprime P Q)
    (hg : 3 ≤ g) (hm : 1 ≤ m) (_hmg : m < g) (hk : 1 ≤ k)
    (hd : d = Nat.gcd g m) (hc : c = Nat.gcd (g/d) k) (hkg : k < g/d) :
    Nat.gcd (geom P Q g) (geom (P^m) (Q^m) k) ∣ (k/c) * geom (P^d) (Q^d) c ∧
    P*Q < geom P Q g / Nat.gcd (geom P Q g) (geom (P^m) (Q^m) k) := by
  let h := Nat.gcd (geom P Q g) (geom (P^m) (Q^m) k)
  have hG : h ∣ geom P Q g := Nat.gcd_dvd_left _ _
  have hH : h ∣ geom (P^m) (Q^m) k := Nat.gcd_dvd_right _ _
  have pd : 0 < d := by rw [hd]; exact Nat.gcd_pos_of_pos_right _ hm
  have pc : 0 < c := by rw [hc]; exact Nat.gcd_pos_of_pos_right _ hk
  have dg : d ∣ g := by rw [hd]; exact Nat.gcd_dvd_left _ _
  have dm : d ∣ m := by rw [hd]; exact Nat.gcd_dvd_right _ _
  have cg : c ∣ g/d := by rw [hc]; exact Nat.gcd_dvd_left _ _
  have ck : c ∣ k := by rw [hc]; exact Nat.gcd_dvd_right _ _
  have hQ := (geom_coprime co (show 0 < g by omega)).2.coprime_dvd_left hG
  have h1 := gap_iff.mp (Nat.dvd_trans hG (gap_factor _ _ _))
  have h2 := gap_iff.mp (Nat.dvd_trans hH (gap_factor _ _ _))
  rw [← Nat.pow_mul, ← Nat.pow_mul] at h2
  have h3 := power_gcd hQ h1 h2
  rw [exponent_gcd hd pd, ← hc, Nat.pow_mul, Nat.pow_mul] at h3
  have cop : Nat.Coprime c (m/d) := by
    apply Nat.Coprime.coprime_dvd_left cg
    subst d; exact Nat.coprime_div_gcd_div_gcd pd
  have per := lower_mod (gap_iff.mpr h3) (permutation_congruence pc cop ck)
  rw [← Nat.pow_mul P d (m/d), ← Nat.pow_mul Q d (m/d), Nat.mul_div_cancel' dm,
      Nat.mul_assoc _ (k/c), Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hH _)] at per
  have bound : h ∣ k/c * geom (P^d) (Q^d) c :=
    ((hQ.pow_right d).pow_right _).dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero per.symm)
  exact ⟨bound, size_from_bound hp hq hg pd pc cg dg ck hk hkg hG bound⟩

theorem ap_reduction {P Q g m k t x y : Nat}
    (hg : 0 < g) (hk : k ≤ g / Nat.gcd g m) (co : Nat.Coprime P Q)
    (hd : gap (P^g) (Q^g) ∣ numerator P Q
      ((List.range g).map (fun i => if i ∈ posAP g m k t then y else x))) :
    geom P Q g ∣ geom (P^m) (Q^m) k * gap x y := by
  let G := geom P Q g
  let S := sigma (posAP g m k t) (wt P Q g)
  let N := numerator P Q ((List.range g).map (fun i => if i ∈ posAP g m k t then y else x))
  have hn : G ∣ N := Nat.dvd_trans (gap_factor _ _ _) hd
  have e : N + x*S = x*G + y*S := mixed_sum P Q g x y (ap_nodup t hg hk) (ap_bound hg)
  have ds : G ∣ S * gap x y := by
    rw [← gap_mul, gap_iff, Nat.mul_comm S x, Nat.mul_comm S y]
    obtain ⟨z,hz⟩ := hn
    rw [hz] at e
    exact Nat.mod_eq_mod_iff.mpr ⟨z,x,by rw [Nat.add_comm, Nat.mul_comm z, e, Nat.add_comm]⟩
  obtain ⟨cp,cq⟩ := geom_coprime co hg
  have w := wrap_sum hg (gap_iff.mp (gap_factor P Q g)) m k t
  have v := mmul w (show (gap x y)%G = (gap x y)%G from rfl)
  rw [Nat.mul_assoc _ (sigma _ _) _, Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd ds _),
      Nat.mul_assoc (Q^(g-1)), Nat.mul_assoc (P^t)] at v
  exact (cp.pow_right t).dvd_of_dvd_mul_left
    ((cq.pow_right (g-1)).dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero v.symm)) -- cancel both units

-- Distinct words give distinct digits. The weaker digit_lt already
-- suffices here, and digit_width records the sharp bound separately.
theorem no_cyclic_ap_equal_blocks {p q g m k : Nat} (t : Nat)
    (_hp : 2 ≤ p) (_hq : 1 ≤ q) (_hqp : q < p)
    (hg : 3 ≤ g) (hm : 1 ≤ m) (hmg : m < g)
    (hk : 1 ≤ k) (hkg : k < g / Nat.gcd g m)
    (u v : Word) (hu : u.length = p ∧ ones u = q) (hv : v.length = p ∧ ones v = q)
    (hne : u ≠ v) :
    ¬ (gap (2^(g*p)) (3^(g*q)) ∣ B (apWord u v g m k t)) := by
  intro hd
  let f := fun i => if i ∈ posAP g m k t then v else u
  have hw : ∀ w ∈ (List.range g).map f, twos w = 2^p ∧ threes w = 3^q := by
    intro w h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    unfold f
    split <;> simp [twos, three, hu.1, hu.2, hv.1, hv.2]
  have bridge := (block_bridge _ hw).2.2
  have ef : B ∘ f = fun i => if i ∈ posAP g m k t then B v else B u := by
    funext i
    simp only [Function.comp_apply, f]; split <;> rfl
  rw [List.map_map, ef] at bridge
  change gap (2^(g*p)) (3^(g*q)) ∣ B ((List.range g).map f).flatten at hd
  rw [bridge, Nat.mul_comm g p, Nat.mul_comm g q, Nat.pow_mul, Nat.pow_mul] at hd
  have gp : 0 < g := by omega
  have pp : 0 < 2^p := Nat.pow_pos (by decide)
  have pq : 0 < 3^q := Nat.pow_pos (by decide)
  have div := ap_reduction gp (Nat.le_of_lt hkg) (pair23 p q) hd
  have quo := quotient (geom_pos pq gp) div
  have big := (cyclic_ap_gcd_bound pp pq (pair23 p q) hg hm hmg hk rfl rfl hkg).2
  have ne : B u ≠ B v := fun h =>
    hne (digit_inj u v (hu.1.trans hv.1.symm) (hu.2.trans hv.2.symm) h)
  have le := Nat.le_of_dvd (show 0 < gap (B u) (B v) by unfold gap; omega) quo
  have x := digit_lt u
  have y := digit_lt v
  rw [twos, three, hu.1, hu.2] at x
  rw [twos, three, hv.1, hv.2] at y
  unfold gap at le
  omega

end CyclotomicAP
