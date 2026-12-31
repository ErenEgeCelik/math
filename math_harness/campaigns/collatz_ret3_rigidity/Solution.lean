import Init

namespace Ret3

/-!
# Three-Return Incidence, Geometric Divisor Rigidity, and Ordered AP-Gap Exclusion

Pure core Lean 4.37.1 (`0 sorry`, `0 native_decide`, zero Mathlib).
Formalizes:
1. Exact AP shifted determinant & missing quadratic moment (`ap_det`, `ap_missing_row`).
2. Geometric divisor rigidity (`telescope`, `factor`, `bounds`, `rigidity`, `no_mixed`,
   `threes_append`, `B_append`, `block_bridge`, `no_mixed_word`).
3. Signed AP projection bound (`signed_bound`, `ap_gap_bound`).
4. End-to-end Boolean-word exclusion of `1^a (100)^c (10)^b` for ALL
   `1 ≤ a, 1 ≤ b, 1 ≤ c, a ≤ 3*c, c ≤ b` (`no_ordered_region`).
-/

def first (h q y z : Nat) := h * y + (h + h * q) * z
def second (h q y z : Nat) := h * h * y + (h + h * q) * (h + h * q) * z

theorem ap_det (h q : Nat) :
    h * ((h + h * q) * (h + h * q)) - (h * h) * (h + h * q) =
    h * (h * q) * (h + h * q) := by
  rw [← Nat.mul_assoc h (h + h * q), Nat.mul_add h h (h * q),
      Nat.add_mul, Nat.add_sub_cancel_left]

theorem ap_missing_row (m h q y z : Nat) (hw : m ∣ first h q y z) :
    m ∣ second h q y z ↔ m ∣ (h * q) * (h + h * q) * z := by
  have e : second h q y z = h * first h q y z + (h * q) * (h + h * q) * z := by
    unfold first second
    rw [Nat.add_mul h (h * q) (h + h * q), Nat.add_mul, Nat.mul_add h (h * y),
        ← Nat.mul_assoc h h y, ← Nat.mul_assoc h (h + h * q) z, Nat.add_assoc]
  rw [e]
  exact (Nat.dvd_add_iff_right (Nat.dvd_mul_left_of_dvd hw h)).symm

def geom (P Q : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => Q ^ n + P * geom P Q n

def numerator (P Q : Nat) : List Nat → Nat
  | [] => 0
  | b :: bs => b * Q ^ bs.length + P * numerator P Q bs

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

theorem factor (P Q n : Nat) : geom P Q n ∣ P ^ n - Q ^ n := by
  have ht := telescope P Q n
  have he : P ^ n - Q ^ n = P * geom P Q n - Q * geom P Q n := by omega
  rw [he]
  exact Nat.dvd_sub (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)

theorem bounds (P Q lo hi : Nat) (bs : List Nat)
    (hr : ∀ b ∈ bs, lo ≤ b ∧ b ≤ hi) :
    lo * geom P Q bs.length ≤ numerator P Q bs ∧
    numerator P Q bs ≤ hi * geom P Q bs.length := by
  induction bs with
  | nil => simp [numerator, geom]
  | cons b bs ih =>
    obtain ⟨hl, hu⟩ := hr b (by simp)
    obtain ⟨il, iu⟩ := ih (fun a ha => hr a (List.mem_cons_of_mem _ ha))
    rw [List.length_cons, geom, numerator, Nat.mul_add lo, Nat.mul_add hi,
        Nat.mul_left_comm lo P, Nat.mul_left_comm hi P]
    exact ⟨Nat.add_le_add (Nat.mul_le_mul_right _ hl) (Nat.mul_le_mul_left _ il),
           Nat.add_le_add (Nat.mul_le_mul_right _ hu) (Nat.mul_le_mul_left _ iu)⟩

private theorem head_le {P t x y u v : Nat} (hp : 0 < P) (hc : Nat.Coprime P t)
    (e : x * t + P * u = y * t + P * v) (hw : x < y + P) : x ≤ y := by
  have hd : P ∣ (x - y) * t := by
    rw [Nat.sub_mul, show x * t - y * t = P * v - P * u by omega]
    exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
  have hz := Nat.eq_zero_of_dvd_of_lt (hc.dvd_of_dvd_mul_right hd)
    (show x - y < P by omega)
  omega

private theorem peel {P Q lo hi c : Nat} (hp : 0 < P) (hc : Nat.Coprime P Q)
    (hw : hi < lo + P) (hl : lo ≤ c) (hu : c ≤ hi)
    (bs : List Nat) (hr : ∀ b ∈ bs, lo ≤ b ∧ b ≤ hi)
    (he : numerator P Q bs = c * geom P Q bs.length) :
    ∀ b ∈ bs, b = c := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨hbl, hbu⟩ := hr b (by simp)
    rw [numerator, List.length_cons, geom, Nat.mul_add c, Nat.mul_left_comm c P] at he
    have hq := hc.pow_right bs.length
    have hb : b = c := Nat.le_antisymm (head_le hp hq he (by omega))
      (head_le hp hq he.symm (by omega))
    rw [hb] at he
    have ht := Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel he)
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · exact h.trans hb
    · exact ih (fun x hx => hr x (List.mem_cons_of_mem _ hx)) ht a h

theorem rigidity {P Q lo hi : Nat} (hp : 0 < P) (hq : 0 < Q)
    (hc : Nat.Coprime P Q) (hw : hi < lo + P)
    (bs : List Nat) (hr : ∀ b ∈ bs, lo ≤ b ∧ b ≤ hi)
    (hd : geom P Q bs.length ∣ numerator P Q bs) :
    ∃ c, ∀ b ∈ bs, b = c := by
  cases bs with
  | nil => exact ⟨0, by simp⟩
  | cons b bs =>
    obtain ⟨c, he⟩ := hd
    rw [Nat.mul_comm _ c] at he
    have hg : 0 < geom P Q (b :: bs).length := by
      rw [List.length_cons, geom]
      exact Nat.add_pos_left (Nat.pow_pos_iff.mpr (Or.inl hq)) _
    have hs := bounds P Q lo hi (b :: bs) hr
    rw [he] at hs
    exact ⟨c, peel hp hc hw (Nat.le_of_mul_le_mul_right hs.1 hg)
      (Nat.le_of_mul_le_mul_right hs.2 hg) _ hr he⟩

theorem no_mixed {P Q lo hi : Nat} (hp : 0 < P) (hq : 0 < Q)
    (hc : Nat.Coprime P Q) (hw : hi < lo + P)
    (bs : List Nat) (hr : ∀ b ∈ bs, lo ≤ b ∧ b ≤ hi)
    (hm : ∃ x ∈ bs, ∃ y ∈ bs, x ≠ y) :
    ¬ (P ^ bs.length - Q ^ bs.length ∣ numerator P Q bs) := by
  intro hd
  obtain ⟨c, h⟩ := rigidity hp hq hc hw bs hr (Nat.dvd_trans (factor P Q _) hd)
  obtain ⟨x, hx, y, hy, hn⟩ := hm
  exact hn ((h x hx).trans (h y hy).symm)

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

theorem no_mixed_word {P Q lo hi : Nat} (hp : 0 < P) (hq : 0 < Q)
    (hc : Nat.Coprime P Q) (hw : hi < lo + P)
    (ws : List Word) (he : ∀ w ∈ ws, twos w = P ∧ threes w = Q)
    (hr : ∀ w ∈ ws, lo ≤ B w ∧ B w ≤ hi)
    (hm : ∃ u ∈ ws, ∃ v ∈ ws, B u ≠ B v) :
    ¬ (twos ws.flatten - threes ws.flatten ∣ B ws.flatten) := by
  obtain ⟨ip, iq, ib⟩ := block_bridge ws he
  rw [ip, iq, ib, ← List.length_map (as := ws) B]
  apply no_mixed hp hq hc hw
  · intro b hb
    obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hb
    exact hr w hw'
  · obtain ⟨u, hu, v, hv, hne⟩ := hm
    exact ⟨B u, List.mem_map_of_mem hu, B v, List.mem_map_of_mem hv, hne⟩

theorem signed_bound {D Bv R U V K : Nat}
    (he : D + R * U = Bv + R * V) (hc : Nat.Coprime D R)
    (hd : D ∣ Bv) (hu : U < K) (hv : V < K) (hne : U ≠ V) :
    D < K := by
  have h₁ : D ∣ R * (U - V) := by
    rw [Nat.mul_sub, show R * U - R * V = Bv - D by omega]
    exact Nat.dvd_sub hd (Nat.dvd_refl _)
  have h₂ : D ∣ R * (V - U) := by
    rw [Nat.mul_sub, show R * V - R * U = D - Bv by omega]
    exact Nat.dvd_sub (Nat.dvd_refl _) hd
  by_cases h : U < V
  · have := Nat.le_of_dvd (show 0 < V - U by omega) (hc.dvd_of_dvd_mul_left h₂)
    omega
  · have := Nat.le_of_dvd (show 0 < U - V by omega) (hc.dvd_of_dvd_mul_left h₁)
    omega

theorem ap_gap_bound {D Bv U V K M b : Nat}
    (he : D + (2 * 3 ^ b) * U = Bv + (2 * 3 ^ b) * V)
    (hc : Nat.Coprime D (2 * 3 ^ b)) (hd : D ∣ Bv)
    (hu : U < K) (hv : V < K) (hne : U ≠ V)
    (hm : 3 ^ b * K ≤ M) : 3 ^ b * D < M := by
  have h := signed_bound he hc hd hu hv hne
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h
    (Nat.pow_pos_iff.mpr (Or.inl (by decide : 0 < 3)))) hm

-- ---------------------------------------------------------------------------
-- End-to-end exclusion for ordered 3-return word 1^a (100)^c (10)^b
-- ---------------------------------------------------------------------------

private theorem twos_append (u v : Word) : twos (u ++ v) = twos u * twos v := by
  simp [twos, List.length_append, Nat.pow_add]

private theorem twos_rep (u : Word) (n : Nat) : twos (repWord u n) = twos u ^ n := by
  induction n with
  | zero => simp [repWord, twos]
  | succ n ih => rw [repWord, twos_append, ih, Nat.pow_succ']

private theorem threes_rep (u : Word) (n : Nat) : threes (repWord u n) = threes u ^ n := by
  induction n with
  | zero => simp [repWord, threes]
  | succ n ih => rw [repWord, threes_append, ih, Nat.pow_succ']

private theorem B_rep_sub_eq {u : Word} (hle : threes u ≤ twos u) (n : Nat) :
    B (repWord u n) * (twos u - threes u) = B u * (twos u ^ n - threes u ^ n) := by
  induction n with
  | zero => simp [repWord, B]
  | succ n ih =>
    rw [repWord, B_append, threes_rep]
    have hmul : (B u * threes u ^ n + twos u * B (repWord u n)) * (twos u - threes u) =
        B u * (threes u ^ n * (twos u - threes u)) +
        twos u * (B (repWord u n) * (twos u - threes u)) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
    rw [hmul, ih, Nat.pow_succ', Nat.pow_succ']
    have hp : threes u ^ n ≤ twos u ^ n := Nat.pow_le_pow_left hle n
    have h1' : threes u ^ n * (twos u - threes u) = twos u * threes u ^ n - threes u * threes u ^ n := by
      rw [Nat.mul_sub]; ac_rfl
    have h2' : twos u * (twos u ^ n - threes u ^ n) = twos u * twos u ^ n - twos u * threes u ^ n := by
      rw [Nat.mul_sub]
    have hm1 : threes u * threes u ^ n ≤ twos u * threes u ^ n := Nat.mul_le_mul_right _ hle
    have hm2 : twos u * threes u ^ n ≤ twos u * twos u ^ n := Nat.mul_le_mul_left _ hp
    rw [h1', Nat.mul_left_comm (twos u) (B u), h2', ← Nat.mul_add]
    congr 1; omega

private theorem B_rep_sub_rev {u : Word} (hle : twos u ≤ threes u) (n : Nat) :
    B (repWord u n) * (threes u - twos u) = B u * (threes u ^ n - twos u ^ n) := by
  induction n with
  | zero => simp [repWord, B]
  | succ n ih =>
    rw [repWord, B_append, threes_rep]
    have hmul : (B u * threes u ^ n + twos u * B (repWord u n)) * (threes u - twos u) =
        B u * (threes u ^ n * (threes u - twos u)) +
        twos u * (B (repWord u n) * (threes u - twos u)) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
    rw [hmul, ih, Nat.pow_succ', Nat.pow_succ']
    have hp : twos u ^ n ≤ threes u ^ n := Nat.pow_le_pow_left hle n
    have h1' : threes u ^ n * (threes u - twos u) = threes u * threes u ^ n - twos u * threes u ^ n := by
      rw [Nat.mul_sub]; ac_rfl
    have h2' : twos u * (threes u ^ n - twos u ^ n) = twos u * threes u ^ n - twos u * twos u ^ n := by
      rw [Nat.mul_sub]
    have hm1 : twos u * twos u ^ n ≤ twos u * threes u ^ n := Nat.mul_le_mul_left _ hp
    have hm2 : twos u * threes u ^ n ≤ threes u * threes u ^ n := Nat.mul_le_mul_right _ hle
    rw [h1', Nat.mul_left_comm (twos u) (B u), h2', ← Nat.mul_add]
    congr 1; omega

private theorem B_rep_1 (a : Nat) : B (repWord [true] a) = 3 ^ a - 2 ^ a := by
  have h := B_rep_sub_rev (u := [true]) (by decide) a
  simpa [twos, threes, B] using h

private theorem B_rep_100 (c : Nat) : B (repWord [true, false, false] c) = geom 8 3 c := by
  induction c with
  | zero => simp [repWord, B, geom]
  | succ c ih =>
    rw [repWord, B_append, threes_rep, ih, geom]
    have ht : B [true, false, false] = 1 := rfl
    have hth : threes [true, false, false] = 3 := rfl
    have htw : twos [true, false, false] = 8 := rfl
    rw [ht, hth, htw, Nat.one_mul]

private theorem B_rep_10 (b : Nat) : B (repWord [true, false] b) = 4 ^ b - 3 ^ b := by
  have h := B_rep_sub_eq (u := [true, false]) (by decide) b
  simpa [twos, threes, B] using h

private theorem geom83_mod3 (c : Nat) (hc : 1 ≤ c) : geom 8 3 c % 3 ≠ 0 := by
  induction c with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [geom]
    | succ m =>
      have hm := ih (Nat.succ_pos m)
      have h3 : 3 ^ (m + 1) % 3 = 0 := by
        rw [Nat.pow_succ]; omega
      rw [geom]; omega

private theorem ordered_coprime_23 (L O b : Nat) (hL : 1 ≤ L) (hO : 1 ≤ O) (hle : 3 ^ O ≤ 2 ^ L) :
    Nat.Coprime (2 ^ L - 3 ^ O) (2 * 3 ^ b) := by
  have h2dvd : 2 ∣ 2 ^ L := by
    cases L with
    | zero => omega
    | succ k => exact ⟨2 ^ k, by rw [Nat.pow_succ']⟩
  have h3dvd : 3 ∣ 3 ^ O := by
    cases O with
    | zero => omega
    | succ k => exact ⟨3 ^ k, by rw [Nat.pow_succ']⟩
  have h3odd : ∀ k : Nat, 3 ^ k % 2 = 1 := by
    intro k; induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  have h2n3 : ∀ k : Nat, 2 ^ k % 3 ≠ 0 := by
    intro k; induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  have c2 : Nat.Coprime (2 ^ L - 3 ^ O) 2 := by
    change Nat.gcd (2 ^ L - 3 ^ O) 2 = 1
    rw [Nat.gcd_comm]
    obtain ⟨q, hq⟩ := h2dvd
    have := h3odd O
    have hle2 := Nat.le_of_dvd (by decide : 0 < 2) (Nat.gcd_dvd_left 2 (2 ^ L - 3 ^ O))
    have hpos := Nat.gcd_pos_of_pos_left (2 ^ L - 3 ^ O) (by decide : 0 < 2)
    have hne2 : Nat.gcd 2 (2 ^ L - 3 ^ O) ≠ 2 := by
      intro h2
      have hd : 2 ∣ 2 ^ L - 3 ^ O := by
        have := Nat.gcd_dvd_right 2 (2 ^ L - 3 ^ O); rwa [h2] at this
      omega
    omega
  have c3 : Nat.Coprime (2 ^ L - 3 ^ O) 3 := by
    change Nat.gcd (2 ^ L - 3 ^ O) 3 = 1
    rw [Nat.gcd_comm]
    obtain ⟨q, hq⟩ := h3dvd
    have := h2n3 L
    have hd3 := Nat.gcd_dvd_left 3 (2 ^ L - 3 ^ O)
    have hle3 := Nat.le_of_dvd (by decide : 0 < 3) hd3
    have hpos := Nat.gcd_pos_of_pos_left (2 ^ L - 3 ^ O) (by decide : 0 < 3)
    have hne2 : Nat.gcd 3 (2 ^ L - 3 ^ O) ≠ 2 := fun h => absurd (h ▸ hd3) (by decide)
    have hne3 : Nat.gcd 3 (2 ^ L - 3 ^ O) ≠ 3 := by
      intro h3e
      have hd : 3 ∣ 2 ^ L - 3 ^ O := by
        have := Nat.gcd_dvd_right 3 (2 ^ L - 3 ^ O); rwa [h3e] at this
      omega
    omega
  exact c2.mul_right (c3.pow_right b)

private theorem geom83_mul5 (c : Nat) : 5 * geom 8 3 c + 3 ^ c = 8 ^ c := by
  have ht := telescope 8 3 c
  have : 8 * geom 8 3 c = 5 * geom 8 3 c + 3 * geom 8 3 c := by omega
  omega

private theorem ordered_slope_ge {a b c : Nat} (hc : 1 ≤ c) (hac : a ≤ 3 * c) (hcb : c ≤ b) :
    256 * 3 ^ (a + c + b) ≤ 243 * 2 ^ (a + 3 * c + 2 * b) := by
  -- 2^(a+3c+2b) * 2^(3c-a) = 256^c * 4^(b-c)
  -- 3^(a+c+b) * 3^(3c-a) = 243^c * 3^(b-c)
  have h2e : 2 ^ (a + 3 * c + 2 * b) * 2 ^ (3 * c - a) = 256 ^ c * 4 ^ (b - c) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, show (4 : Nat) = 2 ^ 2 by decide,
        ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
    exact congrArg (2 ^ ·) (by omega)
  have h3e : 3 ^ (a + c + b) * 3 ^ (3 * c - a) = 243 ^ c * 3 ^ (b - c) := by
    rw [show (243 : Nat) = 3 ^ 5 by decide, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
    exact congrArg (3 ^ ·) (by omega)
  have hcm1 : 256 * 243 ^ (c - 1) ≤ 256 ^ c := by
    have he : 256 ^ c = 256 * 256 ^ (c - 1) := by
      conv => lhs; rw [show c = (c - 1) + 1 by omega, Nat.pow_succ']
    rw [he]; exact Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (by decide) _)
  have h243 : 243 ^ c = 243 * 243 ^ (c - 1) := by
    conv => lhs; rw [show c = (c - 1) + 1 by omega, Nat.pow_succ']
  have h2le3 : 2 ^ (3 * c - a) ≤ 3 ^ (3 * c - a) := Nat.pow_le_pow_left (by decide) _
  have h3le4 : 3 ^ (b - c) ≤ 4 ^ (b - c) := Nat.pow_le_pow_left (by decide) _
  have hmul : (256 * 3 ^ (a + c + b)) * 3 ^ (3 * c - a) ≤
      (243 * 2 ^ (a + 3 * c + 2 * b)) * 3 ^ (3 * c - a) := by
    calc (256 * 3 ^ (a + c + b)) * 3 ^ (3 * c - a)
      _ = 256 * (3 ^ (a + c + b) * 3 ^ (3 * c - a)) := by ac_rfl
      _ = 256 * (243 ^ c * 3 ^ (b - c)) := by rw [h3e]
      _ = 243 * (256 * 243 ^ (c - 1)) * 3 ^ (b - c) := by rw [h243]; ac_rfl
      _ ≤ 243 * 256 ^ c * 4 ^ (b - c) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 243 hcm1) h3le4
      _ = 243 * (2 ^ (a + 3 * c + 2 * b) * 2 ^ (3 * c - a)) := by
            rw [Nat.mul_assoc 243, ← h2e]
      _ ≤ (243 * 2 ^ (a + 3 * c + 2 * b)) * 3 ^ (3 * c - a) := by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2le3)
  exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide))

private theorem ordered_small_bc {a b c : Nat}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hac : a ≤ 3 * c) (hcb : c ≤ b) (hb2 : b ≤ 2) :
    let w := repWord [true] a ++ repWord [true, false, false] c ++ repWord [true, false] b
    ¬ (twos w - threes w ∣ B w) := by
  have hcases : (b = 1 ∧ c = 1 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨
                (b = 2 ∧ c = 1 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨
                (b = 2 ∧ c = 2 ∧ (a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6)) := by
    omega
  rcases hcases with ⟨rfl, rfl, rfl | rfl | rfl⟩ |
                     ⟨rfl, rfl, rfl | rfl | rfl⟩ |
                     ⟨rfl, rfl, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;> decide

theorem no_ordered_region {a b c : Nat}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hac : a ≤ 3 * c) (hcb : c ≤ b) :
    let w := repWord [true] a ++ repWord [true, false, false] c ++ repWord [true, false] b
    ¬ (twos w - threes w ∣ B w) := by
  by_cases hb2 : b ≤ 2
  · exact ordered_small_bc ha hb hc hac hcb hb2
  have hb3 : 3 ≤ b := by omega
  intro w hdiv
  let L := a + 3 * c + 2 * b
  let O := a + c + b
  have htw : twos w = 2 ^ L := by
    rw [show twos w = twos (repWord [true] a) * (twos (repWord [true, false, false] c) * twos (repWord [true, false] b)) by
      dsimp only [w]; rw [twos_append, twos_append, Nat.mul_assoc]]
    rw [twos_rep, twos_rep, twos_rep]
    have t1 : twos [true] = 2 := rfl
    have t2 : twos [true, false, false] = 2 ^ 3 := rfl
    have t3 : twos [true, false] = 2 ^ 2 := rfl
    rw [t1, t2, t3, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
    exact congrArg (2 ^ ·) (by dsimp only [L]; omega)
  have hth : threes w = 3 ^ O := by
    rw [show threes w = threes (repWord [true] a) * (threes (repWord [true, false, false] c) * threes (repWord [true, false] b)) by
      dsimp only [w]; rw [threes_append, threes_append, Nat.mul_assoc]]
    rw [threes_rep, threes_rep, threes_rep]
    have t1 : threes [true] = 3 := rfl
    have t2 : threes [true, false, false] = 3 := rfl
    have t3 : threes [true, false] = 3 := rfl
    rw [t1, t2, t3, ← Nat.pow_add, ← Nat.pow_add]
    exact congrArg (3 ^ ·) (by dsimp only [O]; omega)
  have hB : B w = ((3 ^ a - 2 ^ a) * 3 ^ c + 2 ^ a * geom 8 3 c) * 3 ^ b +
      (2 ^ a * 8 ^ c) * (4 ^ b - 3 ^ b) := by
    dsimp only [w]
    rw [B_append, B_append, threes_rep, twos_append, twos_rep, threes_rep, twos_rep,
        B_rep_1, B_rep_100, B_rep_10]
    have t1 : threes [true, false] = 3 := rfl
    have t2 : threes [true, false, false] = 3 := rfl
    have t3 : twos [true] = 2 := rfl
    have t4 : twos [true, false, false] = 8 := rfl
    rw [t1, t2, t3, t4]
  have hslope : 256 * 3 ^ O ≤ 243 * 2 ^ L := ordered_slope_ge hc hac hcb
  have hO_lt_L : 3 ^ O < 2 ^ L := by
    have hp := Nat.pow_pos (a := 3) (n := O) (by decide : 0 < 3)
    omega
  -- Signed projection: D + (2 * 3^b) * U = B w + (2 * 3^b) * V
  let U := 3 ^ c * (3 ^ a - 2 ^ a)
  let V := 2 ^ (a + 1) * geom 8 3 c
  have hg5 : 5 * geom 8 3 c + 3 ^ c = 8 ^ c := geom83_mul5 c
  have h2a3a : 2 ^ a ≤ 3 ^ a := Nat.pow_le_pow_left (by decide) a
  have h3b4b : 3 ^ b ≤ 4 ^ b := Nat.pow_le_pow_left (by decide) b
  have h2L_eq : 2 ^ L = 2 ^ a * 8 ^ c * 4 ^ b := by
    dsimp only [L]
    rw [Nat.pow_add, Nat.pow_add, Nat.pow_mul 2 3 c, Nat.pow_mul 2 2 b]
  have h3O_eq : 3 ^ O = 3 ^ a * 3 ^ c * 3 ^ b := by
    dsimp only [O]; rw [Nat.pow_add, Nat.pow_add]
  have hproj : (2 ^ L - 3 ^ O) + (2 * 3 ^ b) * U = B w + (2 * 3 ^ b) * V := by
    rw [hB]
    have hV2 : 2 * V = 4 * (2 ^ a * geom 8 3 c) := by
      dsimp only [V]; rw [Nat.pow_succ]
      calc 2 * (2 ^ a * 2 * geom 8 3 c) = 2 * 2 * (2 ^ a * geom 8 3 c) := by ac_rfl
        _ = 4 * (2 ^ a * geom 8 3 c) := rfl
    have hU_e : U + 2 ^ a * 3 ^ c = 3 ^ a * 3 ^ c := by
      dsimp only [U]
      rw [Nat.mul_sub, Nat.mul_comm (2 ^ a) (3 ^ c), Nat.mul_comm (3 ^ a) (3 ^ c),
          Nat.sub_add_cancel (Nat.mul_le_mul_left _ h2a3a)]
    have h8c_e : 2 ^ a * 8 ^ c = 5 * (2 ^ a * geom 8 3 c) + 2 ^ a * 3 ^ c := by
      rw [← hg5, Nat.mul_add, Nat.mul_left_comm]
    have hL_e : 2 ^ L = 2 ^ a * 8 ^ c * (4 ^ b - 3 ^ b) + 3 ^ b * (2 ^ a * 8 ^ c) := by
      rw [Nat.mul_comm (3 ^ b), ← Nat.mul_add, Nat.sub_add_cancel h3b4b, h2L_eq]
    have hinner : (2 ^ a * 8 ^ c) + 2 * U = 3 ^ a * 3 ^ c + (U + 2 ^ a * geom 8 3 c + 2 * V) := by
      rw [hV2]; omega
    have h3_add : 3 ^ b * (2 ^ a * 8 ^ c) + 3 ^ b * (2 * U) =
        3 ^ O + 3 ^ b * (U + 2 ^ a * geom 8 3 c) + 3 ^ b * (2 * V) := by
      rw [← Nat.mul_add, hinner, h3O_eq, Nat.mul_add, Nat.mul_add]
      ac_rfl
    have hBcomm : ((3 ^ a - 2 ^ a) * 3 ^ c + 2 ^ a * geom 8 3 c) * 3 ^ b =
        3 ^ b * (U + 2 ^ a * geom 8 3 c) := by
      dsimp only [U]; rw [Nat.mul_comm _ (3 ^ b), Nat.mul_comm (3 ^ c)]
    rw [hL_e, show (2 * 3 ^ b) * U = 3 ^ b * (2 * U) by ac_rfl,
        show (2 * 3 ^ b) * V = 3 ^ b * (2 * V) by ac_rfl, hBcomm]
    omega
  have hU_lt : U < max (3 ^ (a + c)) (2 ^ (a + 3 * c)) := by
    have h1 : U < 3 ^ (a + c) := by
      dsimp only [U]; rw [Nat.pow_add, Nat.mul_comm (3 ^ a)]
      exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
        (Nat.pow_pos (by decide))
    exact Nat.lt_of_lt_of_le h1 (Nat.le_max_left _ _)
  have hV_lt : V < max (3 ^ (a + c)) (2 ^ (a + 3 * c)) := by
    have h1 : V < 2 ^ (a + 3 * c) := by
      have hg_lt : 2 * geom 8 3 c < 8 ^ c := by
        have := Nat.pow_pos (a := 3) (n := c) (by decide : 0 < 3); omega
      have hmul : 2 ^ a * (2 * geom 8 3 c) < 2 ^ a * 8 ^ c :=
        Nat.mul_lt_mul_of_pos_left hg_lt (Nat.pow_pos (by decide))
      have hl : V = 2 ^ a * (2 * geom 8 3 c) := by dsimp only [V]; rw [Nat.pow_succ]; ac_rfl
      have hr : 2 ^ a * 8 ^ c = 2 ^ (a + 3 * c) := by rw [Nat.pow_add, Nat.pow_mul 2 3 c]
      rw [hl, ← hr]; exact hmul
    exact Nat.lt_of_lt_of_le h1 (Nat.le_max_right _ _)
  have hU_ne_V : U ≠ V := by
    intro heq
    have hU3 : U % 3 = 0 := by
      dsimp only [U]
      have hd : 3 ∣ 3 ^ c := by
        cases c with
        | zero => omega
        | succ k => exact ⟨3 ^ k, by rw [Nat.pow_succ']⟩
      obtain ⟨q, hq⟩ := hd; rw [hq, Nat.mul_assoc]; exact Nat.mul_mod_right 3 _
    have hV3 : V % 3 ≠ 0 := by
      dsimp only [V]
      have h2n3 : ∀ k : Nat, 2 ^ k % 3 ≠ 0 := by
        intro k; induction k with
        | zero => decide
        | succ k ih => rw [Nat.pow_succ]; omega
      have h1 := h2n3 (a + 1)
      have h2 := geom83_mod3 c hc
      rw [Nat.mul_mod]
      have h1c : 2 ^ (a + 1) % 3 = 1 ∨ 2 ^ (a + 1) % 3 = 2 := by omega
      have h2c : geom 8 3 c % 3 = 1 ∨ geom 8 3 c % 3 = 2 := by omega
      rcases h1c with h1e | h1e <;> rcases h2c with h2e | h2e <;> rw [h1e, h2e] <;> decide
    omega
  have hK_le : 3 ^ b * max (3 ^ (a + c)) (2 ^ (a + 3 * c)) ≤ 2 ^ L := by
    have h1 : 3 ^ b * 3 ^ (a + c) ≤ 2 ^ L := by
      rw [← Nat.pow_add, show b + (a + c) = O by omega]; exact Nat.le_of_lt hO_lt_L
    have h2 : 3 ^ b * 2 ^ (a + 3 * c) ≤ 2 ^ L := by
      dsimp only [L]
      rw [Nat.pow_add 2 (a + 3 * c) (2 * b), Nat.mul_comm (2 ^ (a + 3 * c)), Nat.pow_mul 2 2 b]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) b)
    by_cases hmx : 3 ^ (a + c) ≤ 2 ^ (a + 3 * c)
    · rwa [Nat.max_eq_right hmx]
    · rwa [Nat.max_eq_left (by omega)]
  have hcop := ordered_coprime_23 L O b (by omega) (by omega) (Nat.le_of_lt hO_lt_L)
  rw [htw, hth] at hdiv
  have hbound : 3 ^ b * (2 ^ L - 3 ^ O) < 2 ^ L :=
    ap_gap_bound hproj hcop hdiv hU_lt hV_lt hU_ne_V hK_le
  -- Since b >= 3, 3^b >= 27, and 256 * (2^L - 3^O) >= 13 * 2^L => 27 * (2^L - 3^O) > 2^L!
  have h27 : 27 ≤ 3 ^ b := by
    calc (27 : Nat) = 3 ^ 3 := by decide
      _ ≤ 3 ^ b := Nat.pow_le_pow_right (by decide : 0 < 3) hb3
  have h27b : 27 * (2 ^ L - 3 ^ O) < 2 ^ L :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h27) hbound
  omega

end Ret3
