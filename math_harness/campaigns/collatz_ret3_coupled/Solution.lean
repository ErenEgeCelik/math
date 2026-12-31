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

-- Each step uses a single unsigned magnitude and an explicit direction.
private def Step (P Q b x y : Nat) : Prop :=
  (x = b ∧ y = b) ∨
  (∃ k, 0 < k ∧ x = b + P * k ∧ y = b + Q * k) ∨
  (∃ k, 0 < k ∧ b = x + P * k ∧ b = y + Q * k)

private def Walk (P Q : Nat) : List Nat → Nat → Nat → Prop
  | [], x, z => x = z
  | b :: bs, x, z => ∃ y, Step P Q b x y ∧ Walk P Q bs y z

private theorem carry {P Q b x y : Nat} (hq : 0 < Q) (hPQ : Q < P) (hc : Nat.Coprime P Q)
    (e : P * y = Q * x + (P - Q) * b) : Step P Q b x y := by
  have hp : 0 < P := by omega
  have f : P * y + Q * b = Q * x + P * b := by
    rw [e, Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hPQ)]
  have g : Q * (x - b) = P * (y - b) := by rw [Nat.mul_sub, Nat.mul_sub]; omega
  have h : Q * (b - x) = P * (b - y) := by rw [Nat.mul_sub, Nat.mul_sub]; omega
  by_cases hx : x = b
  · rw [hx, Nat.add_comm (Q * b)] at f
    exact Or.inl ⟨hx, Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel f)⟩
  by_cases hb : b < x
  · obtain ⟨k, hk⟩ := hc.dvd_of_dvd_mul_left (show P ∣ Q * (x - b) from ⟨_, g⟩)
    rw [hk, Nat.mul_left_comm] at g
    have hy := Nat.eq_of_mul_eq_mul_left hp g
    have hk' : 0 < k := by
      cases k with
      | zero => rw [Nat.mul_zero] at hk; omega
      | succ => exact Nat.succ_pos _
    have := Nat.mul_pos hq hk'
    exact Or.inr (Or.inl ⟨k, hk', by omega, by omega⟩)
  · obtain ⟨k, hk⟩ := hc.dvd_of_dvd_mul_left (show P ∣ Q * (b - x) from ⟨_, h⟩)
    rw [hk, Nat.mul_left_comm] at h
    have hy := Nat.eq_of_mul_eq_mul_left hp h
    have hk' : 0 < k := by
      cases k with
      | zero => rw [Nat.mul_zero] at hk; omega
      | succ => exact Nat.succ_pos _
    have := Nat.mul_pos hq hk'
    exact Or.inr (Or.inr ⟨k, hk', by omega, by omega⟩)

-- A suffix with incoming quotient x and final quotient z has the following
-- affine equation. Removing its first digit preserves integrality by coprimality.
private theorem walk_of_eq {P Q x z : Nat} (hq : 0 < Q) (hPQ : Q < P)
    (hc : Nat.Coprime P Q) (bs : List Nat)
    (he : Q ^ bs.length * x + (P - Q) * numerator P Q bs = P ^ bs.length * z) :
    Walk P Q bs x z := by
  induction bs generalizing x with
  | nil => simpa [Walk, numerator] using he
  | cons b bs ih =>
    have hp : 0 < P := by omega
    have e : Q ^ bs.length * (Q * x + (P - Q) * b) +
        P * ((P - Q) * numerator P Q bs) = P * (P ^ bs.length * z) := by
      rw [List.length_cons, numerator, Nat.pow_succ, Nat.pow_succ',
        Nat.mul_add (P - Q)] at he
      rw [Nat.mul_add]
      apply Eq.trans _ (he.trans (Nat.mul_assoc _ _ _))
      ac_rfl
    have hd := (Nat.dvd_add_iff_left (Nat.dvd_mul_right P ((P - Q) * numerator P Q bs))).mpr
      (show P ∣ Q ^ bs.length * (Q * x + (P - Q) * b) +
          P * ((P - Q) * numerator P Q bs) from ⟨_, e⟩)
    obtain ⟨y, hy⟩ := (hc.pow_right bs.length).dvd_of_dvd_mul_left hd
    rw [hy, Nat.mul_left_comm _ P y, ← Nat.mul_add] at e
    exact ⟨y, carry hq hPQ hc hy.symm, ih (Nat.eq_of_mul_eq_mul_left hp e)⟩

private theorem closed {P Q : Nat} (hq : 0 < Q) (hPQ : Q < P)
    (hc : Nat.Coprime P Q) (bs : List Nat)
    (hd : geom P Q bs.length ∣ numerator P Q bs) : ∃ x, Walk P Q bs x x := by
  obtain ⟨x, hx⟩ := hd
  refine ⟨x, walk_of_eq hq hPQ hc bs ?_⟩
  have ht := telescope P Q bs.length
  have := Nat.mul_le_mul_right (geom P Q bs.length) (Nat.le_of_lt hPQ)
  rw [hx, ← Nat.mul_assoc, ← Nat.add_mul, Nat.sub_mul]
  exact congrArg (· * x) (by omega)

-- Below lo + Q a nonconstant walk must finish higher. Above that
-- threshold every move is nonincreasing and stays above the threshold.
private theorem drift {P Q lo hi x z : Nat} (hPQ : Q < P)
    (hw : hi < lo + (P + Q)) (bs : List Nat)
    (hr : ∀ b ∈ bs, lo ≤ b ∧ b ≤ hi) (h : Walk P Q bs x z) :
    (x = z ∧ ∀ b ∈ bs, b = x) ∨ (x < lo + Q ∧ x < z) ∨ (lo + Q ≤ z ∧ z < x) := by
  induction bs generalizing x with
  | nil => exact Or.inl ⟨h, by simp⟩
  | cons b bs ih =>
    obtain ⟨y, hs, ht⟩ := h
    obtain ⟨hl, hu⟩ := hr b (by simp)
    have tail := ih (fun a ha => hr a (List.mem_cons_of_mem _ ha)) ht
    rcases hs with ⟨rfl, rfl⟩ | ⟨k, hk, hx, hy⟩ | ⟨k, hk, hx, hy⟩
    · simpa using tail
    · have := Nat.mul_lt_mul_of_pos_right hPQ hk
      have hmin : Q ≤ Q * k := Nat.le_mul_of_pos_right Q hk
      exact Or.inr (Or.inr (by rcases tail with h | h | h <;> omega))
    · have := Nat.mul_lt_mul_of_pos_right hPQ hk
      have hmin : P ≤ P * k := Nat.le_mul_of_pos_right P hk
      exact Or.inr (Or.inl (by rcases tail with h | h | h <;> omega))

theorem rigidity_coupled {P Q lo hi : Nat}
    (hq : 0 < Q) (hPQ : Q < P) (hc : Nat.Coprime P Q)
    (hw : hi < lo + (P + Q)) (bs : List Nat)
    (hr : ∀ b ∈ bs, lo ≤ b ∧ b ≤ hi)
    (hd : geom P Q bs.length ∣ numerator P Q bs) :
    ∃ c, ∀ b ∈ bs, b = c := by
  obtain ⟨x, h⟩ := closed hq hPQ hc bs hd
  rcases drift hPQ hw bs hr h with h | h | h
  · exact ⟨x, h.2⟩
  · omega
  · omega

private theorem word_dvd {P Q : Nat} (ws : List Word)
    (he : ∀ w ∈ ws, twos w = P ∧ threes w = Q)
    (hd : twos ws.flatten - threes ws.flatten ∣ B ws.flatten) :
    geom P Q (ws.map B).length ∣ numerator P Q (ws.map B) := by
  obtain ⟨ip, iq, ib⟩ := block_bridge ws he
  rw [ip, iq, ib] at hd
  rw [List.length_map]
  exact Nat.dvd_trans (factor P Q _) hd

theorem no_mixed_coupled_word {P Q lo hi : Nat}
    (hq : 0 < Q) (hPQ : Q < P) (hc : Nat.Coprime P Q)
    (hw : hi < lo + (P + Q)) (ws : List Word)
    (he : ∀ w ∈ ws, twos w = P ∧ threes w = Q)
    (hr : ∀ w ∈ ws, lo ≤ B w ∧ B w ≤ hi)
    (hm : ∃ u ∈ ws, ∃ v ∈ ws, B u ≠ B v) :
    ¬ (twos ws.flatten - threes ws.flatten ∣ B ws.flatten) := by
  intro hd
  have r : ∀ b ∈ ws.map B, lo ≤ b ∧ b ≤ hi := by
    intro b hb
    obtain ⟨w, h, rfl⟩ := List.mem_map.mp hb
    exact hr w h
  obtain ⟨c, h⟩ := rigidity_coupled hq hPQ hc hw _ r (word_dvd ws he hd)
  obtain ⟨u, hu, v, hv, hn⟩ := hm
  exact hn ((h _ (List.mem_map_of_mem hu)).trans (h _ (List.mem_map_of_mem hv)).symm)

private theorem walk_append {P Q x z : Nat} (as bs : List Nat) :
    Walk P Q (as ++ bs) x z ↔ ∃ y, Walk P Q as x y ∧ Walk P Q bs y z := by
  induction as generalizing x with
  | nil => simp [Walk]
  | cons a as ih =>
    rw [List.cons_append, Walk]
    constructor
    · rintro ⟨v, hv, ht⟩
      obtain ⟨y, hy, hz⟩ := (ih).mp ht
      exact ⟨y, ⟨v, hv, hy⟩, hz⟩
    · rintro ⟨y, ⟨v, hv, hy⟩, hz⟩
      exact ⟨v, hv, ih.mpr ⟨y, hy, hz⟩⟩

private theorem between {P Q b x y : Nat} (hq : 0 < Q) (hPQ : Q < P)
    (h : Step P Q b x y) :
    (x = b ∧ y = b) ∨ (b < y ∧ y < x) ∨ (x < y ∧ y < b) := by
  rcases h with h | ⟨k, hk, hx, hy⟩ | ⟨k, hk, hx, hy⟩
  · exact Or.inl h
  · have := Nat.mul_lt_mul_of_pos_right hPQ hk
    have := Nat.mul_pos hq hk
    omega
  · have := Nat.mul_lt_mul_of_pos_right hPQ hk
    have := Nat.mul_pos hq hk
    omega

private theorem range_walk {P Q l u x z : Nat} (hq : 0 < Q) (hPQ : Q < P)
    (bs : List Nat) (hr : ∀ b ∈ bs, l ≤ b ∧ b ≤ u)
    (h : Walk P Q bs x z) (hl : l ≤ x) (hu : x ≤ u) :
    l ≤ z ∧ z ≤ u ∧ (z = l ∨ z = u → x = z ∧ ∀ b ∈ bs, b = z) := by
  induction bs generalizing x with
  | nil => change x = z at h; subst z; simp [hl, hu]
  | cons b bs ih =>
    obtain ⟨y, hs, ht⟩ := h
    have hb := hr b (by simp)
    have m := between hq hPQ hs
    obtain ⟨a, d, e⟩ := ih (fun i hi => hr i (List.mem_cons_of_mem _ hi)) ht
      (by omega) (by omega)
    refine ⟨a, d, fun he => ?_⟩
    obtain ⟨hy, t⟩ := e he
    exact ⟨by omega, List.forall_mem_cons.mpr ⟨by omega, t⟩⟩

-- Follow an initial low digit to the first high digit. One extra low
-- digit at the end supplies the successor even across the cyclic seam.
private def Crossing (P Q d : Nat) : Prop :=
  ∃ i j, 0 < i ∧ 0 < j ∧ P * i < d ∧ P * j < d ∧ d = Q * i + P * j ∧
    (P ∣ Q * j ∨ P ∣ d - Q * j) ∧ Q * j < d

private theorem seek {P Q lo hi x y z : Nat} (hq : 0 < Q) (hPQ : Q < P)
    (bs : List Nat) (hr : ∀ b ∈ bs, b = lo ∨ b = hi) (hb : hi ∈ bs)
    (hl : lo < x) (hu : x < hi) (hs : Step P Q lo x y)
    (ht : Walk P Q (bs ++ [lo]) y z) : Crossing P Q (hi - lo) := by
  induction bs generalizing x y with
  | nil => simp at hb
  | cons b bs ih =>
    have m := between hq hPQ hs
    have yl : lo < y := by omega
    have yu : y < hi := by omega
    rw [List.cons_append, Walk] at ht
    obtain ⟨v, hv, tail⟩ := ht
    have r : ∀ a ∈ bs, a = lo ∨ a = hi :=
      fun a ha => hr a (List.mem_cons_of_mem _ ha)
    rcases hr b (by simp) with h | h
    · subst b
      exact ih r ((List.mem_cons.mp hb).resolve_left (by omega)) yl yu hv tail
    subst b
    have mv := between hq hPQ hv
    obtain ⟨i, hi', hxi, hyi⟩ : ∃ i, 0 < i ∧ x = lo + P * i ∧ y = lo + Q * i := by
      rcases hs with h | h | ⟨k, _, _, _⟩
      · omega
      · exact h
      · omega
    obtain ⟨j, hj, hyj, hvj⟩ : ∃ j, 0 < j ∧ hi = y + P * j ∧ hi = v + Q * j := by
      rcases hv with h | ⟨k, _, _, _⟩ | h
      · omega
      · omega
      · exact h
    refine ⟨i, j, hi', hj, by omega, by omega, by omega, ?_, by omega⟩
    obtain ⟨b, w, hbw, rb⟩ : ∃ b w, Step P Q b v w ∧ (b = lo ∨ b = hi) := by
      cases bs with
      | nil =>
        obtain ⟨w, hw, _⟩ := tail
        exact ⟨lo, w, hw, Or.inl rfl⟩
      | cons a as =>
        obtain ⟨w, hw, _⟩ := tail
        exact ⟨a, w, hw, r a (by simp)⟩
    rcases rb with rfl | rfl
    · right
      rcases hbw with h | ⟨k, _, hk, _⟩ | ⟨k, _, _, _⟩
      · omega
      · exact ⟨k, by omega⟩
      · omega
    · left
      rcases hbw with h | ⟨k, _, _, _⟩ | ⟨k, _, hk, _⟩
      · omega
      · omega
      · exact ⟨k, by omega⟩

private theorem crossing_of_dvd {P Q lo hi : Nat}
    (hq : 0 < Q) (hPQ : Q < P) (hc : Nat.Coprime P Q)
    (bs : List Nat) (hr : ∀ b ∈ bs, b = lo ∨ b = hi)
    (ha : lo ∈ bs) (hb : hi ∈ bs) (hlt : lo < hi)
    (hd : geom P Q bs.length ∣ numerator P Q bs) : Crossing P Q (hi - lo) := by
  obtain ⟨z, hz⟩ := closed hq hPQ hc bs hd
  obtain ⟨as, cs, rfl⟩ := List.append_of_mem ha
  obtain ⟨x, h1, y, hs, h2⟩ := (walk_append _ _).mp hz
  have tail : Walk P Q (cs ++ as) y x := (walk_append _ _).mpr ⟨z, h2, h1⟩
  have r : ∀ b ∈ cs ++ as, b = lo ∨ b = hi := by
    intro b h
    apply hr
    simp only [List.mem_append, List.mem_cons] at *
    exact h.elim (fun k => Or.inr (Or.inr k)) Or.inl
  have hhi : hi ∈ cs ++ as := by
    simp only [List.mem_append, List.mem_cons] at hb ⊢
    rcases hb with h | h | h
    · exact Or.inr h
    · omega
    · exact Or.inl h
  have range : ∀ b ∈ lo :: (cs ++ as), min lo x ≤ b ∧ b ≤ max hi x := by
    intro b h
    rcases List.mem_cons.mp h with h | h
    · omega
    · have := r b h; omega
  have cycle : Walk P Q (lo :: (cs ++ as)) x x := ⟨y, hs, tail⟩
  have interior : lo < x ∧ x < hi := by
    have e := (range_walk hq hPQ _ range cycle (by omega) (by omega)).2.2
    by_cases h : x = min lo x ∨ x = max hi x
    · have all := (e h).2
      have := all lo (by simp)
      have := all hi (List.mem_cons_of_mem _ hhi)
      omega
    · omega
  exact seek hq hPQ _ r hhi interior.1 interior.2 hs
    ((walk_append _ _).mpr ⟨x, tail, y, hs, rfl⟩)

private theorem head_le {P t x y u v : Nat} (hp : 0 < P) (hc : Nat.Coprime P t)
    (e : x * t + P * u = y * t + P * v) (hw : x < y + P) : x ≤ y := by
  have hd : P ∣ (x - y) * t := by
    rw [Nat.sub_mul, show x * t - y * t = P * v - P * u by omega]
    exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
  have hz := Nat.eq_zero_of_dvd_of_lt (hc.dvd_of_dvd_mul_right hd)
    (show x - y < P by omega)
  omega

theorem two_digit_gap {P Q lo hi : Nat}
    (hq : 0 < Q) (hPQ : Q < P) (hc : Nat.Coprime P Q)
    (hw : hi ≤ lo + P * Q) (bs : List Nat)
    (hr : ∀ b ∈ bs, b = lo ∨ b = hi)
    (ha : lo ∈ bs) (hb : hi ∈ bs) (hlt : lo < hi)
    (hd : geom P Q bs.length ∣ numerator P Q bs) :
    P + Q ∣ hi - lo := by
  obtain ⟨i, j, _, hj, hi', hj', e, next, lt⟩ :=
    crossing_of_dvd hq hPQ hc bs hr ha hb hlt hd
  -- Strict interior gives strict carry bounds even at d = P * Q.
  -- A repeated high would make P divide j. With a low successor,
  -- the two representations of d instead give i = j modulo P.
  have iQ : i < Q := Nat.lt_of_mul_lt_mul_left
    (show P * i < P * Q by omega)
  have jQ : j < Q := Nat.lt_of_mul_lt_mul_left
    (show P * j < P * Q by omega)
  rcases next with same | cross
  · have := Nat.le_of_dvd hj (hc.dvd_of_dvd_mul_left same)
    omega
  obtain ⟨k, hk⟩ := cross
  have eq : i * Q + P * j = j * Q + P * k := by
    rw [Nat.mul_comm i Q, Nat.mul_comm j Q]
    omega
  have hp : 0 < P := by omega
  have hij := Nat.le_antisymm (head_le hp hc eq (by omega))
    (head_le hp hc eq.symm (by omega))
  exact ⟨j, by rw [e, hij, Nat.add_mul, Nat.add_comm]⟩

private theorem map_pair (u v : Word) (ws : List Word)
    (hr : ∀ w ∈ ws, w = u ∨ w = v) :
    ∀ b ∈ ws.map B, b = B u ∨ b = B v := by
  intro b hb
  obtain ⟨w, h, rfl⟩ := List.mem_map.mp hb
  exact (hr w h).imp (congrArg B) (congrArg B)

theorem no_mixed_two_digit_word {P Q : Nat} (u v : Word)
    (hq : 0 < Q) (hPQ : Q < P) (hc : Nat.Coprime P Q)
    (hlt : B u < B v) (hw : B v ≤ B u + P * Q)
    (hgap : ¬ (P + Q ∣ B v - B u)) (ws : List Word)
    (he : ∀ w ∈ ws, twos w = P ∧ threes w = Q)
    (hr : ∀ w ∈ ws, w = u ∨ w = v) (ha : u ∈ ws) (hb : v ∈ ws) :
    ¬ (twos ws.flatten - threes ws.flatten ∣ B ws.flatten) := by
  intro hd
  exact hgap (two_digit_gap hq hPQ hc hw _ (map_pair u v ws hr)
    (List.mem_map_of_mem ha) (List.mem_map_of_mem hb) hlt (word_dvd ws he hd))

theorem edge_exclusion_two_digit {P Q lo hi : Nat}
    (hq : 0 < Q) (hPQ : Q < P) (hc : Nat.Coprime P Q)
    (bs : List Nat) (hr : ∀ b ∈ bs, b = lo ∨ b = hi)
    (ha : lo ∈ bs) (hb : hi ∈ bs) (hlt : lo < hi)
    (hedge : ∀ j : Nat, 1 ≤ j → j * P < hi - lo → ¬ (Q ∣ hi - lo - j * P)) :
    ¬ (geom P Q bs.length ∣ numerator P Q bs) := by
  intro hd
  obtain ⟨i, j, _, hj, _, hj', e, _⟩ := crossing_of_dvd hq hPQ hc bs hr ha hb hlt hd
  apply hedge j hj
  · rwa [Nat.mul_comm]
  · exact ⟨i, by rw [Nat.mul_comm j P, e, Nat.add_sub_cancel]⟩

def low258 : Word := [true,true,true,true,false,true,false,false]
def mid258 : Word := [true,true,true,true,false,false,true,false]
def high258 : Word := [true,false,true,true,false,true,false,true]

theorem no_mixed_width258_family (ws : List Word)
    (hr : ∀ w ∈ ws, w = low258 ∨ w = mid258 ∨ w = high258)
    (ha : low258 ∈ ws) (hb : high258 ∈ ws) :
    ¬ (twos ws.flatten - threes ws.flatten ∣ B ws.flatten) := by
  apply no_mixed_coupled_word (P := 256) (Q := 243) (lo := 227) (hi := 485)
    (by decide) (by decide) (by decide) (by decide) ws
  · intro w h
    rcases hr w h with rfl | rfl | rfl <;> decide
  · intro w h
    rcases hr w h with rfl | rfl | rfl <;> decide
  · exact ⟨_, ha, _, hb, by decide⟩

def low1477 : Word := [true,true,true,true,true,false,false,false]
def high1477 : Word := [false,false,false,true,true,true,true,true]

private theorem padding (m : Nat) (w : Word) :
    twos (padZero m w) = 2 ^ m * twos w ∧ threes (padZero m w) = threes w ∧
    B (padZero m w) = 2 ^ m * B w := by
  induction m with
  | zero => simp [padZero]
  | succ m ih =>
    obtain ⟨ht, hq, hb⟩ := ih
    rw [show padZero (m + 1) w = false :: padZero m w by rfl, threes, B, hq, hb]
    simp only [twos] at ht ⊢
    simp [List.length_cons, Nat.pow_succ', ht, Nat.mul_assoc]

private theorem padded_edge {r : Nat} (h : Nat.Coprime 243 r)
    (j : Nat) (hj : 1 ≤ j) (lt : j * (r * 256) < r * 1688 - r * 211) :
    ¬ (243 ∣ r * 1688 - r * 211 - j * (r * 256)) := by
  rw [← Nat.mul_sub, Nat.mul_left_comm j r] at lt ⊢
  have hj' := Nat.lt_of_mul_lt_mul_left lt
  rw [← Nat.mul_sub]
  intro hd
  have h0 := h.dvd_of_dvd_mul_left hd
  omega

theorem no_mixed_padded_1477_family (m : Nat) (ws : List Word)
    (hr : ∀ w ∈ ws, w = padZero m low1477 ∨ w = padZero m high1477)
    (ha : padZero m low1477 ∈ ws) (hb : padZero m high1477 ∈ ws) :
    ¬ (twos ws.flatten - threes ws.flatten ∣ B ws.flatten) := by
  have hp : 0 < 2 ^ m := Nat.pow_pos (by decide)
  have cop := (show Nat.Coprime 2 243 by decide).pow_left m
  have eq : ∀ w ∈ ws, twos w = 2 ^ m * 256 ∧ threes w = 243 := by
    intro w hw
    rcases hr w hw with rfl | rfl
    · exact ⟨(padding m low1477).1, (padding m low1477).2.1⟩
    · exact ⟨(padding m high1477).1, (padding m high1477).2.1⟩
  intro hd
  apply edge_exclusion_two_digit (by decide : 0 < 243)
    (show 243 < 2 ^ m * 256 by omega) (cop.mul_left (by decide)) _
    (map_pair _ _ ws hr) (List.mem_map_of_mem ha) (List.mem_map_of_mem hb)
    _ _ (word_dvd ws eq hd)
  · rw [(padding m low1477).2.2, (padding m high1477).2.2]
    exact Nat.mul_lt_mul_of_pos_left (by decide) hp
  · rw [(padding m low1477).2.2, (padding m high1477).2.2]
    exact padded_edge cop.symm

theorem sharpness_witness :
    (∀ P Q a : Nat, Q < P → P - Q ∣ a + P →
      P ^ 2 - Q ^ 2 ∣ numerator P Q [a, a + P + Q]) ∧
    (8 ^ 2 - 3 ^ 2 ∣ numerator 8 3 [2, 13]) := by
  refine ⟨?_, by decide⟩
  intro P Q a hPQ hd
  have diff : P ^ 2 - Q ^ 2 = (P + Q) * (P - Q) := by
    rw [Nat.mul_sub, Nat.add_mul, Nat.add_mul, Nat.mul_comm Q P,
        Nat.pow_two, Nat.pow_two]
    omega
  have num : numerator P Q [a, a + P + Q] = (P + Q) * (a + P) := by
    simp only [numerator, List.length_cons, List.length_nil, Nat.pow_zero,
      Nat.pow_succ, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.mul_add, Nat.add_mul]
    ac_rfl
  rw [diff, num]
  exact Nat.mul_dvd_mul_left _ hd

private theorem threes_count (w : Word) : threes w = 3 ^ w.count true := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp [threes, ih, Nat.pow_succ']

private theorem extremes (w : Word) :
    3 ^ w.count true - 2 ^ w.count true ≤ B w ∧
    B w ≤ 2 ^ (w.length - w.count true) * (3 ^ w.count true - 2 ^ w.count true) := by
  induction w with
  | nil => decide
  | cons a w ih =>
    have hc : w.count true ≤ w.length := List.count_le_length
    have hp : 2 ^ w.count true ≤ 3 ^ w.count true := Nat.pow_le_pow_left (by decide) _
    cases a with
    | false =>
      rw [List.count_cons_of_ne (by decide : false ≠ true), List.length_cons,
        show w.length + 1 - w.count true = (w.length - w.count true) + 1 by omega,
        Nat.pow_succ', Nat.mul_assoc, B]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ⟨by omega, Nat.mul_le_mul_left 2 ih.2⟩
    | true =>
      have diff : 3 ^ (w.count true + 1) - 2 ^ (w.count true + 1) =
          3 ^ w.count true + 2 * (3 ^ w.count true - 2 ^ w.count true) := by
        rw [Nat.pow_succ, Nat.pow_succ]
        omega
      rw [List.count_cons_self, List.length_cons, Nat.add_sub_add_right, diff, B,
          threes_count, Nat.mul_add, Nat.mul_left_comm _ 2]
      simp only [↓reduceIte]
      exact ⟨by omega, Nat.add_le_add
        (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) (Nat.mul_le_mul_left 2 ih.2)⟩

-- Cancel the coprime powers on either side of a cut of the cycle.
private theorem cut (u v : Word) (x : Nat)
    (h : twos (u ++ v) * x = threes (u ++ v) * x + B (u ++ v)) :
    twos u ∣ threes u * x + B u ∧ threes v ∣ twos v * x - B v := by
  have ht : twos (u ++ v) = twos u * twos v := by
    simp only [twos, List.length_append, Nat.pow_add]
  rw [ht, threes_append, B_append] at h
  -- After multiplying by twos u the subtrahend is an actual summand.
  have e : twos u * (twos v * x - B v) = threes v * (threes u * x + B u) := by
    rw [Nat.mul_sub, ← Nat.mul_assoc, h, ← Nat.add_assoc, Nat.add_sub_cancel, Nat.mul_add]
    ac_rfl
  have cop : Nat.Coprime (twos u) (threes v) := by
    rw [twos, threes_count]
    exact ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  exact ⟨cop.dvd_of_dvd_mul_left ⟨_, e.symm⟩, cop.symm.dvd_of_dvd_mul_left ⟨_, e⟩⟩

theorem crt_interval_sound (s mid t : Word) (x : Nat) (hx : 0 < x)
    (w : Word) (hw : w = s ++ mid ++ t)
    (hpos : threes w < twos w) (hcycle : (twos w - threes w) * x = B w) :
    3 ^ (w.count true) - 2 ^ (w.count true) ≤ (twos w - threes w) * x ∧
    (twos w - threes w) * x ≤
      2 ^ (w.length - w.count true) * (3 ^ (w.count true) - 2 ^ (w.count true)) ∧
    2 ^ s.length ∣ 3 ^ (s.count true) * x + B s ∧
    3 ^ (t.count true) ∣ 2 ^ t.length * x - B t := by
  have eq : twos w * x = threes w * x + B w := by
    rw [Nat.sub_mul] at hcycle
    have := Nat.mul_lt_mul_of_pos_right hpos hx
    omega
  rw [hcycle]
  refine ⟨(extremes w).1, (extremes w).2, ?_, ?_⟩
  · rw [hw, List.append_assoc] at eq
    rw [← threes_count]
    exact (cut s (mid ++ t) x eq).1
  · rw [hw] at eq
    rw [← threes_count]
    exact (cut (s ++ mid) t x eq).2

end Ret3Coupled
