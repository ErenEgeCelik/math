import Init

set_option maxRecDepth 4096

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

private theorem telescope (P Q n : Nat) :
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

private theorem threes_append (u v : Word) : threes (u ++ v) = threes u * threes v := by
  induction u with
  | nil => simp [threes]
  | cons a u ih => rw [List.cons_append, threes, ih, threes, Nat.mul_assoc]

private theorem B_append (u v : Word) : B (u ++ v) = B u * threes v + twos u * B v := by
  induction u with
  | nil => simp [twos, B]
  | cons a u ih =>
    rw [List.cons_append, B, B, threes_append, ih]
    cases a <;> simp only [twos, List.length_cons, Nat.pow_succ, Bool.false_eq_true,
      ↓reduceIte, Nat.zero_add, Nat.mul_add, Nat.add_mul] <;> ac_rfl

private theorem block_bridge {P Q : Nat} (ws : List Word)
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


private def Walk {α : Type} (edge : α → Nat → Nat → Prop) : List α → Nat → Nat → Prop
  | [], x, z => x = z
  | b :: bs, x, z => ∃ y, edge b x y ∧ Walk edge bs y z

private theorem walk_append {α : Type} {edge : α → Nat → Nat → Prop}
    {x z : Nat} (as bs : List α) :
    Walk edge (as ++ bs) x z ↔ ∃ y, Walk edge as x y ∧ Walk edge bs y z := by
  induction as generalizing x with
  | nil => simp [Walk]
  | cons a as ih =>
    rw [List.cons_append, Walk]
    constructor
    · rintro ⟨v, hv, ht⟩
      obtain ⟨y, hy, hz⟩ := ih.mp ht
      exact ⟨y, ⟨v, hv, hy⟩, hz⟩
    · rintro ⟨y, ⟨v, hv, hy⟩, hz⟩
      exact ⟨v, hv, ih.mpr ⟨y, hy, hz⟩⟩

private theorem walk_preserves {α : Type} {edge : α → Nat → Nat → Prop}
    {I : Nat → Prop} {as : List α} {x z : Nat}
    (hstep : ∀ a ∈ as, ∀ u v, I u → edge a u v → I v)
    (h : Walk edge as x z) (hx : I x) : I z := by
  induction as generalizing x with
  | nil => change x = z at h; simpa [← h] using hx
  | cons a as ih =>
    obtain ⟨y, ha, hy⟩ := h
    exact ih (fun b hb => hstep b (List.mem_cons_of_mem _ hb)) hy (hstep a (by simp) x y hx ha)

private theorem carry {P Q b x y : Nat} (hq : 0 < Q) (hPQ : Q < P) (hc : Nat.Coprime P Q)
    (e : P * y = Q * x + (P - Q) * b) : CarryStep P Q b x y := by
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
    Walk (CarryStep P Q) bs x z := by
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

private theorem walk_of_quotient {P Q x : Nat} (hq : 0 < Q) (hPQ : Q < P)
    (hc : Nat.Coprime P Q) (bs : List Nat)
    (hx : numerator P Q bs = geom P Q bs.length * x) :
    Walk (CarryStep P Q) bs x x := by
  apply walk_of_eq hq hPQ hc
  have ht := telescope P Q bs.length
  have := Nat.mul_le_mul_right (geom P Q bs.length) (Nat.le_of_lt hPQ)
  rw [hx, ← Nat.mul_assoc, ← Nat.add_mul, Nat.sub_mul]
  exact congrArg (· * x) (by omega)

private theorem closed {P Q : Nat} (hq : 0 < Q) (hPQ : Q < P)
    (hc : Nat.Coprime P Q) (bs : List Nat)
    (hd : geom P Q bs.length ∣ numerator P Q bs) : ∃ x, Walk (CarryStep P Q) bs x x := by
  obtain ⟨x, hx⟩ := hd
  exact ⟨x, walk_of_quotient hq hPQ hc bs hx⟩

private theorem between {P Q b x y : Nat} (hq : 0 < Q) (hPQ : Q < P)
    (h : CarryStep P Q b x y) :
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
    (h : Walk (CarryStep P Q) bs x z) (hl : l ≤ x) (hu : x ≤ u) :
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

private theorem threes_count (w : Word) : threes w = 3 ^ w.count true := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp [threes, ih, Nat.pow_succ']

private theorem twos_append (u v : Word) : twos (u ++ v) = twos u * twos v := by
  simp only [twos, List.length_append, Nat.pow_add]

private theorem difference (P Q n : Nat) (hp : Q ≤ P) :
    P ^ n - Q ^ n = (P - Q) * geom P Q n := by
  have h := telescope P Q n
  have := Nat.mul_le_mul_right (geom P Q n) hp
  rw [Nat.sub_mul]
  omega

private theorem geom_pos {P Q n : Nat} (hq : 0 < Q) (hn : 0 < n) :
    0 < geom P Q n := by
  cases n with
  | zero => omega
  | succ n =>
    have := Nat.pow_pos hq (n := n)
    simp only [geom]
    omega

private theorem interior_of_mixed {P Q lo hi x : Nat} (hq : 0 < Q) (hPQ : Q < P)
    (bs : List Nat) (hr : ∀ b ∈ bs, lo ≤ b ∧ b ≤ hi) (hm : Mixed bs)
    (h : Walk (CarryStep P Q) bs x x) : lo < x ∧ x < hi := by
  have range : ∀ b ∈ bs, min lo x ≤ b ∧ b ≤ max hi x := by
    intro b hb
    have := hr b hb
    omega
  have e := (range_walk hq hPQ _ range h (by omega) (by omega)).2.2
  by_cases hbound : x = min lo x ∨ x = max hi x
  · obtain ⟨a, ha, b, hb, hn⟩ := hm
    exact False.elim (hn (((e hbound).2 a ha).trans ((e hbound).2 b hb).symm))
  · omega

private def Positive (P Q b x y : Nat) : Prop :=
  ∃ r, 0 < r ∧ x = b + P * r ∧ y = b + Q * r

-- In the absence of a positive carry, a closed walk is constant.
private theorem find_positive {P Q x z : Nat} (hq : 0 < Q) (hPQ : Q < P)
    (bs : List Nat) (h : Walk (CarryStep P Q) bs x z) :
    (x ≤ z ∧ (x = z → ∀ b ∈ bs, b = x)) ∨
    ∃ pre a post u v, bs = pre ++ a :: post ∧
      Walk (CarryStep P Q) pre x u ∧ Positive P Q a u v ∧
      Walk (CarryStep P Q) post v z := by
  induction bs generalizing x with
  | nil =>
    change x = z at h
    exact Or.inl ⟨by omega, by simp⟩
  | cons b bs ih =>
    obtain ⟨y, hs, ht⟩ := h
    rcases ih ht with ht' | ⟨pre, a, post, u, v, he, hpre, hap, hpost⟩
    · have inc := between hq hPQ hs
      rcases hs with ⟨rfl, rfl⟩ | hp | ⟨r, hr, hx, hy⟩
      · exact Or.inl ⟨ht'.1, fun e => List.forall_mem_cons.mpr ⟨rfl, ht'.2 e⟩⟩
      · exact Or.inr ⟨[], b, bs, x, y, rfl, rfl, hp, ht⟩
      · have := Nat.mul_lt_mul_of_pos_right hPQ hr
        exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨b :: pre, a, post, u, v, congrArg (b :: ·) he,
        ⟨y, hs, hpre⟩, hap, hpost⟩

private def Splice (P Q : Nat) (bs : List Nat) (I : Nat → Prop) : Prop :=
  ∃ a ∈ bs, ∃ b ∈ bs, ∃ x c d r s : Nat,
    0 < r ∧ 0 < s ∧ x = a + P * r ∧ c = a + Q * r ∧
    b = c + P * s ∧ b = d + Q * s ∧ I c ∧ I d ∧
    ∃ tail, (∀ v ∈ tail, v ∈ bs) ∧ Walk (CarryStep P Q) tail d x

-- Retain the most recent positive carry while crossing zero carries.
-- The rising endpoint forces a negative carry before the suffix ends.
private theorem seek_switch {P Q : Nat} {bs : List Nat} {I : Nat → Prop}
    (hPQ : Q < P)
    (keep : ∀ a ∈ bs, ∀ x y, I x → CarryStep P Q a x y → I y)
    (as back : List Nat) {a x c z : Nat}
    (has : ∀ b ∈ as, b ∈ bs) (hback : ∀ b ∈ back, b ∈ bs)
    (ha : a ∈ bs) (hp : Positive P Q a x c) (hc : I c) (hcz : c < z)
    (h : Walk (CarryStep P Q) as c z)
    (hb : Walk (CarryStep P Q) back z x) : Splice P Q bs I := by
  induction as generalizing back a x c with
  | nil =>
    change c = z at h
    omega
  | cons b as ih =>
    obtain ⟨d, hs, ht⟩ := h
    have hm := has b (by simp)
    have htail : ∀ v ∈ as, v ∈ bs := fun v hv => has v (List.mem_cons_of_mem _ hv)
    have hd := keep b hm c d hc hs
    rcases hs with ⟨hcb, hdb⟩ | ⟨t, ht', hin, hout⟩ | ⟨s, hs, hin, hout⟩
    · rw [hdb, ← hcb] at ht
      exact ih back htail hback ha hp hc hcz ht hb
    · obtain ⟨r, hr, hxr, hcr⟩ := hp
      have hlt := Nat.mul_lt_mul_of_pos_right hPQ ht'
      have back' := (walk_append back [a]).mpr
        ⟨x, hb, c, Or.inr (Or.inl ⟨r, hr, hxr, hcr⟩), rfl⟩
      exact ih (back ++ [a]) htail (List.forall_mem_append.mpr ⟨hback, by simpa⟩)
        hm ⟨t, ht', hin, hout⟩ hd (by omega) ht back'
    · obtain ⟨r, hr, hxr, hcr⟩ := hp
      exact ⟨a, ha, b, hm, x, c, d, r, s, hr, hs, hxr, hcr, hin, hout, hc, hd,
        as ++ back, List.forall_mem_append.mpr ⟨htail, hback⟩,
        (walk_append as back).mpr ⟨z, ht, hb⟩⟩

private theorem splice_of_walk {P Q x : Nat} {bs : List Nat} {I : Nat → Prop}
    (hq : 0 < Q) (hPQ : Q < P) (hm : Mixed bs)
    (h : Walk (CarryStep P Q) bs x x) (hx : I x)
    (keep : ∀ a ∈ bs, ∀ u v, I u → CarryStep P Q a u v → I v) :
    Splice P Q bs I := by
  rcases find_positive hq hPQ bs h with ⟨_, hflat⟩ | ⟨pre, a, post, u, v, he, hpre, hp, hpost⟩
  · obtain ⟨a, ha, b, hb, hn⟩ := hm
    exact False.elim (hn ((hflat rfl a ha).trans (hflat rfl b hb).symm))
  · have hsub : ∀ b ∈ pre, b ∈ bs := by intro b hb; rw [he]; simp [hb]
    have htail : ∀ b ∈ post, b ∈ bs := by intro b hb; rw [he]; simp [hb]
    have ha : a ∈ bs := by rw [he]; simp
    have hu := walk_preserves (fun b hb => keep b (hsub b hb)) hpre hx
    have hv := keep a ha u v hu (Or.inr (Or.inl hp))
    obtain ⟨r, hr, hrx, hry⟩ := hp
    have := Nat.mul_lt_mul_of_pos_right hPQ hr
    exact seek_switch hPQ keep (post ++ pre) [] (List.forall_mem_append.mpr ⟨htail, hsub⟩)
      (by simp) ha ⟨r, hr, hrx, hry⟩ hv (by omega)
      ((walk_append post pre).mpr ⟨x, hpost, hpre⟩) rfl

private theorem splice_successor {P Q a x c d r : Nat} {bs tail : List Nat}
    (ha : a ∈ bs) (hr : 0 < r) (hx : x = a + P * r) (hc : c = a + Q * r)
    (hm : ∀ v ∈ tail, v ∈ bs) (ht : Walk (CarryStep P Q) tail d x) :
    ∃ b ∈ bs, ∃ z, CarryStep P Q b d z := by
  cases tail with
  | nil =>
    change d = x at ht
    subst d
    exact ⟨a, ha, c, Or.inr (Or.inl ⟨r, hr, hx, hc⟩)⟩
  | cons b bs' =>
    obtain ⟨z, hz, _⟩ := ht
    exact ⟨b, hm b (by simp), z, hz⟩

theorem mixed_has_pos_neg_splice {P Q lo hi : Nat}
    (hq : 0 < Q) (hPQ : Q < P) (hc : Nat.Coprime P Q)
    (bs : List Nat) (hr : ∀ b ∈ bs, lo ≤ b ∧ b ≤ hi) (hm : Mixed bs)
    (hd : geom P Q bs.length ∣ numerator P Q bs) :
    ∃ b_pos ∈ bs, ∃ b_neg ∈ bs, ∃ c d r s : Nat,
      1 ≤ r ∧ 1 ≤ s ∧ lo < c ∧ c < hi ∧
      c = b_pos + Q * r ∧ c + P * s = b_neg ∧ d = b_neg - Q * s ∧
      ∃ b_next ∈ bs, ∃ z, CarryStep P Q b_next d z := by
  obtain ⟨x, h⟩ := closed hq hPQ hc bs hd
  have preserve : ∀ a ∈ bs, ∀ u v, lo < u ∧ u < hi → CarryStep P Q a u v →
      lo < v ∧ v < hi := by
    intro a ha u v hu hv
    have := between hq hPQ hv
    have := hr a ha
    omega
  obtain ⟨a, ha, b, hb, u, c, d, r, s, hr', hs, hu, hcr, hcs, hds, hi', _, tail, ht, hw⟩ :=
    splice_of_walk hq hPQ hm h (interior_of_mixed hq hPQ bs hr hm h) preserve
  exact ⟨a, ha, b, hb, c, d, r, s, hr', hs, hi'.1, hi'.2, hcr, hcs.symm, by omega,
    splice_successor ha hr' hu hcr ht hw⟩

private def binaryWords : Nat → List Word
  | 0 => [[]]
  | n + 1 => (binaryWords n).map (false :: ·) ++ (binaryWords n).map (true :: ·)

private theorem mem_binaryWords (w : Word) : w ∈ binaryWords w.length := by
  induction w with
  | nil => simp [binaryWords]
  | cons b w ih =>
    cases b <;> simp only [List.length_cons, binaryWords, List.mem_append]
    · exact Or.inl (List.mem_map_of_mem ih)
    · exact Or.inr (List.mem_map_of_mem ih)

private def digits85 : List Nat :=
  ((binaryWords 8).filter (fun w => w.count true == 5)).map B

private theorem digit_of_B85 {w : Word} (h : B85 w) : B w ∈ digits85 := by
  obtain ⟨hlen, hcount⟩ := h
  apply List.mem_map_of_mem
  exact List.mem_filter.mpr ⟨hlen ▸ mem_binaryWords w, by simp [hcount]⟩

private theorem digit_bounds {b : Nat} (hb : b ∈ digits85) : 211 ≤ b ∧ b ≤ 1688 :=
  of_decide_eq_true (List.all_eq_true.mp
    (show digits85.all (fun v => decide (211 ≤ v ∧ v ≤ 1688)) = true by decide) b hb)

private theorem digits_of_words {ws : List Word} (hw : ∀ w ∈ ws, B85 w) :
    ∀ b ∈ ws.map B, b ∈ digits85 := by
  intro b hb
  obtain ⟨w, h, rfl⟩ := List.mem_map.mp hb
  exact digit_of_B85 (hw w h)

private theorem block85 {w : Word} (hw : B85 w) : twos w = 256 ∧ threes w = 243 := by
  obtain ⟨hl, hc⟩ := hw
  simp [twos, threes_count, hl, hc]

private def carries : List Nat := List.range' 1 5

-- With both carry magnitudes positive, even the smallest multiplier
-- allows eleven gaps. Check candidate membership without enumerating words of blocks.
private def switchTable (p expected : Nat) : Bool :=
  digits85.all fun a =>
    carries.all fun r =>
      carries.all fun s =>
        !digits85.contains (a + 243 * r + p * s) ||
          (a == 421 && r == 1 && s == expected)

private theorem switch85 {p j a b r s : Nat} (hp : 256 ≤ p)
    (cert : switchTable p j = true)
    (ha : a ∈ digits85) (hb : b ∈ digits85)
    (hr : 0 < r) (hs : 0 < s) (he : b = a + 243 * r + p * s) :
    a = 421 ∧ r = 1 ∧ s = j := by
  have lo := (digit_bounds ha).1
  have hi := (digit_bounds hb).2
  have hp' : p ≤ p * s := Nat.le_mul_of_pos_right _ hs
  have hps : 256 * s ≤ p * s := Nat.mul_le_mul_right _ hp
  have hrange : r ∈ carries := List.mem_range'_1.mpr (by omega)
  have hsrange : s ∈ carries := List.mem_range'_1.mpr (by omega)
  have checked := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp cert a ha) r hrange) s hsrange
  rw [← he] at checked
  simpa [hb, Bool.and_assoc] using checked

private theorem step_residue {P Q b x y : Nat} (h : CarryStep P Q b x y) :
    x % P = b % P := by
  rcases h with ⟨rfl, _⟩ | ⟨k, _, e, _⟩ | ⟨k, _, e, _⟩
  · rfl
  · rw [e, Nat.add_mul_mod_self_left]
  · exact ((congrArg (· % P) e).trans (Nat.add_mul_mod_self_left x P k)).symm

private theorem no_716 {b y : Nat} (hb : b ∈ digits85) (h : CarryStep 256 243 b 716 y) :
    False := by
  have cert : (digits85.all fun v => v % 256 != 204) = true := by decide
  have missing := List.all_eq_true.mp cert b hb
  have he : b % 256 = 204 := (step_residue h).symm
  simp [he] at missing

theorem no_mixed_B85 (ws : List Word)
    (hw : ∀ w ∈ ws, B85 w) (hm : Mixed (ws.map B)) :
    ¬ (geom 256 243 ws.length ∣ numerator 256 243 (ws.map B)) := by
  intro hd
  have hmemb := digits_of_words hw
  have hd' : geom 256 243 (ws.map B).length ∣ numerator 256 243 (ws.map B) := by
    simpa only [List.length_map] using hd
  obtain ⟨a, ha, b, hb, c, d, r, s, hr, hs, _, _, hcr, hcs, hd, v, hv, z, hz⟩ :=
    mixed_has_pos_neg_splice (by decide) (by decide) (by decide) (ws.map B)
      (fun b hb => digit_bounds (hmemb b hb)) hm hd'
  obtain ⟨rfl, rfl, rfl⟩ := switch85 (by decide : 256 ≤ 256)
    (by decide : switchTable 256 4 = true) (hmemb a ha) (hmemb b hb) hr hs (by omega)
  have e : d = 716 := by omega
  rw [e] at hz
  exact no_716 (hmemb v hv) hz

private theorem numerator_constant {P Q b : Nat} (bs : List Nat) (h : ∀ a ∈ bs, a = b) :
    numerator P Q bs = b * geom P Q bs.length := by
  induction bs with
  | nil => simp [numerator, geom]
  | cons a as ih =>
    rw [numerator, h a (by simp), ih (fun v hv => h v (List.mem_cons_of_mem _ hv)),
      List.length_cons, geom, Nat.mul_add, Nat.mul_left_comm P b]

private theorem constant_digit {P Q : Nat} {bs : List Nat} (hq : 0 < Q)
    (hPQ : Q < P) (hne : 0 < bs.length) (hm : ¬ Mixed bs)
    (hd : P ^ bs.length - Q ^ bs.length ∣ numerator P Q bs) :
    ∃ b ∈ bs, P - Q ∣ b := by
  cases bs with
  | nil => simp at hne
  | cons b bs =>
    have all : ∀ a ∈ b :: bs, a = b := by
      intro a ha
      by_cases e : a = b
      · exact e
      · exact False.elim (hm ⟨a, ha, b, by simp, e⟩)
    refine ⟨b, by simp, ?_⟩
    have hg := geom_pos (P := P) hq hne
    rw [difference P Q _ (Nat.le_of_lt hPQ), numerator_constant _ all] at hd
    exact (Nat.mul_dvd_mul_iff_right hg).mp hd

private theorem no_constant_small {p b : Nat} (hb : b ∈ digits85)
    (cert : (digits85.all fun v => v % (p - 243) != 0) = true) :
    ¬ (p - 243 ∣ b) := by
  intro h
  have checked := List.all_eq_true.mp cert b hb
  simp [Nat.mod_eq_zero_of_dvd h] at checked

theorem no_cycle_B85 (ws : List Word)
    (hne : ws ≠ []) (hw : ∀ w ∈ ws, B85 w) :
    ¬ (twos ws.flatten - threes ws.flatten ∣ B ws.flatten) := by
  intro hd
  obtain ⟨hp, hq, hb⟩ := block_bridge ws (fun w hw' => block85 (hw w hw'))
  rw [hp, hq, hb] at hd
  by_cases hm : Mixed (ws.map B)
  · apply no_mixed_B85 ws hw hm
    rw [difference 256 243 ws.length (by decide)] at hd
    exact Nat.dvd_trans (Nat.dvd_mul_left _ _) hd
  · have hh : 0 < (ws.map B).length := by simpa using List.length_pos_iff.mpr hne
    obtain ⟨b, hb, h⟩ := constant_digit (by decide : 0 < 243) (by decide : 243 < 256)
      hh hm (by simpa only [List.length_map] using hd)
    exact no_constant_small (digits_of_words hw b hb)
      (by decide : (digits85.all fun v => v % (256 - 243) != 0) = true) h

private theorem numerator_scale (P Q M : Nat) (bs : List Nat) :
    numerator P Q (bs.map (M * ·)) = M * numerator P Q bs := by
  induction bs with
  | nil => simp [numerator]
  | cons b bs ih =>
    simp only [List.map_cons, numerator, List.length_map, ih, Nat.mul_add]
    ac_rfl

private theorem coprime_difference {a b : Nat} (hc : Nat.Coprime a b) (hl : b ≤ a) :
    Nat.Coprime a (a - b) := by
  rw [Nat.Coprime, Nat.gcd_self_sub_right hl]
  exact hc

-- Cancelling the padding scale at the full-divisor level is valid because
-- the scale divides P^n and P^n is coprime to P^n - Q^n.
private theorem cancel_padding {m : Nat} {ws : List Word}
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, B85 w)
    (h : twos (ws.map (padZero m)).flatten - threes (ws.map (padZero m)).flatten ∣
      B (ws.map (padZero m)).flatten) :
    (2 ^ m * 256) ^ ws.length - 243 ^ ws.length ∣ numerator (2 ^ m * 256) 243 (ws.map B) := by
  let P := 2 ^ m * 256
  have hpow : 0 < 2 ^ m := Nat.pow_pos (by decide)
  have hPQ : 243 ≤ P := by dsimp [P]; omega
  have hc : Nat.Coprime P 243 :=
    ((show Nat.Coprime 2 243 by decide).pow_left m).mul_left (by decide)
  have pars : ∀ w ∈ ws.map (padZero m), twos w = P ∧ threes w = 243 := by
    intro w h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    obtain ⟨hp, hq⟩ := block85 (hw v hv)
    obtain ⟨ap, aq, _⟩ := padding m v
    exact ⟨by rw [ap, hp], by rw [aq, hq]⟩
  obtain ⟨hp, hq, hb⟩ := block_bridge _ pars
  have scale : (ws.map (padZero m)).map B = (ws.map B).map (2 ^ m * ·) := by
    simp only [List.map_map, Function.comp_def, (padding m _).2.2]
  rw [hp, hq, hb, List.length_map, scale, numerator_scale] at h
  have hd : 2 ^ m ∣ P ^ ws.length :=
    Nat.dvd_trans (Nat.dvd_mul_right _ _) (by simpa using Nat.pow_dvd_pow P (show 1 ≤ ws.length by omega))
  have hcop := (coprime_difference (hc.pow _ _) (Nat.pow_le_pow_left hPQ ws.length)).coprime_dvd_left hd
  exact hcop.symm.dvd_of_dvd_mul_left h

private theorem step_preserves_divisor {P Q b x y : Nat} (hPQ : Q ≤ P)
    (hx : P - Q ∣ x) (h : CarryStep P Q b x y) : P - Q ∣ y := by
  rcases h with ⟨e, f⟩ | ⟨k, _, e, f⟩ | ⟨k, _, e, f⟩
  · rwa [f, ← e]
  · have hm := Nat.mul_le_mul_right k hPQ
    have y_eq : y = x - (P - Q) * k := by rw [Nat.sub_mul]; omega
    exact y_eq ▸ Nat.dvd_sub hx (Nat.dvd_mul_right _ _)
  · have hm := Nat.mul_le_mul_right k hPQ
    have y_eq : y = x + (P - Q) * k := by rw [Nat.sub_mul]; omega
    exact y_eq ▸ Nat.dvd_add hx (Nat.dvd_mul_right _ _)

private theorem integral_splice {P : Nat} {bs : List Nat} (hPQ : 243 < P)
    (hc : Nat.Coprime P 243) (hm : Mixed bs)
    (hd : P ^ bs.length - 243 ^ bs.length ∣ numerator P 243 bs) :
    Splice P 243 bs (fun x => P - 243 ∣ x) := by
  obtain ⟨k, hk⟩ := hd
  rw [difference P 243 _ (Nat.le_of_lt hPQ), Nat.mul_comm (P - 243), Nat.mul_assoc] at hk
  have walk := walk_of_quotient (by decide) hPQ hc bs hk
  exact splice_of_walk (by decide) hPQ hm walk (Nat.dvd_mul_right _ _)
    (fun _ _ _ _ => step_preserves_divisor (Nat.le_of_lt hPQ))

private theorem absorbed_1202 {bs : List Nat} {x : Nat}
    (hr : ∀ b ∈ bs, b ∈ digits85) (h : Walk (CarryStep 512 243) bs 1202 x) : x = 1202 := by
  apply walk_preserves (I := (· = 1202)) ?_ h rfl
  intro b hb u v hu hs
  subst u
  have same : b % 512 = 1202 % 512 := (step_residue hs).symm
  have cert : (digits85.all fun t => t % 512 != 1202 % 512 || t == 1202) = true := by decide
  have he := List.all_eq_true.mp cert b (hr b hb)
  have eb : b = 1202 := by simpa [same] using he
  subst b
  have := between (by decide : 0 < 243) (by decide : 243 < 512) hs
  omega

private theorem no_normalized_pad_one {bs : List Nat} (hr : ∀ b ∈ bs, b ∈ digits85)
    (hm : Mixed bs) (hd : 512 ^ bs.length - 243 ^ bs.length ∣ numerator 512 243 bs) :
    False := by
  obtain ⟨a, ha, b, hb, x, c, d, r, s, hr', hs, hx, hcr, hcs, hds, _, _, tail, hm', ht⟩ :=
    integral_splice (by decide) (by decide) hm hd
  obtain ⟨rfl, rfl, rfl⟩ := switch85 (by decide : 256 ≤ 512)
    (by decide : switchTable 512 2 = true) (hr a ha) (hr b hb) hr' hs (by omega)
  have ed : d = 1202 := by omega
  subst d
  have := absorbed_1202 (fun b hb => hr b (hm' b hb)) ht
  omega

private theorem no_normalized_pad_two {bs : List Nat} (hr : ∀ b ∈ bs, b ∈ digits85)
    (hm : Mixed bs) (hd : 1024 ^ bs.length - 243 ^ bs.length ∣ numerator 1024 243 bs) :
    False := by
  obtain ⟨a, ha, b, hb, _, c, d, r, s, hr', hs, _, hcr, hcs, hds, _, hd', _, _, _⟩ :=
    integral_splice (by decide) (by decide) hm hd
  obtain ⟨rfl, rfl, rfl⟩ := switch85 (by decide : 256 ≤ 1024)
    (by decide : switchTable 1024 1 = true) (hr a ha) (hr b hb) hr' hs (by omega)
  have ed : d = 1445 := by omega
  have residue : (4 * d) % 781 = 313 := by rw [ed]
  have zero := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hd' 4)
  exact (by decide : 313 ≠ 0) (residue.symm.trans zero)

private theorem no_normalized_pad_large {P : Nat} {bs : List Nat} (hp : 1477 < P)
    (hc : Nat.Coprime P 243) (hr : ∀ b ∈ bs, b ∈ digits85) (hm : Mixed bs)
    (hd : P ^ bs.length - 243 ^ bs.length ∣ numerator P 243 bs) : False := by
  obtain ⟨a, ha, b, hb, _, c, _, r, s, _, hs, _, hcr, hcs, _, _, _, _, _, _⟩ :=
    integral_splice (by omega) hc hm hd
  have := (digit_bounds (hr a ha)).1
  have := (digit_bounds (hr b hb)).2
  have := Nat.le_mul_of_pos_right P hs
  omega

theorem no_cycle_padded_B85 (m : Nat) (ws : List Word)
    (hne : ws ≠ []) (hw : ∀ w ∈ ws, B85 w) :
    ¬ (twos (ws.map (padZero m)).flatten - threes (ws.map (padZero m)).flatten ∣
      B (ws.map (padZero m)).flatten) := by
  intro h
  have hn := List.length_pos_iff.mpr hne
  have hlen : 0 < (ws.map B).length := by simpa using hn
  have hr := digits_of_words hw
  have hd := cancel_padding hn hw h
  rw [← List.length_map (f := B) (as := ws)] at hd
  have hpower : 0 < 2 ^ m := Nat.pow_pos (by decide)
  have hPQ : 243 < 2 ^ m * 256 := by omega
  rcases m with _ | _ | _ | m
  · exact no_cycle_B85 ws hne hw (by simpa only [show padZero 0 = id from rfl, List.map_id] using h)
  · by_cases hm : Mixed (ws.map B)
    · exact no_normalized_pad_one hr hm hd
    · obtain ⟨b, hb, hdiv⟩ := constant_digit (by decide) hPQ hlen hm hd
      exact no_constant_small (hr b hb)
        (by decide : (digits85.all fun v => v % (512 - 243) != 0) = true) hdiv
  · by_cases hm : Mixed (ws.map B)
    · exact no_normalized_pad_two hr hm hd
    · obtain ⟨b, hb, hdiv⟩ := constant_digit (by decide) hPQ hlen hm hd
      exact no_constant_small (hr b hb)
        (by decide : (digits85.all fun v => v % (1024 - 243) != 0) = true) hdiv
  · have hlarge : 8 ≤ 2 ^ (m + 1 + 1 + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ m + 1 + 1 + 1)
    by_cases hm : Mixed (ws.map B)
    · have hc := ((show Nat.Coprime 2 243 by decide).pow_left (m + 1 + 1 + 1)).mul_left
        (show Nat.Coprime 256 243 by decide)
      exact no_normalized_pad_large (by omega) hc hr hm hd
    · obtain ⟨b, hb, hdiv⟩ := constant_digit (by decide) hPQ hlen hm hd
      have := digit_bounds (hr b hb)
      have := Nat.eq_zero_of_dvd_of_lt hdiv (by omega)
      omega

private def Affine (w : Word) (x y : Nat) : Prop := twos w * y = threes w * x + B w

private theorem affine_split {u v : Word} {x z : Nat} (h : Affine (u ++ v) x z) :
    ∃ y, Affine u x y ∧ Affine v y z := by
  unfold Affine at h ⊢
  rw [twos_append, threes_append, B_append] at h
  have e : threes v * (threes u * x + B u) + twos u * B v = twos u * (twos v * z) := by
    rw [← Nat.mul_assoc (twos u), h, Nat.mul_add]
    ac_rfl
  have cop : Nat.Coprime (twos u) (threes v) := by
    rw [twos, threes_count]
    exact (show Nat.Coprime 2 3 by decide).pow _ _
  have hdiv := (Nat.dvd_add_iff_left (Nat.dvd_mul_right (twos u) (B v))).mpr ⟨_, e⟩
  obtain ⟨y, hy⟩ := cop.dvd_of_dvd_mul_left hdiv
  rw [hy, Nat.mul_left_comm _ (twos u), ← Nat.mul_add] at e
  exact ⟨y, hy.symm, (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) e).symm⟩

private theorem affine_append {u v : Word} {x y z : Nat}
    (h₁ : Affine u x y) (h₂ : Affine v y z) : Affine (u ++ v) x z := by
  unfold Affine at *
  rw [twos_append, threes_append, B_append, Nat.mul_assoc, h₂, Nat.mul_add,
    Nat.mul_left_comm (twos u) (threes v), h₁, Nat.mul_add]
  ac_rfl

private theorem affine_walk {α : Type} (f : α → Word) (as : List α) {x z : Nat}
    (h : Affine (as.map f).flatten x z) : Walk (Affine ∘ f) as x z := by
  induction as generalizing x with
  | nil =>
    have e : z = x := by simpa [Affine, twos, threes, B] using h
    exact e.symm
  | cons a as ih =>
    obtain ⟨y, hy, hz⟩ := affine_split h
    exact ⟨y, hy, ih hz⟩

private theorem affine_of_walk {α : Type} (f : α → Word) (as : List α) {x z : Nat}
    (h : Walk (Affine ∘ f) as x z) : Affine (as.map f).flatten x z := by
  induction as generalizing x with
  | nil =>
    change x = z at h
    simpa [Affine, twos, threes, B] using h.symm
  | cons a as ih =>
    obtain ⟨y, hy, hz⟩ := h
    exact affine_append hy (ih hz)

private theorem piece_append (g h : List Bool) : piece (g ++ h) = piece g ++ piece h := by
  simp [piece]

private theorem piece_params (g : List Bool) :
    twos (piece g) = 8 ^ g.count false * 16 ^ g.count true ∧
    threes (piece g) = 9 ^ (g.count false + g.count true) := by
  induction g with
  | nil => decide
  | cons t g ih =>
    change twos (tile t ++ piece g) = _ ∧ threes (tile t ++ piece g) = _
    rw [twos_append, threes_append, ih.1, ih.2]
    cases t
    · rw [show twos (tile false) = 8 by decide, show threes (tile false) = 9 by decide]
      simp only [List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true), Nat.pow_add, Nat.pow_one]
      constructor <;> ac_rfl
    · rw [show twos (tile true) = 16 by decide, show threes (tile true) = 9 by decide]
      simp only [List.count_cons_self, List.count_cons_of_ne (by decide : true ≠ false), Nat.pow_add, Nat.pow_one]
      constructor <;> ac_rfl

-- In the coordinate x + 5, the short tile has zero shift and the
-- long tile has numerator shift 40 over denominator 16.
private def shift : List Bool → Nat
  | [] => 0
  | false :: g => 8 * shift g
  | true :: g => 40 * threes (piece g) + 16 * shift g

private theorem shift_identity (g : List Bool) :
    B (piece g) + 5 * twos (piece g) = 5 * threes (piece g) + shift g := by
  induction g with
  | nil => decide
  | cons t g ih =>
    change B (tile t ++ piece g) + 5 * twos (tile t ++ piece g) =
      5 * threes (tile t ++ piece g) + shift (t :: g)
    rw [B_append, twos_append, threes_append]
    cases t
    · rw [show B (tile false) = 5 by decide, show twos (tile false) = 8 by decide,
        show threes (tile false) = 9 by decide, shift]
      omega
    · rw [show B (tile true) = 5 by decide, show twos (tile true) = 16 by decide,
        show threes (tile true) = 9 by decide, shift]
      omega

private theorem shift_append_long (g : List Bool) :
    shift (g ++ [true]) = 9 * shift g + 40 * twos (piece g) := by
  induction g with
  | nil => decide
  | cons t g ih =>
    rw [List.cons_append]
    change shift (t :: (g ++ [true])) = 9 * shift (t :: g) + 40 * twos (tile t ++ piece g)
    rw [twos_append]
    cases t
    · rw [shift, shift, ih, show twos (tile false) = 8 by decide]
      omega
    · rw [shift, shift, ih, piece_append, threes_append,
        show threes (piece [true]) = 9 by decide, show twos (tile true) = 16 by decide]
      omega

-- Moving short tiles towards the end can only increase the shift.
-- For a piece with a required final long tile, apply this bound to its prefix.
private theorem shift_bound (g : List Bool) :
    shift g ≤ 40 * 9 ^ g.count false * geom 16 9 (g.count true) := by
  induction g with
  | nil => decide
  | cons t g ih =>
    cases t
    · rw [shift, List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true)]
      calc
        _ ≤ 8 * (40 * 9 ^ g.count false * geom 16 9 (g.count true)) := Nat.mul_le_mul_left _ ih
        _ ≤ 9 * (40 * 9 ^ g.count false * geom 16 9 (g.count true)) := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by rw [Nat.pow_succ]; ac_rfl
    · rw [shift, (piece_params g).2, Nat.pow_add, List.count_cons_self,
        List.count_cons_of_ne (by decide : true ≠ false), geom]
      calc
        _ ≤ 40 * (9 ^ g.count false * 9 ^ g.count true) +
            16 * (40 * 9 ^ g.count false * geom 16 9 (g.count true)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _
        _ = _ := by rw [Nat.mul_add]; ac_rfl

private def aLimit (k : Nat) : Nat :=
  ([4, 9, 14, 19, 24, 29, 34, 39, 43, 48, 53, 58, 63][k]?).getD 0

-- Transferring an inequality down in the short-tile exponent uses 8 ≤ 9.
private theorem ratio_down {a b L R : Nat} (hab : a ≤ b)
    (h : 9 ^ b * L < 8 ^ b * R) : 9 ^ a * L < 8 ^ a * R := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  simp only [Nat.pow_add, Nat.mul_right_comm (9 ^ a), Nat.mul_right_comm (8 ^ a)] at h
  have hh := Nat.lt_of_lt_of_le h
    (Nat.mul_le_mul_left (8 ^ a * R) (Nat.pow_le_pow_left (by decide : 8 ≤ 9) k))
  exact Nat.lt_of_mul_lt_mul_right hh

private def capTest (k : Nat) : Prop :=
  8 ^ (aLimit k + 1) * 16 ^ (k + 1) < 9 ^ (aLimit k + 1) * 9 ^ (k + 1) ∧
  9 ^ aLimit k * (360 * geom 16 9 k + 93002 * 9 ^ (k + 1)) <
    8 ^ aLimit k * (93002 * 16 ^ (k + 1) - 40 * 16 ^ k)

private instance (k : Nat) : Decidable (capTest k) := by
  unfold capTest
  infer_instance

private theorem cap_checks {k : Nat} (hk : k < 13) : capTest k :=
  of_decide_eq_true (List.all_eq_true.mp
    (show (List.range 13).all (fun k => decide (capTest k)) = true by decide)
    k (List.mem_range.mpr hk))

private theorem group_shift_cap {g : List Bool} (hg : GroupedPiece g) :
    shift g + threes (piece g) * 93002 < twos (piece g) * 93002 := by
  have hne : g ≠ [] := by
    intro he
    subst g
    have := hg.1
    simp at this
  have hlast := (List.getLast?_eq_some_getLast hne).symm.trans hg.1
  have he : g.dropLast ++ [true] = g := by
    rw [← Option.some.inj hlast]
    exact List.dropLast_concat_getLast hne
  obtain ⟨pre, rfl⟩ : ∃ pre, g = pre ++ [true] := ⟨g.dropLast, he.symm⟩
  let a := pre.count false
  let k := pre.count true
  have hk : k < 13 := by
    have := hg.2.2.1
    simpa [k, Nat.add_one_le_iff] using this
  have con : 9 ^ a * 9 ^ (k + 1) < 8 ^ a * 16 ^ (k + 1) := by
    have := hg.2.2.2
    simpa [a, k, Nat.pow_add, Nat.mul_assoc] using this
  obtain ⟨hlimit, hcap⟩ := cap_checks hk
  have ha : a ≤ aLimit k := by
    by_cases h : a ≤ aLimit k
    · exact h
    · have hh := ratio_down (show aLimit k + 1 ≤ a by omega) con
      omega
  have cap := ratio_down ha hcap
  rw [Nat.mul_add, Nat.mul_sub] at cap
  rw [shift_append_long, (piece_params pre).1, (piece_params (pre ++ [true])).1,
    (piece_params (pre ++ [true])).2]
  simp only [List.count_append, List.count_cons_self, List.count_nil,
    List.count_cons_of_ne (by decide : true ≠ false), Nat.add_zero]
  change 9 * shift pre + 40 * (8 ^ a * 16 ^ k) + 9 ^ (a + (k + 1)) * 93002 <
    8 ^ a * 16 ^ (k + 1) * 93002
  rw [Nat.pow_add]
  have hs := Nat.mul_le_mul_left 9 (shift_bound pre)
  change 9 * shift pre ≤ 9 * (40 * 9 ^ a * geom 16 9 k) at hs
  rw [show 9 * (40 * 9 ^ a * geom 16 9 k) = 9 ^ a * (360 * geom 16 9 k) by
    rw [show 360 = 9 * 40 by decide]; ac_rfl] at hs
  rw [Nat.mul_left_comm (9 ^ a) 93002, Nat.mul_left_comm (8 ^ a) 93002,
    Nat.mul_left_comm (8 ^ a) 40] at cap
  rw [Nat.mul_comm (9 ^ a * 9 ^ (k + 1)) 93002, Nat.mul_comm (8 ^ a * 16 ^ (k + 1)) 93002]
  omega

private theorem group_contracts {g : List Bool} (hg : GroupedPiece g) :
    threes (piece g) < twos (piece g) := by
  rw [(piece_params g).1, (piece_params g).2]
  exact hg.2.2.2

private theorem group_step_bound {g : List Bool} {x y : Nat}
    (hg : GroupedPiece g) (h : Affine (piece g) x y) : y ≤ 92996 ∨ y < x := by
  have cap := group_shift_cap hg
  have con := group_contracts hg
  have e : twos (piece g) * (y + 5) = threes (piece g) * (x + 5) + shift g := by
    unfold Affine at h
    simp only [Nat.mul_add]
    have s := shift_identity g
    rw [Nat.mul_comm _ 5, Nat.mul_comm (threes (piece g)) 5]
    omega
  by_cases hy : y ≤ 92996
  · exact Or.inl hy
  · refine Or.inr (Nat.lt_of_not_ge fun hxy => ?_)
    have h₁ := Nat.mul_le_mul_left (threes (piece g)) (show x + 5 ≤ y + 5 by omega)
    have h₂ := Nat.mul_le_mul_left (twos (piece g) - threes (piece g)) (show 93002 ≤ y + 5 by omega)
    simp only [Nat.sub_mul] at h₂
    have h₃ := Nat.mul_le_mul_right 93002 (Nat.le_of_lt con)
    have h₄ := Nat.mul_le_mul_right (y + 5) (Nat.le_of_lt con)
    omega

private theorem group_walk_bound {gs : List (List Bool)} {x y : Nat}
    (hg : ∀ g ∈ gs, GroupedPiece g) (h : Walk (Affine ∘ piece) gs x y) :
    y ≤ max 92996 x := by
  apply walk_preserves (I := (· ≤ max 92996 x)) ?_ h (by omega)
  intro g hm u v hu he
  have := group_step_bound (hg g hm) he
  omega

private theorem group_cycle_bound {gs : List (List Bool)} {x : Nat}
    (hne : gs ≠ []) (hg : ∀ g ∈ gs, GroupedPiece g)
    (h : Walk (Affine ∘ piece) gs x x) : x ≤ 92996 := by
  cases gs with
  | nil => exact False.elim (hne rfl)
  | cons g gs =>
    obtain ⟨y, h₁, h₂⟩ := h
    have := group_step_bound (hg g (by simp)) h₁
    have := group_walk_bound (fun g hm => hg g (List.mem_cons_of_mem _ hm)) h₂
    omega

private theorem tile_walk {gs : List (List Bool)} {x z : Nat}
    (h : Walk (Affine ∘ piece) gs x z) : Walk (Affine ∘ tile) gs.flatten x z := by
  induction gs generalizing x with
  | nil => exact h
  | cons g gs ih =>
    obtain ⟨y, h₁, h₂⟩ := h
    exact (walk_append g gs.flatten).mpr ⟨y, affine_walk tile g h₁, ih h₂⟩

private theorem tile_residue {b : Bool} {x y : Nat} (h : Affine (tile b) x y) : x % 8 = 3 := by
  cases b
  · change 8 * y = 9 * x + 5 at h
    omega
  · change 16 * y = 9 * x + 5 at h
    omega

-- This is the inverse of 9^5 modulo 8 * 16^5, hence it also works
-- modulo 8 * P for every five-tile prefix.
private def lookInverse : Nat := 5053849

private def lookTest (g : List Bool) : Prop :=
  let P := twos (piece g)
  let Q := threes (piece g)
  let N := B (piece g)
  N ≤ 11 * P ∧ lookInverse * Q % (8 * P) = 1 ∧
    98299 ≤ lookInverse * (11 * P - N) % (8 * P)

private instance (g : List Bool) : Decidable (lookTest g) := by
  unfold lookTest
  infer_instance

private theorem look_checks {g : List Bool} (hg : g.length = 5) : lookTest g :=
  of_decide_eq_true (List.all_eq_true.mp
    (show (binaryWords 5).all (fun g => decide (lookTest g)) = true by decide)
    g (hg ▸ mem_binaryWords g))

private theorem five_tile_bound {g : List Bool} {x y : Nat}
    (hg : g.length = 5) (h : Affine (piece g) x y) (hy : y % 8 = 3) : 98299 ≤ x := by
  let P := twos (piece g)
  let Q := threes (piece g)
  let N := B (piece g)
  let M := 8 * P
  let D := 11 * P - N
  have he : P * y = Q * x + N := h
  have hchecks : N ≤ 11 * P ∧ lookInverse * Q % M = 1 ∧ 98299 ≤ lookInverse * D % M :=
    look_checks hg
  have hy' : y = 3 + 8 * (y / 8) := by
    have add := Nat.mod_add_div y 8
    omega
  have e : Q * x + N = 3 * P + M * (y / 8) := by
    calc
      _ = P * y := he.symm
      _ = P * (3 + 8 * (y / 8)) := congrArg (P * ·) hy'
      _ = _ := by
        dsimp only [M]
        rw [Nat.mul_add]
        ac_rfl
  have ed : Q * x + M = D + M * (y / 8) := by dsimp [D, M] at *; omega
  have hm : (Q * x) % M = D % M := by
    have hmod := congrArg (· % M) ed
    simpa only [Nat.add_mod_right, Nat.add_mul_mod_self_left] using hmod
  have res : x % M = lookInverse * D % M := by
    calc
      _ = (lookInverse * (Q * x)) % M := by
        rw [← Nat.mul_assoc, Nat.mul_mod (lookInverse * Q), hchecks.2.1, Nat.one_mul, Nat.mod_mod]
      _ = _ := by rw [Nat.mul_mod lookInverse (Q * x), Nat.mul_mod lookInverse D, hm]
  exact Nat.le_trans (res.symm ▸ hchecks.2.2) (Nat.mod_le _ _)

private theorem repeat_walk {α : Type} {edge : α → Nat → Nat → Prop} {as : List α} {x : Nat}
    (h : Walk edge as x x) (n : Nat) : Walk edge (List.replicate n as).flatten x x := by
  induction n with
  | zero => rfl
  | succ n ih => exact (walk_append as (List.replicate n as).flatten).mpr ⟨x, h, ih⟩

private theorem repeat_length {α : Type} (as : List α) (n : Nat) :
    (List.replicate n as).flatten.length = n * as.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

private theorem tile_cycle_lower {ts : List Bool} {x : Nat} (hn : 0 < ts.length)
    (h : Walk (Affine ∘ tile) ts x x) : 98299 ≤ x := by
  let tiles := (List.replicate 6 ts).flatten
  have ht : 6 ≤ tiles.length := by
    change 6 ≤ (List.replicate 6 ts).flatten.length
    rw [repeat_length]
    omega
  have hw : Walk (Affine ∘ tile) tiles x x := repeat_walk h 6
  have cut := (walk_append (tiles.take 5) (tiles.drop 5)).mp
    (show Walk (Affine ∘ tile) (tiles.take 5 ++ tiles.drop 5) x x by
      simpa only [List.take_append_drop] using hw)
  obtain ⟨y, h₁, h₂⟩ := cut
  have hn' : 0 < (tiles.drop 5).length := by rw [List.length_drop]; omega
  obtain ⟨b, rest, e⟩ := List.length_pos_iff_exists_cons.mp hn'
  rw [e] at h₂
  obtain ⟨z, hz, _⟩ := h₂
  exact five_tile_bound (List.length_take_of_le (by omega)) (affine_of_walk tile _ h₁) (tile_residue hz)

private theorem groups_weak_slope (gs : List (List Bool)) (hg : ∀ g ∈ gs, GroupedPiece g) :
    threes (gs.map piece).flatten ≤ twos (gs.map piece).flatten := by
  induction gs with
  | nil => decide
  | cons g gs ih =>
    simp only [List.map_cons, List.flatten_cons, threes_append, twos_append]
    exact Nat.mul_le_mul (Nat.le_of_lt (group_contracts (hg g (by simp))))
      (ih fun v hv => hg v (List.mem_cons_of_mem _ hv))

theorem no_grouped_110_1100 (gs : List (List Bool))
    (hne : gs ≠ []) (hg : ∀ g ∈ gs, GroupedPiece g) :
    ¬ (twos (gs.map piece).flatten - threes (gs.map piece).flatten ∣
      B (gs.map piece).flatten) := by
  rintro ⟨x, hx⟩
  have hs := Nat.mul_le_mul_right x (groups_weak_slope gs hg)
  have he : Affine (gs.map piece).flatten x x := by
    unfold Affine
    rw [Nat.sub_mul] at hx
    omega
  have walk := affine_walk piece gs he
  have upper := group_cycle_bound hne hg walk
  have hn : 0 < gs.flatten.length := by
    cases gs with
    | nil => exact False.elim (hne rfl)
    | cons g gs =>
      have hcount := (hg g (by simp)).2.1
      have hle : g.count true ≤ g.length := List.count_le_length
      rw [List.flatten_cons, List.length_append]
      omega
  have lower := tile_cycle_lower hn (tile_walk walk)
  omega

end Ret3Hybrid
