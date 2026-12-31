import Init

-- Standalone freeze. The six public theorems are grouped at the end.
-- Private derivations keep this file independently kernel-checkable.
namespace Ret3V2Struct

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
  | x :: xs => (if x then 1 else 0) + ones xs

def Reject (w : Word) : Prop := ¬ (twos w - threes w ∣ B w)
def Cuts (w : Word) : Prop := ∀ u v : Word, w = u ++ v → Reject (v ++ u)
def tile (g : Nat) : Word := true :: List.replicate g false
def gapsWord (gs : List Nat) : Word := (gs.map tile).flatten

def Mixed (bs : List Nat) : Prop := ∃ x ∈ bs, ∃ y ∈ bs, x ≠ y
def foldDigits (bs : List Nat) (k : Nat) : List Nat :=
  (List.range k).map fun j =>
    ((List.range bs.length).map fun i =>
       if i % k = j then bs[i]?.getD 0 else 0).sum

def Grouped (w : Word) : Prop :=
  ∃ (k : Nat) (e : Word), e ∈ [[true,false], [true,false,false],
      [true,true,false,false]] ∧
    w = repWord [true,true,false] k ++ e ∧ threes w < twos w

def moment (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | g :: gs => f g * 3^gs.length + 2^(g+1) * moment f gs
def quad : List Nat → Nat := moment (fun g => (2^g - 1)^2)
def topWeight (s : Nat) : List Nat → Nat := moment (fun g => if g = s then 1 else 0)
def absGap (w : Word) := (twos w - threes w) + (threes w - twos w)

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

-- A cut records both halves, so it still remembers the original base point.
private def Chain {α : Type} (R : α → Nat → Nat → Prop) : List α → Nat → Nat → Prop
  | [], x, z => x = z
  | a :: as, x, z => ∃ y, R a x y ∧ Chain R as y z

section Chains
variable {α : Type} {R : α → Nat → Nat → Prop} {w : List α} {x y z : Nat}

private theorem joinChain {u v : List α} (h : Chain R u x y) (k : Chain R v y z) :
    Chain R (u ++ v) x z := by
  induction u generalizing x with
  | nil => change x = y at h; subst x; exact k
  | cons a u ih =>
    obtain ⟨b, e, t⟩ := h
    exact ⟨b, e, ih t⟩

private def Site (R : α → Nat → Nat → Prop) (w : List α) (z x : Nat) :=
  ∃ u v, w = u ++ v ∧ Chain R u z x ∧ Chain R v x z

private theorem baseSite (h : Chain R w z z) : Site R w z z :=
  ⟨[], w, rfl, rfl, h⟩

private theorem mark : ∀ (t : List α) (a b : Nat), Chain R t a b →
    ∀ l r, w = l ++ t ++ r → Chain R l z a → Chain R r b z →
    Chain (fun d i j => R d i j ∧ Site R w z i ∧ Site R w z j) t a b := by
  intro t
  induction t with
  | nil => intro a b e _ _ _ _ _; exact (show a = b from e)
  | cons d t ih =>
    rintro a b ⟨c, e, f⟩ l r eq pl pr
    have eq' : w = l ++ (d :: t ++ r) := by simpa using eq
    have eq'' : w = (l ++ [d]) ++ t ++ r := by simpa using eq
    have pl' : Chain R (l ++ [d]) z c := joinChain pl ⟨c, e, rfl⟩
    have fr := joinChain f pr
    exact ⟨c, ⟨e, ⟨_, _, eq', pl, c, e, fr⟩,
      ⟨_, _, by rw [List.append_assoc] at eq''; exact eq'', pl', fr⟩⟩, ih c b f _ _ eq'' pl' pr⟩

-- Mark the entire cycle before moving the seam.
private theorem around (h : Site R w z x) :
    ∃ v, (∀ a, a ∈ v ↔ a ∈ w) ∧
      Chain (fun a i j => R a i j ∧ Site R w z i ∧ Site R w z j) v x x := by
  obtain ⟨u, v, hw, p, q⟩ := h
  exact ⟨v ++ u, fun a => by simp [hw, or_comm],
    joinChain (mark v x z q u [] (by simpa using hw) p rfl) (mark u z x p [] v hw rfl q)⟩

private theorem nextSite (ne : w ≠ []) (h : Site R w z x) :
    ∃ a ∈ w, ∃ y, R a x y ∧ Site R w z y := by
  obtain ⟨v, mem, c⟩ := around h
  cases v with
  | nil => cases w with
    | nil => exact False.elim (ne rfl)
    | cons a w => simp at mem; exact False.elim ((mem a).1 rfl)
  | cons a v =>
    obtain ⟨b, ⟨e, _, f⟩, _⟩ := c
    exact ⟨a, (mem a).mp (by simp), b, e, f⟩

private theorem leastSite (h : Chain R w z z) :
    ∃ m, Site R w z m ∧ ∀ i, Site R w z i → m ≤ i := by
  suffices ∀ n, Site R w z n → ∃ m, Site R w z m ∧ ∀ i, Site R w z i → m ≤ i from
    this z (baseSite h)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases e : ∃ i, Site R w z i ∧ i < n
    · obtain ⟨i, hi, lt⟩ := e
      exact ih i lt hi
    · exact ⟨n, hn, fun i hi => Nat.le_of_not_lt (fun lt => e ⟨i, hi, lt⟩)⟩

-- An excursion from a plateau has a first exit and a last entry.
private theorem excursion (m : Nat) (v : List α) (h : Chain R v x z) :
    (x = m → (∀ a ∈ v, R a m m) ∧ z = m ∨ ∃ a ∈ v, ∃ i, R a m i ∧ i ≠ m) ∧
    (z = m → (∀ a ∈ v, R a m m) ∧ x = m ∨ ∃ a ∈ v, ∃ i, R a i m ∧ i ≠ m) := by
  induction v generalizing x with
  | nil => change x = z at h; simp [h]
  | cons a v ih =>
    obtain ⟨b, e, t⟩ := h
    obtain ⟨f, g⟩ := ih t
    constructor
    · rintro rfl
      by_cases hb : b = x
      · subst b
        rcases f rfl with ⟨all, eq⟩ | ⟨d, mem, rest⟩
        · exact Or.inl ⟨List.forall_mem_cons.mpr ⟨e, all⟩, eq⟩
        · exact Or.inr ⟨d, List.mem_cons_of_mem _ mem, rest⟩
      · exact Or.inr ⟨a, by simp, b, e, hb⟩
    · intro eq
      rcases g eq with ⟨all, rfl⟩ | ⟨d, mem, rest⟩
      · by_cases hx : x = b
        · subst x; exact Or.inl ⟨List.forall_mem_cons.mpr ⟨e, all⟩, rfl⟩
        · exact Or.inr ⟨a, by simp, x, e, hx⟩
      · exact Or.inr ⟨d, List.mem_cons_of_mem _ mem, rest⟩

end Chains

-- Each step uses a single unsigned magnitude and an explicit direction.
private def Step (P Q b x y : Nat) : Prop :=
  (x = b ∧ y = b) ∨
  (∃ k, 0 < k ∧ x = b + P * k ∧ y = b + Q * k) ∨
  (∃ k, 0 < k ∧ b = x + P * k ∧ b = y + Q * k)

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
    Chain (Step P Q) bs x z := by
  induction bs generalizing x with
  | nil => simpa [Chain, numerator] using he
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

private theorem residue {P Q x y : Nat} (lt : Q < P) (bs : List Nat)
    (h : Chain (Step P Q) bs x y) (hx : P-Q ∣ x) : P-Q ∣ y := by
  induction bs generalizing x with
  | nil => change x = y at h; exact h ▸ hx
  | cons b bs ih =>
    obtain ⟨v, hv, t⟩ := h
    apply ih t
    rcases hv with ⟨rfl, rfl⟩ | ⟨k, _, e, f⟩ | ⟨k, _, e, f⟩
    · exact hx
    · have l := Nat.mul_le_mul_right k (Nat.le_of_lt lt)
      have g : x = v + (P-Q)*k := by rw [Nat.sub_mul]; omega
      rw [g] at hx
      exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)).mpr hx
    · have l := Nat.mul_le_mul_right k (Nat.le_of_lt lt)
      have g : v = x + (P-Q)*k := by rw [Nat.sub_mul]; omega
      rw [g]; exact Nat.dvd_add hx (Nat.dvd_mul_right _ _)

private theorem two_cat (u v : Word) : twos (u ++ v) = twos u * twos v := by
  simp only [twos, List.length_append, Nat.pow_add]

private theorem three_pow (w : Word) : threes w = 3 ^ ones w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [threes, ones, ih, Nat.pow_add]

private theorem ones_cat (u v : Word) : ones (u ++ v) = ones u + ones v := by
  induction u with
  | nil => simp [ones]
  | cons a u ih => rw [List.cons_append, ones, ones, ih, Nat.add_assoc]

private def Affine (w : Word) (x y : Nat) :=
  twos w * y = threes w * x + B w

private theorem cutAffine (u v : Word) {x z : Nat} (h : Affine (u ++ v) x z) :
    ∃ y, Affine u x y ∧ Affine v y z := by
  unfold Affine at *
  rw [two_cat, threes_append, B_append] at h
  have e : twos u * (twos v * z - B v) = threes v * (threes u * x + B u) := by
    rw [Nat.mul_sub, ← Nat.mul_assoc, h, ← Nat.add_assoc, Nat.add_sub_cancel, Nat.mul_add]
    ac_rfl
  have cop : Nat.Coprime (twos u) (threes v) := by
    rw [twos, three_pow]
    exact ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  obtain ⟨y, hy⟩ := cop.dvd_of_dvd_mul_left ⟨_, e.symm⟩
  refine ⟨y, hy.symm, Nat.eq_of_mul_eq_mul_left (show 0 < twos u from Nat.pow_pos (by decide)) ?_⟩
  rw [← Nat.mul_assoc, h, Nat.mul_add, Nat.mul_left_comm _ (threes v), ← hy, Nat.mul_add]
  ac_rfl

private theorem composeAffine {u v : Word} {x y z : Nat}
    (h : Affine u x y) (g : Affine v y z) : Affine (u ++ v) x z := by
  unfold Affine at *
  rw [two_cat, threes_append, B_append, Nat.mul_assoc, g, Nat.mul_add,
    Nat.mul_left_comm _ (threes v), h, Nat.mul_add]
  ac_rfl

private theorem closure {w : Word} (lt : threes w < twos w) (hd : twos w - threes w ∣ B w) :
    ∃ x, Affine w x x := by
  obtain ⟨x, hx⟩ := hd
  refine ⟨x, ?_⟩
  unfold Affine
  rw [hx, ← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt lt)]

private def Bit (a : Bool) (x y : Nat) := 2*y = if a then 3*x+1 else x

private theorem bitChain {x z : Nat} (w : Word) (h : Affine w x z) : Chain Bit w x z := by
  induction w generalizing x with
  | nil =>
    change 1 * z = 1 * x + 0 at h
    change x = z
    omega
  | cons a w ih =>
    obtain ⟨y, e, t⟩ := cutAffine [a] w h
    refine ⟨y, ?_, ih t⟩
    cases a <;> simpa [Affine, Bit, twos, threes, B] using e

private def shortcut (x : Nat) := if x % 2 = 0 then x / 2 else (3*x+1)/2

private theorem deterministic {a : Bool} {x y : Nat} (e : Bit a x y) : shortcut x = y := by
  unfold shortcut
  cases a <;> simp [Bit] at e <;> split <;> omega

-- Bounded descent is only used to certify the starting threshold for the
-- uniform ratio bound. The number of turns around the cycle is unrestricted.
private def reachesPair : Nat → Nat → Bool
  | 0, x => decide (x ≤ 2)
  | n+1, x => if x ≤ 2 then true else reachesPair n (shortcut x)

private theorem threshold (x : Nat) (hx : x < 33) : reachesPair 80 x = true := by
  have h : (List.range 33).all (reachesPair 80) = true := by decide +kernel
  exact List.all_eq_true.mp h x (List.mem_range.mpr hx)

private theorem staysSmall {x z : Nat} (w : Word) (p : Chain Bit w x z) (hx : x ≤ 2) :
    z ≤ 2 := by
  induction w generalizing x with
  | nil => change x = z at p; omega
  | cons a w ih =>
    obtain ⟨y, e, t⟩ := p
    apply ih t
    cases a <;> simp [Bit] at e <;> omega

private theorem largeSite {w : Word} {z : Nat} (ne : w ≠ []) (hz : 2 < z)
    (x : Nat) (sx : Site Bit w z x) : 33 ≤ x := by
  have aux : ∀ n i, Site Bit w z i → reachesPair n i = true → False := by
    intro n
    induction n with
    | zero =>
      rintro i ⟨_, v, _, _, q⟩ h
      simp [reachesPair] at h
      have := staysSmall v q h
      omega
    | succ n ih =>
      intro i si h
      rw [reachesPair] at h
      split at h
      · rename_i hle
        obtain ⟨_, v, _, _, q⟩ := si
        have := staysSmall v q hle
        omega
      · obtain ⟨a, _, y, e, sy⟩ := nextSite ne si
        rw [deterministic e] at h
        exact ih y sy h
  exact Nat.le_of_not_lt fun lt => aux 80 x sx (threshold x lt)

private theorem ratio {w : Word} {x z : Nat} (ne : w ≠ []) (hz : 2 < z)
    (v : Word) (p : Chain (fun a i j => Bit a i j ∧ Site Bit w z i ∧ Site Bit w z j) v x z) :
    2^v.length * 33^ones v * z ≤ 100^ones v * x := by
  induction v generalizing x with
  | nil => change x = z at p; simp [ones, p]
  | cons a v ih =>
    obtain ⟨y, ⟨e, sx, _⟩, t⟩ := p
    have big := largeSite ne hz x sx
    have step : 2 * 33^(if a then 1 else 0) * y ≤ 100^(if a then 1 else 0) * x := by
      cases a <;> simp [Bit] at e ⊢ <;> omega
    rw [List.length_cons, ones, Nat.pow_succ', Nat.pow_add, Nat.pow_add]
    calc
      _ = (2 * 33^(if a then 1 else 0)) * (2^v.length * 33^ones v * z) := by ac_rfl
      _ ≤ (2 * 33^(if a then 1 else 0)) * (100^ones v * y) :=
        Nat.mul_le_mul_left _ (ih t)
      _ = 100^ones v * (2 * 33^(if a then 1 else 0) * y) := by ac_rfl
      _ ≤ 100^ones v * (100^(if a then 1 else 0) * x) := Nat.mul_le_mul_left _ step
      _ = _ := by ac_rfl

private theorem slope_arith {L O : Nat} (ho : 0 < O) (h : 2^L * 33^O ≤ 100^O) :
    5*L < 8*O := by
  have h5 := Nat.pow_le_pow_left h 5
  have sep := Nat.pow_lt_pow_left (show 100^5 < 2^8 * 33^5 by decide) (Nat.ne_of_gt ho)
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm L, ← Nat.pow_mul, Nat.mul_comm O,
      ← Nat.pow_mul, Nat.mul_comm O] at h5
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at sep
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h5 sep))

private theorem alternating (w : Word) (x : Nat) (hx : x ≤ 2) (p : Chain Bit w x x) :
    (x = 0 → ones w = 0) ∧
    (x = 1 → w = repWord [true,false] (ones w)) ∧
    (x = 2 → w = repWord [false,true] (ones w)) := by
  cases w with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | cons a w =>
    obtain ⟨y, e, t⟩ := p
    constructor
    · intro h
      have eq : a = false ∧ y = 0 := by cases a <;> simp [Bit] at e ⊢ <;> omega
      obtain ⟨rfl, rfl⟩ := eq
      subst x
      simpa [ones] using (alternating w 0 (by decide) t).1 rfl
    · cases w with
      | nil =>
        change y = x at t
        cases a <;> simp [Bit] at e <;> constructor <;> intro <;> exfalso <;> omega
      | cons b w =>
        obtain ⟨v, f, u⟩ := t
        have pair (h : 0 < x) : v = x ∧ ((x = 1 ∧ a = true ∧ b = false) ∨
            (x = 2 ∧ a = false ∧ b = true)) := by
          cases a <;> cases b <;> simp [Bit] at e f ⊢ <;> omega
        constructor
        · intro h
          obtain ⟨rfl, q⟩ := pair (by omega)
          obtain ⟨_, rfl, rfl⟩ := q.resolve_right (by omega)
          have ih := (alternating w v (by omega) u).2.1 h
          rw [show ones (true :: false :: w) = ones w + 1 by simp [ones, Nat.add_comm],
              repWord]
          exact congrArg (fun r => true :: false :: r) ih
        · intro h
          obtain ⟨rfl, q⟩ := pair (by omega)
          obtain ⟨_, rfl, rfl⟩ := q.resolve_left (by omega)
          have ih := (alternating w v (by omega) u).2.2 h
          rw [show ones (false :: true :: w) = ones w + 1 by simp [ones, Nat.add_comm],
              repWord]
          exact congrArg (fun r => false :: true :: r) ih
termination_by w.length

private theorem repLength (u : Word) (n : Nat) : (repWord u n).length = u.length * n := by
  induction n with
  | zero => simp [repWord]
  | succ n ih => simp [repWord, ih, Nat.mul_succ, Nat.add_comm]

-- The local contraction test bounds only the exponent of a single block.
-- The number of blocks, their order, and the boundary values stay arbitrary.
private theorem noTail (e : Word) (n : Nat)
    (h : twos (repWord [true,true,false] n ++ e) ≤
      threes (repWord [true,true,false] n ++ e)) (k : Nat) (le : n ≤ k) :
    twos (repWord [true,true,false] k ++ e) ≤
      threes (repWord [true,true,false] k ++ e) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction r with
  | zero => exact h
  | succ k ih =>
    rw [Nat.add_succ]
    rw [repWord, List.append_assoc, two_cat, threes_append]
    exact Nat.mul_le_mul (by decide) ih

private theorem starts (w : Word) (g : Grouped w) {x y : Nat} (a : Affine w x y) (odd : y % 2 = 1) :
    (x % 8 = 5 → 8*y = 3*x+1) ∧ (x < y → x % 8 = 3) := by
  obtain ⟨k, e, he, rfl, _⟩ := g
  cases k with
  | zero =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · change 4*y = 3*x+1 at a
      -- At residue 5 the output of 10 would be even.
      omega
    · change 8*y = 3*x+1 at a
      omega
    · change 16*y = 9*x+5 at a
      omega
  | succ k =>
    rw [repWord, List.append_assoc] at a
    obtain ⟨v, p, _⟩ := cutAffine _ _ a
    change 8*v = 9*x+5 at p
    omega

private theorem oddStart {w : Word} (g : Grouped w) {x y : Nat} (a : Affine w x y) :
    x % 2 = 1 := by
  obtain ⟨k, e, he, rfl, _⟩ := g
  have p : ∃ t, repWord [true,true,false] k ++ e = true :: t := by
    cases k with
    | zero =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    | succ k => exact ⟨_, rfl⟩
  obtain ⟨t, eq⟩ := p
  rw [eq] at a
  obtain ⟨v, h, _⟩ := bitChain _ a
  change 2*v = 3*x+1 at h
  omega

-- A finite local calculation after the monotone bound. These are linear
-- implications for every natural input and output, including fixed points.
private theorem checkedBlock {w : Word} {x y : Nat} (lt : threes w < twos w)
    (a : Affine w x y)
    (cert : B w < 4 * twos w ∧ (w = [true,false] ∨ B w % (twos w - threes w) ≠ 0)) :
    y < x + 4 ∧ (x = y → w = [true,false]) := by
  unfold Affine at a
  have le := Nat.mul_le_mul_right x (Nat.le_of_lt lt)
  constructor
  · suffices h : twos w * y < twos w * (x+4) from Nat.lt_of_mul_lt_mul_left h
    rw [a, Nat.mul_add, Nat.mul_comm _ 4]
    exact Nat.add_lt_add_of_le_of_lt le cert.1
  · rintro rfl
    apply cert.2.resolve_right
    intro ne
    apply ne
    apply Nat.mod_eq_zero_of_dvd
    exact ⟨x, by rw [Nat.sub_mul]; omega⟩

set_option maxHeartbeats 800000 in
private theorem localBound {w : Word} (g : Grouped w) {x y : Nat} (a : Affine w x y) :
    y < x + 4 ∧ (x = y → w = [true,false]) := by
  obtain ⟨k, e, he, rfl, lt⟩ := g
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · have cap : k < 3 := Nat.lt_of_not_le fun h =>
      Nat.not_le_of_lt lt (noTail _ 3 (by decide) k h)
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;>
      exact checkedBlock lt a (by decide +kernel)
  · have cap : k < 9 := Nat.lt_of_not_le fun h =>
      Nat.not_le_of_lt lt (noTail _ 9 (by decide) k h)
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact checkedBlock lt a (by decide +kernel)
  · have cap : k < 5 := Nat.lt_of_not_le fun h =>
      Nat.not_le_of_lt lt (noTail _ 5 (by decide) k h)
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      exact checkedBlock lt a (by decide +kernel)

private theorem blockChain {x z : Nat} (ws : List Word) (p : Affine ws.flatten x z) :
    Chain Affine ws x z := by
  induction ws generalizing x with
  | nil =>
    change 1*z = 1*x+0 at p
    change x = z
    omega
  | cons w ws ih =>
    rw [List.flatten_cons] at p
    obtain ⟨y, e, t⟩ := cutAffine _ _ p
    exact ⟨y, e, ih t⟩

private theorem contracts (ws : List Word) (h : ∀ w ∈ ws, Grouped w) :
    threes ws.flatten ≤ twos ws.flatten ∧ (ws ≠ [] → threes ws.flatten < twos ws.flatten) := by
  induction ws with
  | nil => exact ⟨Nat.le_refl 1, fun ne => False.elim (ne rfl)⟩
  | cons w ws ih =>
    obtain ⟨_, _, _, _, lt⟩ := h w (by simp)
    have le := (ih (fun v hv => h v (List.mem_cons_of_mem _ hv))).1
    rw [List.flatten_cons, two_cat, threes_append]
    have pos : 0 < twos ws.flatten := Nat.pow_pos (by decide)
    have b := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (threes w) le)
      (Nat.mul_lt_mul_of_pos_right lt pos)
    exact ⟨Nat.le_of_lt b, fun _ => b⟩

-- Finite sums over positions. Keeping the range explicit also covers n = 0.
private def total (n : Nat) (f : Nat → Nat) := ((List.range n).map f).sum

private theorem total_succ (n : Nat) (f : Nat → Nat) :
    total (n+1) f = total n f + f n := by simp [total, List.range_succ]

private theorem total_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    total n f = total n g :=
  congrArg List.sum (List.map_congr_left (fun i hi => h i (List.mem_range.mp hi)))

private theorem total_add (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total_succ, ih, total_succ n f, total_succ n g]; omega

private theorem scale (n a : Nat) (f : Nat → Nat) :
    a * total n f = total n (fun i => a * f i) := by
  induction n with
  | zero => exact Nat.mul_zero _
  | succ n ih => rw [total_succ, Nat.mul_add, ih, total_succ]

private theorem zeroTotal (n : Nat) : total n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total_succ, ih]

private theorem exchange (m n : Nat) (f : Nat → Nat → Nat) :
    total m (fun j => total n (f j)) = total n (fun i => total m (fun j => f j i)) := by
  induction m with
  | zero => exact (zeroTotal n).symm
  | succ m ih =>
    rw [total_succ, ih, ← total_add]
    exact total_congr (fun i _ => (total_succ m (fun j => f j i)).symm)

private theorem selectTotal (k r : Nat) (hr : r < k) (f : Nat → Nat) :
    total k (fun j => if r = j then f j else 0) = f r := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [total_succ]
    by_cases h : r = k
    · subst r
      have e : total k (fun j => if k = j then f j else 0) = total k (fun _ => 0) :=
        total_congr fun i hi => ite_eq_right (by omega)
      rw [e, zeroTotal, ite_eq_left rfl, Nat.zero_add]
    · rw [ih (by omega), ite_eq_right h, Nat.add_zero]

private def weight (P Q n i : Nat) := P^i * Q^(n-1-i)

private theorem expansion (P Q : Nat) (bs : List Nat) :
    numerator P Q bs = total bs.length (fun i => weight P Q bs.length i * bs[i]?.getD 0) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [numerator, ih, scale, List.length_cons]
    unfold total
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    congr 1
    · simp [weight, Nat.mul_comm]
    · apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, List.getElem?_cons_succ, weight, Nat.pow_succ',
        Nat.succ_sub_one, Nat.mul_assoc, show bs.length - 1 - i = bs.length - (i+1) by omega]

private theorem folded (P Q k : Nat) (bs : List Nat) (hk : 0 < k) :
    numerator P Q (foldDigits bs k) =
      total bs.length (fun i => weight P Q k (i%k) * bs[i]?.getD 0) := by
  let a := fun j i => if i % k = j then bs[i]?.getD 0 else 0
  have len : (foldDigits bs k).length = k := by simp [foldDigits]
  rw [expansion, len]
  calc
    _ = total k (fun j => total bs.length (fun i => weight P Q k j * a j i)) := by
      apply total_congr
      intro j hj
      rw [← scale, foldDigits, List.getElem?_map, List.getElem?_range hj]
      rfl
    _ = total bs.length (fun i => total k (fun j => weight P Q k j * a j i)) :=
      exchange k bs.length (fun j i => weight P Q k j * a j i)
    _ = _ := by
      apply total_congr
      intro i _
      rw [← selectTotal k (i%k) (Nat.mod_lt i hk) (fun j => weight P Q k j * bs[i]?.getD 0)]
      apply total_congr
      intro j _
      unfold a
      split <;> simp

private theorem difference (P Q n : Nat) :
    P^n - Q^n = (P-Q)*geom P Q n := by
  have := telescope P Q n
  rw [Nat.sub_mul]; omega

private theorem geom_dvd {P Q k n : Nat} (lt : Q < P) (hd : k ∣ n) :
    geom P Q k ∣ geom P Q n := by
  obtain ⟨r, rfl⟩ := hd
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.sub_pos_of_lt lt)
  rw [← difference _ _ _, ← difference _ _ _,
    Nat.pow_mul, Nat.pow_mul, difference _ _ r]
  exact Nat.dvd_mul_right _ _

private theorem liftSum {n m : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → ∃ r, f i = g i + m*r) :
    ∃ r, total n f = total n g + m*r := by
  induction n with
  | zero => exact ⟨0, by simp [total]⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨b, hb⟩ := h n (by omega)
    exact ⟨a+b, by rw [total_succ, total_succ, ha, hb, Nat.mul_add]; omega⟩

private theorem liftWeight {P Q k n i : Nat} (lt : Q < P) (hk : 0 < k)
    (kn : k ≤ n) (hi : i < n) (b : Nat) :
    ∃ r, weight P Q n i * b = Q^(n-k) * (weight P Q k (i%k) * b) + geom P Q k * r := by
  let t := k * (i/k)
  have it : i%k + t = i := Nat.mod_add_div i k
  have rem := Nat.mod_lt i hk
  have dv : geom P Q k ∣ P^t - Q^t := by
    rw [difference _ _ _]
    exact Nat.dvd_mul_left_of_dvd (geom_dvd lt (show k ∣ t from ⟨i/k, rfl⟩)) _
  obtain ⟨a, ha⟩ := dv
  have eq : P^t = Q^t + geom P Q k * a := by
    have := Nat.pow_le_pow_left (Nat.le_of_lt lt) t
    omega
  have exp : t + (n-1-i) = (n-k) + (k-1-i%k) := by omega
  refine ⟨P^(i%k) * a * Q^(n-1-i) * b, ?_⟩
  unfold weight
  rw [show P^i = P^(i%k) * (Q^t + geom P Q k * a) by rw [← eq, ← Nat.pow_add, it],
    Nat.mul_add, Nat.add_mul, Nat.add_mul]
  congr 1
  · have e := congrArg (fun j => Q^j) exp
    simp only [Nat.pow_add] at e
    calc
      _ = P^(i%k) * (Q^t * Q^(n-1-i)) * b := by ac_rfl
      _ = _ := by rw [e]; ac_rfl
  · ac_rfl

private theorem unitGcd {a m : Nat} (cop : Nat.Coprime a m) (v : Nat) :
    Nat.gcd m (a*v) = Nat.gcd m v := by
  rw [Nat.gcd_comm, cop.gcd_mul_left_cancel, Nat.gcd_comm]

private theorem zeros (g : Nat) :
    threes (List.replicate g false) = 1 ∧ B (List.replicate g false) = 0 := by
  induction g with
  | zero => exact ⟨rfl, rfl⟩
  | succ g ih => simp [List.replicate_succ, threes, B, ih]

private theorem gapStep (g : Nat) (gs : List Nat) :
    twos (gapsWord (g :: gs)) = 2^(g+1) * twos (gapsWord gs) ∧
    threes (gapsWord (g :: gs)) = 3 * threes (gapsWord gs) ∧
    B (gapsWord (g :: gs)) = threes (gapsWord gs) + 2^(g+1) * B (gapsWord gs) := by
  have e : gapsWord (g :: gs) = tile g ++ gapsWord gs := rfl
  rw [e, two_cat, threes_append, B_append]
  have p : twos (tile g) = 2^(g+1) := by simp [twos, tile]
  rw [p]
  simp [tile, threes, B, zeros]

private def linear := moment (fun g => 2^g - 1)

private theorem linearRow (gs : List Nat) :
    threes (gapsWord gs) = 3^gs.length ∧
    2*linear gs + threes (gapsWord gs) = B (gapsWord gs) + twos (gapsWord gs) := by
  induction gs with
  | nil => exact ⟨rfl, rfl⟩
  | cons g gs ih =>
    obtain ⟨p,q,b⟩ := gapStep g gs
    rw [p, q, b, List.length_cons, ih.1]
    refine ⟨Nat.pow_succ'.symm, ?_⟩
    have f : 2*(2^g-1) + 3 = 1 + 2^(g+1) := by
      have := Nat.pow_pos (n := g) (by decide : 0 < 2)
      rw [Nat.pow_succ]; omega
    have e := congrArg (fun a => a * 3^gs.length) f
    have t := congrArg (fun a => 2^(g+1) * a) ih.2
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at e
    simp only [Nat.mul_add, ih.1, Nat.mul_left_comm (2^(g+1)) 2] at t
    rw [show linear (g :: gs) = (2^g-1)*3^gs.length + 2^(g+1)*linear gs from rfl,
      Nat.mul_add]
    omega

private theorem quadRow (gs : List Nat) (r s : Nat) (hr : 0 < r) (hs : r < s)
    (mem : ∀ g ∈ gs, g = 0 ∨ g = r ∨ g = s) :
    quad gs = (2^r-1)*linear gs + ((2^s-1)*((2^s-1)-(2^r-1)))*topWeight s gs := by
  induction gs with
  | nil => simp [quad, linear, topWeight, moment]
  | cons g gs ih =>
    have step : (2^g-1)^2 = (2^r-1)*(2^g-1) +
        ((2^s-1)*((2^s-1)-(2^r-1)))*(if g = s then 1 else 0) := by
      rcases mem g (by simp) with h | h | h
      · subst g; simp [show 0 ≠ s by omega]
      · subst g; simp [show r ≠ s by omega, Nat.pow_two]
      · subst g
        have le : 2^r-1 ≤ 2^s-1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right
          (by decide : 0 < 2) (Nat.le_of_lt hs)) 1
        rw [ite_eq_left rfl, Nat.mul_one, Nat.mul_comm (2^r-1), ← Nat.mul_add,
          Nat.add_sub_of_le le, Nat.pow_two]
    have tail := ih (fun a ha => mem a (List.mem_cons_of_mem _ ha))
    unfold quad linear topWeight at *
    simp only [moment, step, tail]
    simp only [Nat.add_mul, Nat.mul_add]
    ac_rfl

private def gap (a b : Nat) := (a-b)+(b-a)

private theorem gapGcd {m b : Nat} (a : Nat) (dvd : m ∣ b) :
    Nat.gcd m (gap a b) = Nat.gcd m a := by
  obtain ⟨r, rfl⟩ := dvd
  unfold gap
  by_cases le : m*r ≤ a
  · rw [Nat.sub_eq_zero_of_le le, Nat.add_zero, Nat.gcd_sub_mul_left_right le]
  · have ge : a ≤ m*r := by omega
    rw [Nat.sub_eq_zero_of_le ge, Nat.zero_add, Nat.gcd_mul_left_sub_right ge]

private theorem signedGcd {a b c p q m h : Nat} (eq : a + h*q = b + h*p + c)
    (mag : gap p q = m) : Nat.gcd m (gap a b) = Nat.gcd m c := by
  unfold gap at mag
  by_cases le : q ≤ p
  · have e : p = m+q := by omega
    rw [e, Nat.mul_add] at eq
    have g : gap a b = c + h*m := by unfold gap; omega
    rw [g, Nat.gcd_add_mul_right_right]
  · have e : q = m+p := by omega
    rw [e, Nat.mul_add] at eq
    have g : gap a b = gap c (h*m) := by unfold gap; omega
    rw [g]
    exact gapGcd c (Nat.dvd_mul_left _ _)

private theorem gapUnits {p q : Nat} (cp : Nat.Coprime p q) :
    Nat.Coprime p (gap p q) ∧ Nat.Coprime q (gap p q) := by
  have e : gap p q = gap q p := Nat.add_comm _ _
  constructor
  · unfold Nat.Coprime; rw [e, gapGcd _ (Nat.dvd_refl _)]; exact cp
  · unfold Nat.Coprime; rw [gapGcd _ (Nat.dvd_refl _)]; exact cp.symm

-- Frozen targets
theorem slope_ceiling :
  ∀ w : Word, 0 < ones w → threes w < twos w →
    (twos w - threes w ∣ B w) →
    5 * w.length < 8 * ones w ∨
      w = repWord [true,false] (ones w) ∨ w = repWord [false,true] (ones w) := by
  intro w ho lt hd
  obtain ⟨z, h⟩ := closure lt hd
  have p := bitChain w h
  by_cases small : z ≤ 2
  · obtain ⟨a,b,c⟩ := alternating w z small p
    have nz : z ≠ 0 := fun e => (Nat.ne_of_gt ho) (a e)
    exact Or.inr (if e : z = 1 then Or.inl (b e) else Or.inr (c (by omega)))
  have ne : w ≠ [] := by intro eq; subst w; simp [ones] at ho
  have bound := ratio ne (show 2 < z by omega) w (mark w z z p [] [] (by simp) rfl rfl)
  exact Or.inl (slope_arith ho (Nat.le_of_mul_le_mul_right bound (by omega)))

theorem no_eight_five :
  ∀ ws : List Word, ws ≠ [] → (∀ w ∈ ws, w.length = 8 ∧ ones w = 5) →
    Cuts ws.flatten := by
  intro ws ne all u v eq hd
  have totals : ws.flatten.length = 8*ws.length ∧ ones ws.flatten = 5*ws.length := by
    clear ne eq
    induction ws with
    | nil => simp [ones]
    | cons w ws ih =>
      obtain ⟨a,b⟩ := all w (by simp)
      obtain ⟨l,o⟩ := ih (fun t ht => all t (List.mem_cons_of_mem _ ht))
      rw [List.flatten_cons, List.length_append, ones_cat, List.length_cons]
      omega
  rw [eq, List.length_append, ones_cat] at totals
  have l : (v ++ u).length = 8*ws.length := by rw [List.length_append]; omega
  have o : ones (v ++ u) = 5*ws.length := by rw [ones_cat]; omega
  have pos : 0 < ws.length := by cases ws with | nil => contradiction | cons => exact Nat.succ_pos _
  have lt : threes (v ++ u) < twos (v ++ u) := by
    rw [three_pow, twos, o, l, Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (Nat.ne_of_gt pos)
  rcases slope_ceiling _ (by rw [o]; omega) lt hd with bad | e | e
  · omega
  · have h := congrArg List.length e; rw [repLength] at h; simp only [List.length_cons,
      List.length_nil] at h; omega
  · have h := congrArg List.length e; rw [repLength] at h; simp only [List.length_cons,
      List.length_nil] at h; omega

theorem coupled_minimum :
  ∀ (P Q : Nat) (bs : List Nat), 0 < Q → Q < P → Nat.Coprime P Q →
    Mixed bs → (geom P Q bs.length ∣ numerator P Q bs) →
    ∃ x ∈ bs, ∃ y ∈ bs, ∃ c t s : Nat, 0 < t ∧ 0 < s ∧
      x = c + P*t ∧ c = y + Q*s ∧
      ((P^bs.length - Q^bs.length ∣ numerator P Q bs) → P-Q ∣ c) := by
  intro P Q bs hq lt hc mix hd
  obtain ⟨z, hz⟩ := hd
  have ht := telescope P Q bs.length
  have le := Nat.mul_le_mul_right (geom P Q bs.length) (Nat.le_of_lt lt)
  have walk : Chain (Step P Q) bs z z := by
    apply walk_of_eq hq lt hc
    rw [hz, ← Nat.mul_assoc, ← Nat.add_mul, Nat.sub_mul]
    exact congrArg (· * z) (by omega)
  obtain ⟨m, hm, least⟩ := leastSite walk
  obtain ⟨v, mem, path⟩ := around hm
  obtain ⟨f, g⟩ := excursion m v path
  have nonflat : ¬ ((∀ a ∈ v, Step P Q a m m ∧ Site (Step P Q) bs z m ∧
      Site (Step P Q) bs z m) ∧ m = m) := by
    intro flat
    have eq : ∀ a ∈ bs, a = m := by
      intro a ha
      rcases (flat.1 a ((mem a).mpr ha)).1 with h | ⟨k, hk, e, l⟩ | ⟨k, hk, e, l⟩
      · exact h.1.symm
      · have := Nat.mul_lt_mul_of_pos_right lt hk; omega
      · have := Nat.mul_lt_mul_of_pos_right lt hk; omega
    obtain ⟨a, ha, b, hb, ne⟩ := mix
    exact ne ((eq a ha).trans (eq b hb).symm)
  obtain ⟨a, ha, i, ⟨ea, _, si⟩, ni⟩ := (f rfl).resolve_left nonflat
  obtain ⟨b, hb, j, ⟨eb, sj, _⟩, nj⟩ := (g rfl).resolve_left nonflat
  have li := least i si
  have lj := least j sj
  obtain ⟨t, ht', et, _⟩ : ∃ t, 0 < t ∧ a = m + P*t ∧ a = i + Q*t := by
    rcases ea with e | ⟨k, hk, e, l⟩ | h
    · omega
    · have := Nat.mul_lt_mul_of_pos_right lt hk; omega
    · exact h
  obtain ⟨s, hs, _, es⟩ : ∃ s, 0 < s ∧ j = b + P*s ∧ m = b + Q*s := by
    rcases eb with e | h | ⟨k, hk, e, l⟩
    · omega
    · exact h
    · have := Nat.mul_lt_mul_of_pos_right lt hk; omega
  refine ⟨a, (mem a).mp ha, b, (mem b).mp hb, m, t, s, ht', hs, et, es, ?_⟩
  rintro ⟨r, hr⟩
  obtain ⟨u, _, _, p, _⟩ := hm
  apply residue lt u p
  have pos : 0 < geom P Q bs.length := by
    cases bs with
    | nil => simp [Mixed] at mix
    | cons a bs =>
      rw [List.length_cons, geom]
      exact Nat.add_pos_left (Nat.pow_pos hq) _
  have eq : P^bs.length - Q^bs.length = geom P Q bs.length * (P-Q) := by
    rw [Nat.mul_comm, Nat.sub_mul]; omega
  rw [hz, eq, Nat.mul_assoc] at hr
  exact ⟨r, Nat.eq_of_mul_eq_mul_left pos hr⟩

theorem fold_geom :
  ∀ (P Q k : Nat) (bs : List Nat), 0 < Q → Q < P → Nat.Coprime P Q →
    2 ≤ k → k ∣ bs.length →
    (geom P Q k ∣ geom P Q bs.length) ∧
    Nat.gcd (geom P Q k) (numerator P Q bs) =
      Nat.gcd (geom P Q k) (numerator P Q (foldDigits bs k)) := by
  intro P Q k bs _ lt cop hk hd
  refine ⟨geom_dvd lt hd, ?_⟩
  by_cases nil : bs = []
  · subst bs
    rw [folded _ _ _ _ (by omega)]
    rfl
  have pos : 0 < bs.length := by cases bs with | nil => contradiction | cons => exact Nat.succ_pos _
  have kn := Nat.le_of_dvd pos hd
  have cp : Nat.Coprime (Q^k) (P^k-Q^k) := by
    unfold Nat.Coprime
    rw [Nat.gcd_sub_self_right (Nat.pow_le_pow_left (Nat.le_of_lt lt) k)]
    exact (cop.symm.pow_left k).pow_right k
  have cq : Nat.Coprime Q (geom P Q k) := by
    rw [difference _ _ _] at cp
    exact Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_left _ _)
      (Nat.Coprime.coprime_dvd_left (by simpa using Nat.pow_dvd_pow Q (show 1 ≤ k by omega)) cp)
  rw [expansion, folded _ _ _ _ (by omega)]
  conv => rhs; rw [← unitGcd (cq.pow_left (bs.length-k)), scale]
  suffices ∀ (f g : Nat → Nat), (∀ i, i < bs.length → ∃ r, f i = g i + geom P Q k*r) →
      Nat.gcd (geom P Q k) (total bs.length f) = Nat.gcd (geom P Q k) (total bs.length g) by
    apply this
    exact fun i hi => liftWeight lt (by omega) kn hi _
  intro f g h
  obtain ⟨r, hr⟩ := liftSum h
  rw [hr, Nat.gcd_add_mul_left_right]

theorem no_contracting_macros :
  ∀ ws : List Word, (∀ w ∈ ws, Grouped w) →
    (∃ w ∈ ws, w ≠ [true,false]) → Cuts ws.flatten := by
  rintro ws all ⟨w, hw, diff⟩ u v eq hd
  have ne : ws ≠ [] := by intro h; rw [h] at hw; contradiction
  have lt := (contracts ws all).2 ne
  rw [eq, threes_append, two_cat, Nat.mul_comm (threes u), Nat.mul_comm (twos u),
    ← threes_append, ← two_cat] at lt
  obtain ⟨z, p⟩ := closure lt hd
  obtain ⟨x, pv, pu⟩ := cutAffine v u p
  have loop := blockChain ws (x := x) (z := x) (by rw [eq]; exact composeAffine pu pv)
  obtain ⟨m, sm, least⟩ := leastSite loop
  obtain ⟨vs, mem, chain⟩ := around sm
  have odd : ∀ i, Site Affine ws x i → i % 2 = 1 := by
    intro i si
    obtain ⟨a, ha, _, e, _⟩ := nextSite ne si
    exact oddStart (all a ha) e
  rcases (excursion m vs chain).1 rfl with ⟨flat, _⟩ | ⟨a, ha, y, ⟨e, _, sy⟩, ny⟩
  · exact diff ((localBound (all w hw) (flat w ((mem w).mpr hw)).1).2 rfl)
  · have ga := all a ((mem a).mp ha)
    have low := least y sy
    have rise := (starts a ga e (odd y sy)).2 (by omega)
    have cap := (localBound ga e).1
    have om := odd m sm
    have oy := odd y sy
    obtain ⟨b, hb, t, f, st⟩ := nextSite ne sy
    have drop := (starts b (all b hb) f (odd t st)).1 (by omega)
    have low' := least t st
    omega

theorem periodic_top_gcd :
  ∀ (gs : List Nat) (r s i j G d : Nat),
    0 < r → r < s → (∀ g ∈ gs, g = 0 ∨ g = r ∨ g = s) →
    0 < G → 0 < d → absGap (gapsWord gs) = G*d →
    topWeight s gs = 2^i * 3^j * G →
    let h := 2^r - 1
    let u := 2^s - 1
    let b := B (gapsWord gs)
    let m := G*d
    let z := (2*quad gs - h*b) + (h*b - 2*quad gs)
    Nat.gcd m z = G * Nat.gcd d (u*(u-h)) ∧
      ((m ∣ b) → Nat.gcd m (quad gs) = G * Nat.gcd d (u*(u-h))) := by
  intro gs r s i j G d hr hs mem hg hd mag top h u b m z
  have ne : gs ≠ [] := by
    intro eq
    subst gs
    have pos := Nat.mul_pos hg hd
    change 0 = G*d at mag
    omega
  have len : 1 ≤ (gapsWord gs).length ∧ 1 ≤ gs.length := by
    cases gs with
    | nil => contradiction
    | cons g gs =>
      change 1 ≤ (tile g ++ gapsWord gs).length ∧ 1 ≤ (g :: gs).length
      simp [tile]
  have pow := (linearRow gs).1
  have cop : Nat.Coprime (twos (gapsWord gs)) (threes (gapsWord gs)) := by
    rw [twos, pow]
    exact ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  change gap (twos (gapsWord gs)) (threes (gapsWord gs)) = m at mag
  have units := gapUnits cop
  rw [mag, twos, pow] at units
  have c2 : Nat.Coprime 2 m := Nat.Coprime.coprime_dvd_left
    (by simpa using Nat.pow_dvd_pow 2 len.1) units.1
  have c3 : Nat.Coprime 3 m := Nat.Coprime.coprime_dvd_left
    (by simpa using Nat.pow_dvd_pow 3 len.2) units.2
  let K := u * (u-h)
  have lin := (linearRow gs).2
  have qu : quad gs = h*linear gs + K*topWeight s gs := quadRow gs r s hr hs mem
  have eq : 2*quad gs + h*threes (gapsWord gs) =
      h*b + h*twos (gapsWord gs) + 2*(K*topWeight s gs) := by
    rw [qu, Nat.mul_add, Nat.mul_left_comm 2 h, Nat.add_right_comm,
      ← Nat.mul_add, lin, Nat.mul_add]
  have result : Nat.gcd m z = G * Nat.gcd d K := by
    change Nat.gcd m (gap (2*quad gs) (h*b)) = _
    rw [signedGcd eq mag, unitGcd c2, top,
      show K*(2^i*3^j*G) = 2^i*3^j*(G*K) by ac_rfl,
      unitGcd ((c2.pow_left i).mul_left (c3.pow_left j))]
    exact Nat.gcd_mul_left G d K
  refine ⟨result, ?_⟩
  intro mb
  change Nat.gcd m (gap (2*quad gs) (h*b)) = _ at result
  rw [gapGcd _ (Nat.dvd_mul_left_of_dvd mb h), unitGcd c2] at result
  exact result

end Ret3V2Struct
