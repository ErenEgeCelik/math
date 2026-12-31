import Std

/- Frozen standalone snapshot for Campaign #12 (collatz_gt_coalesce_offset).
   Core Syracuse, Lock, Cert, Orbit, InfiniteRide definitions copied verbatim
   from collatz_growing_trains_v2/Challenge.lean. -/
namespace GtCoalesceOffset

/-! ## Finite Syracuse runs -/

def betaW : List Nat → Nat
  | [] => 0
  | e :: w => e + betaW w

def rW : List Nat → Nat
  | [] => 0
  | e :: w => 3 ^ w.length + 2 ^ e * rW w

def OddN (x : Nat) := x % 2 = 1

def syrStep (x e z : Nat) : Prop :=
  OddN x ∧ 0 < e ∧ OddN z ∧ 3 * x + 1 = 2 ^ e * z

def Run (x : Nat) : List Nat → Nat → Prop
  | [], z => x = z ∧ OddN x
  | e :: w, z => ∃ u, syrStep x e u ∧ Run u w z

def Lock (p c x y : Nat) := c * (y + 1) = p * (x + 1)

private theorem oddEnds {x X : Nat} {h : List Nat} (r : Run x h X) : OddN x ∧ OddN X := by
  induction h generalizing x with
  | nil => obtain ⟨rfl,o⟩ := r; exact ⟨o,o⟩
  | cons e h ih => obtain ⟨u,s,t⟩ := r; exact ⟨s.1,(ih t).2⟩

private theorem wordEq {x z : Nat} {w : List Nat} (h : Run x w z) :
    3 ^ w.length * x + rW w = 2 ^ betaW w * z := by
  induction w generalizing x with
  | nil =>
    obtain ⟨rfl, _⟩ := h
    simp [rW, betaW]
  | cons e w ih =>
    obtain ⟨u, ⟨_, _, _, hu⟩, hw⟩ := h
    have ht := ih hw
    simp only [List.length_cons, Nat.pow_succ, rW, betaW, Nat.pow_add]
    calc
      _ = 3 ^ w.length * (3 * x + 1) + 2 ^ e * rW w := by grind
      _ = 2 ^ e * (3 ^ w.length * u + rW w) := by rw [hu]; grind
      _ = _ := by rw [ht]; grind

private theorem onesEq {x z m : Nat} (h : Run x (List.replicate m 1) z) :
    3 ^ m * (x + 1) = 2 ^ m * (z + 1) := by
  induction m generalizing x with
  | zero =>
    obtain ⟨rfl, _⟩ := h
    rfl
  | succ m ih =>
    rw [List.replicate_succ] at h
    obtain ⟨u, ⟨_, _, _, hu⟩, hw⟩ := h
    have hs : 3 * (x + 1) = 2 * (u + 1) := by omega
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, hs, Nat.mul_left_comm, ih hw]
    ac_rfl

private theorem onesDiv {x z m : Nat} (h : Run x (List.replicate m 1) z) :
    2 ^ (m + 1) ∣ x + 1 := by
  have hz := (oddEnds h).2
  have hc : Nat.Coprime 2 3 := by decide
  apply ((hc.pow_left (m + 1)).pow_right m).dvd_of_dvd_mul_left
  rw [onesEq h, Nat.pow_succ]
  exact Nat.mul_dvd_mul_left _ (show 2 ∣ z + 1 by unfold OddN at hz; omega)

private theorem weightBound {w : List Nat} (hw : ∀ e ∈ w, 0 < e) :
    3 ^ w.length ≤ 2 ^ betaW w + rW w := by
  induction w with
  | nil => simp [betaW, rW]
  | cons e w ih =>
    have he := hw e (by simp)
    have ht := ih (by intro f hf; exact hw f (by simp [hf]))
    have hb : 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) he
    have hmul := Nat.mul_le_mul hb ht
    simp only [List.length_cons, Nat.pow_succ, betaW, rW, Nat.pow_add]
    rw [Nat.add_left_comm, ← Nat.mul_add]
    omega

private theorem realize {x z : Nat} {w : List Nat} (hz : OddN z)
    (hw : ∀ e ∈ w, 0 < e) (h : 3 ^ w.length * x + rW w = 2 ^ betaW w * z) :
    Run x w z := by
  induction w generalizing x with
  | nil =>
    simp [rW, betaW] at h
    exact ⟨h, h.symm ▸ hz⟩
  | cons e w ih =>
    have he := hw e (by simp)
    simp only [List.length_cons, Nat.pow_succ, rW, betaW, Nat.pow_add] at h
    have eq : 3 ^ w.length * (3 * x + 1) + 2 ^ e * rW w = 2 ^ e * (2 ^ betaW w * z) := by
      rw [← Nat.mul_assoc (2 ^ e) (2 ^ betaW w), ← h]; grind
    have hc : Nat.Coprime 2 3 := by decide
    have hd : 2 ^ e ∣ 3 * x + 1 := by
      apply ((hc.pow_left e).pow_right w.length).dvd_of_dvd_mul_left
      apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right (2 ^ e) (rW w))).mpr
      rw [eq]
      exact Nat.dvd_mul_right _ _
    have h2 : 2 ∣ 3 * x + 1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 1 ≤ e from he)) hd
    obtain ⟨t, ht⟩ := h2
    have hx : OddN x := by unfold OddN; omega
    obtain ⟨u, hu⟩ := hd
    have hu' : 3 ^ w.length * u + rW w = 2 ^ betaW w * z := by
      apply Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 2) (n := e))
      rw [hu] at eq
      rw [← eq]; grind
    have rt := ih (by intro f hf; exact hw f (by simp [hf])) hu'
    have ho := (oddEnds rt).1
    exact ⟨u, ⟨hx, he, ho, hu⟩, rt⟩

private theorem onesWeight (m : Nat) :
    2 ^ betaW (List.replicate m 1) + rW (List.replicate m 1) = 3 ^ m ∧
    betaW (List.replicate m 1) = m := by
  induction m with
  | zero => decide
  | succ m ih =>
    obtain ⟨hw, hb⟩ := ih
    rw [hb] at hw
    rw [List.replicate_succ, betaW, rW, List.length_replicate, hb, Nat.add_comm 1 m,
        Nat.pow_succ, Nat.pow_succ]
    constructor <;> omega

private theorem common {m x t y v p c : Nat} (hc : 0 < c)
    (h : Run x (List.replicate m 1) t) (hy : Lock p c x y)
    (hv : Lock p c t v) (ho : OddN v) : Run y (List.replicate m 1) v := by
  unfold Lock at hy hv
  have eq : 3 ^ m * (y + 1) = 2 ^ m * (v + 1) := by
    apply Nat.mul_left_cancel hc
    calc
      _ = 3 ^ m * (c * (y + 1)) := by ac_rfl
      _ = p * (3 ^ m * (x + 1)) := by rw [hy]; ac_rfl
      _ = 2 ^ m * (p * (t + 1)) := by rw [onesEq h]; ac_rfl
      _ = _ := by rw [← hv]; ac_rfl
  apply realize ho
  · intro e he
    have h1 := (List.mem_replicate.mp he).2
    omega
  · obtain ⟨hw, hb⟩ := onesWeight m
    rw [List.length_replicate, hb]
    rw [hb] at hw
    rw [Nat.mul_add, Nat.mul_add (2 ^ m), Nat.mul_one, Nat.mul_one] at eq
    omega

private theorem start {p d k x : Nat} (hp : 0 < p) (hc : Nat.Coprime d 2)
    (hd : d ∣ x + 1) (h2 : 2 ^ (k + 1) ∣ x + 1) :
    ∃ y, OddN y ∧ 0 < y ∧ Lock p (d * 2 ^ k) x y := by
  obtain ⟨t, ht⟩ := (hc.pow_right (k + 1)).mul_dvd_of_dvd_of_dvd hd h2
  have ht0 : 0 < t := by
    cases t with
    | zero => rw [Nat.mul_zero] at ht; omega
    | succ t => exact Nat.succ_pos _
  have hp' := Nat.mul_pos hp ht0
  refine ⟨2 * (p * t) - 1, ?_, ?_, ?_⟩
  · unfold OddN; omega
  · omega
  · unfold Lock
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * (p * t)), ht, Nat.pow_succ]
    ac_rfl

/-! ## Affine certificates and two-state rides -/

def bal (w : List Nat) := 2 ^ betaW w + rW w - 3 ^ w.length

/-- The last two divisibilities are a sufficient reset condition on the host. -/
def Cert (p c d j : Nat) (h v : List Nat) : Prop :=
  0 < p ∧ 0 < c ∧ Nat.Coprime d 2 ∧ (∀ e ∈ v, 0 < e) ∧
  2 ^ betaW h + rW h = 3 ^ h.length + bal h ∧
  2 ^ betaW v + rW v = 3 ^ v.length + bal v ∧
  c * 3 ^ h.length * 2 ^ betaW v = (d * 2^j) * 3 ^ v.length * 2 ^ betaW h ∧
  c * 3 ^ h.length * bal v = p * 3 ^ v.length * bal h ∧
  d ∣ 3 ^ h.length ∧ d ∣ bal h

private theorem shiftedWord {x X : Nat} {h : List Nat} (run : Run x h X)
    (ok : 2 ^ betaW h + rW h = 3 ^ h.length + bal h) :
    3 ^ h.length * (x+1) + bal h = 2 ^ betaW h * (X+1) := by
  have he := wordEq run
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_add (2 ^ betaW h), Nat.mul_one]
  omega

theorem macroRelock {p c d j x y X : Nat} {h v : List Nat}
    (cert : Cert p c d j h v) (run : Run x h X) (lock : Lock p c x y)
    (supply : 2 ^ (j+1) ∣ X+1) :
    ∃ Y, OddN Y ∧ 0 < Y ∧ Lock p (d * 2^j) X Y ∧ Run y v Y := by
  obtain ⟨hp,hc,cop,pos,oh,ov,slope,intercept,divM,divD⟩ := cert
  have host := shiftedWord run oh
  have dx : d ∣ X+1 := by
    apply (cop.pow_right (betaW h)).dvd_of_dvd_mul_left
    rw [← host]
    exact Nat.dvd_add (Nat.dvd_trans divM (Nat.dvd_mul_right _ _)) divD
  obtain ⟨Y,oy,py,ly⟩ := start hp cop dx supply
  refine ⟨Y,oy,py,ly,realize oy pos ?_⟩
  unfold Lock at lock ly
  have eq : 3 ^ v.length * (y+1) + bal v = 2 ^ betaW v * (Y+1) := by
    apply Nat.mul_left_cancel (Nat.mul_pos hc (Nat.pow_pos (n := h.length) (by decide : 0 < 3)))
    calc
      _ = 3 ^ v.length * 3 ^ h.length * (c * (y+1)) + c * 3 ^ h.length * bal v := by
        rw [Nat.mul_add (c * 3 ^ h.length)]; ac_rfl
      _ = p * 3 ^ v.length * (3 ^ h.length * (x+1) + bal h) := by
        rw [lock, intercept, Nat.mul_add (p * 3 ^ v.length)]; ac_rfl
      _ = 3 ^ v.length * 2 ^ betaW h * (p * (X+1)) := by rw [host]; ac_rfl
      _ = (d * 2^j) * 3 ^ v.length * 2 ^ betaW h * (Y+1) := by rw [← ly]; ac_rfl
      _ = _ := by rw [← slope, Nat.mul_assoc (c * 3 ^ h.length)]
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_add (2 ^ betaW v), Nat.mul_one] at eq
  omega

def train (m : Nat) := List.replicate m 1

structure Orbit where
  x : Nat → Nat
  e : Nat → Nat
  B : Nat → Nat
  odd : ∀ i, x i % 2 = 1
  gap : ∀ i, 0 < e i
  step : ∀ i, 3 * x i + 1 = 2 ^ e i * x (i+1)
  base : B 0 = 0
  accum : ∀ i, B (i+1) = B i + e i

def top (X : Orbit) (i : Nat) := 2 ^ X.B i * (X.x i + 1)
def Hit (X : Orbit) (a b i : Nat) := a * 3^i < b * top X i
def Below (X : Orbit) (a b : Nat) := ∃ i, Hit X a b i
def BoundedScore (X : Orbit) := ∃ K : Nat, ∀ i, top X i ≤ K * 3^i

/-- Both clocks are cofinal. P and C include any prefix correction. -/
def Matched (X Y : Orbit) (P C i j : Nat) :=
  C * (top Y j * 3^i) = P * (top X i * 3^j)

def InfiniteRide (X Y : Orbit) (P C : Nat) :=
  ∀ n, ∃ i j, n ≤ i ∧ n ≤ j ∧ Matched X Y P C i j

/-! ## Frozen Round-3 Target Theorems (11 targets, pure core) -/

def TwoWord (n : Nat) : List Nat := List.replicate n 2

def HomEdge (p c p' c' : Nat) (h v : List Nat) : Prop :=
  c * p' * 3 ^ h.length * 2 ^ betaW v =
    c' * p * 3 ^ v.length * 2 ^ betaW h ∧
  c * 3 ^ h.length * bal v = p * 3 ^ v.length * bal h

inductive TwoChain (K : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop where
  | done {x y p c : Nat} :
      0 < p → 0 < c → Nat.Coprime p c →
      OddN x → OddN y → Lock p c x y →
      TwoChain K 0 x y p c 1 1
  | step {b n x y X Y p c p' c' M D : Nat} {v : List Nat} :
      0 < b → b ≤ K → 0 < p → 0 < c → Nat.Coprime p c →
      Lock p c x y → Run x (TwoWord b) X → Run y v Y →
      HomEdge p c p' c' (TwoWord b) v →
      TwoChain K n X Y p' c' M D →
      TwoChain K (b + n) x y p c (p * M) (c * D)

/-! ## Reduced departure denominators on a pure two word -/

private theorem twoData (b : Nat) :
    2 ^ betaW (TwoWord b) = 4^b ∧ rW (TwoWord b) + 3^b = 4^b := by
  induction b with
  | zero => decide
  | succ b ih =>
    obtain ⟨e, f⟩ := ih
    unfold TwoWord at *
    rw [List.replicate_succ, betaW, Nat.pow_add, e, rW, List.length_replicate,
        Nat.pow_succ 3, Nat.pow_succ 4]
    constructor <;> omega

private theorem twoBal (b : Nat) : bal (TwoWord b) = 2 * (4^b - 3^b) := by
  obtain ⟨e,f⟩ := twoData b
  rw [bal, e, show (TwoWord b).length = b by simp [TwoWord]]
  omega

private theorem runPos {x X : Nat} {w : List Nat} (r : Run x w X) :
    ∀ e ∈ w, 0 < e := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
    obtain ⟨u,s,t⟩ := r
    intro e he
    rcases List.mem_cons.mp he with rfl | mem
    · exact s.2.1
    · exact ih t e mem

private theorem evenBal {x X : Nat} {w : List Nat} (r : Run x w X) : 2 ∣ bal w := by
  have bound := weightBound (runPos r)
  have eq := shiftedWord r (by unfold bal; omega)
  obtain ⟨ox,oX⟩ := oddEnds r
  unfold OddN at ox oX
  apply (Nat.dvd_add_iff_right (Nat.dvd_mul_left_of_dvd
    (show 2 ∣ x+1 by omega) (3^w.length))).mpr
  rw [eq]
  exact Nat.dvd_mul_left_of_dvd (by omega) _

private theorem afterBlock {b x X : Nat} (hb : 0 < b) (r : Run x (TwoWord b) X) :
    ¬ 3 ∣ X+1 := by
  induction b generalizing x with
  | zero => omega
  | succ b ih =>
    rw [TwoWord, List.replicate_succ] at r
    obtain ⟨u,⟨_,_,_,s⟩,t⟩ := r
    by_cases h : b = 0
    · subst b
      obtain ⟨rfl,_⟩ := t
      omega
    · exact ih (by omega) t

private theorem oddCop {d : Nat} (h : d % 2 = 1) : Nat.Coprime d 2 := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, h]
  decide

/-- The lock removes 3. Cancelling the common 2 in the intercept then
    puts the entire reduced denominator into the odd difference of powers. -/
private theorem blockInfo {p c p' c' b x y Y : Nat} {v : List Nat}
    (hx : ¬ 3 ∣ x+1) (hb : 0 < b) (red : Nat.Coprime p c)
    (lock : Lock p c x y) (rv : Run y v Y) (edge : HomEdge p c p' c' (TwoWord b) v) :
    Nat.Coprime c 2 ∧ Nat.Coprime c 3 ∧ 4^b % c = 3^b % c := by
  have div : c ∣ x+1 := red.symm.dvd_of_dvd_mul_left (by
    rw [← show c * (y+1) = p * (x+1) from lock]
    exact Nat.dvd_mul_right _ _)
  have cop : Nat.Coprime c 3 := by
    apply Nat.Coprime.coprime_dvd_left div
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec]
    rcases (show (x+1)%3 = 1 ∨ (x+1)%3 = 2 by omega) with h | h <;> rw [h] <;> decide
  obtain ⟨t,et⟩ := evenBal rv
  have e := edge.2
  rw [et, twoBal, Nat.mul_left_comm _ 2 t, Nat.mul_left_comm _ 2 (4^b - 3^b)] at e
  have d : c ∣ 4^b - 3^b := by
    apply (red.symm.mul_right (cop.pow_right v.length)).dvd_of_dvd_mul_left
    rw [← Nat.mul_left_cancel (by decide : 0 < 2) e]
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right _ _) _
  have lb := Nat.pow_le_pow_left (by decide : 3 ≤ 4) b
  have f : 4^b % 2 = 0 := Nat.mod_eq_zero_of_dvd
    (Nat.dvd_trans (by decide : 2 ∣ 4^1) (Nat.pow_dvd_pow 4 hb))
  have g : 3^b % 2 = 1 := by rw [Nat.pow_mod]; simp
  refine ⟨Nat.Coprime.coprime_dvd_left d (oddCop (by omega)), cop, ?_⟩
  obtain ⟨q,hq⟩ := d
  rw [show 4^b = c*q + 3^b by omega, Nat.mul_add_mod]

private theorem departure {K n x y p c M D : Nat} (h : TwoChain K n x y p c M D)
    (hx : ¬ 3 ∣ x+1) (hn : 0 < n) :
    Nat.Coprime p c ∧ Nat.Coprime c 2 ∧ Nat.Coprime c 3 ∧
    ∃ b, 0 < b ∧ b ≤ K ∧ 4^b % c = 3^b % c := by
  cases h with
  | done => omega
  | step hb bk _ _ red lock _ rv edge _ =>
    obtain ⟨two,three,eq⟩ := blockInfo hx hb red lock rv edge
    exact ⟨red,two,three,_,hb,bk,eq⟩

private theorem slopeDiv {c p d q i j k l : Nat} (red : Nat.Coprime p c)
    (two : Nat.Coprime c 2) (three : Nat.Coprime c 3)
    (eq : c * q * 3^i * 2^j = d * p * 3^k * 2^l) : c ∣ d := by
  apply red.symm.dvd_of_dvd_mul_right
  apply (three.pow_right k).dvd_of_dvd_mul_right
  apply (two.pow_right l).dvd_of_dvd_mul_right
  rw [← eq]
  exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right _ _) _) _

/-- No restriction on the denominator of a terminal (unpaid) lock. -/
private theorem chainInfo {K n x y p c M D : Nat} (h : TwoChain K n x y p c M D)
    (hx : ¬ 3 ∣ x+1) :
    4^n % c = 3^n % c ∧ ((n = 0 ∨ c = 1) → D ≤ M) := by
  induction h with
  | done => exact ⟨rfl,fun _ => Nat.le_refl _⟩
  | @step b n x y X Y p c p' c' M D v hb _ hp _ red lock host rv edge rest ih =>
    obtain ⟨two,three,eq⟩ := blockInfo hx hb red lock rv edge
    have hX := afterBlock hb host
    obtain ⟨endEq,paid⟩ := ih hX
    have same : n = 0 ∨ c = c' := by
      by_cases hn : n = 0
      · exact .inl hn
      obtain ⟨red',two',three',_⟩ := departure rest hX (Nat.pos_of_ne_zero hn)
      exact .inr (Nat.dvd_antisymm (slopeDiv red two three edge.1)
        (slopeDiv red' two' three' edge.1.symm))
    have tailEq : 4^n % c = 3^n % c := by
      rcases same with h0 | he
      · rw [h0]
      · rw [he]; exact endEq
    constructor
    · rw [Nat.pow_add, Nat.pow_add, Nat.mul_mod, eq, tailEq, ← Nat.mul_mod]
    · intro init
      have one : c = 1 := by omega
      exact Nat.mul_le_mul (by omega) (paid (by omega))

theorem unpaddedNoDiscount :
    ∀ (K N x : Nat), 0 < K → ¬ (3 ∣ x + 1) →
      (∀ b : Nat, 0 < b → b ≤ K → b ∣ N) →
      ∀ y p c M D : Nat, TwoChain K (N + 1) x y p c M D → D ≤ M := by
  intro K N x _ hx per y p c M D h
  obtain ⟨_,_,three,b,hb,bk,part⟩ := departure h hx (Nat.succ_pos _)
  obtain ⟨full,paid⟩ := chainInfo h hx
  have prev : 4^N % c = 3^N % c := by
    obtain ⟨q,hq⟩ := per b hb bk
    rw [hq,Nat.pow_mul,Nat.pow_mul,Nat.pow_mod,part,← Nat.pow_mod]
  rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, prev, ← Nat.mul_mod] at full
  have d := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq full)
  rw [show 3^N * 4 - 3^N * 3 = 3^N by omega] at d
  exact paid (.inr ((three.pow_right N).eq_one_of_dvd d))

private theorem periodFor (K : Nat) :
    ∃ m : Nat, 0 < m ∧ ∀ b : Nat, 0 < b → b ≤ K → b ∣ m := by
  induction K with
  | zero => exact ⟨1,by decide,by intros; omega⟩
  | succ K ih =>
    obtain ⟨m,hm,h⟩ := ih
    refine ⟨m*(K+1), Nat.mul_pos hm (Nat.succ_pos _), ?_⟩
    intro b hb bk
    by_cases e : b = K+1
    · rw [e]; exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_mul_right_of_dvd (h b hb (by omega)) _

theorem unpaddedObstructedWords :
    ∀ K minimum minStart : Nat, 0 < K →
      ∃ n x X : Nat, minimum ≤ n ∧ minStart ≤ x ∧ ¬ (3 ∣ x + 1) ∧ Run x (TwoWord n) X ∧
        ∀ y p c M D : Nat, TwoChain K n x y p c M D → D ≤ M := by
  intro K minimum minStart hk
  obtain ⟨m,hm,period⟩ := periodFor K
  let N := m * minimum
  let n := N+1
  let x := 1 + 6 * (4^n * minStart)
  let X := 1 + 6 * (3^n * minStart)
  have size : minimum ≤ N := Nat.le_mul_of_pos_left minimum hm
  have large := Nat.le_mul_of_pos_left minStart (Nat.pow_pos (n := n) (by decide : 0 < 4))
  have hx : ¬ 3 ∣ x+1 := by unfold x; omega
  refine ⟨n,x,X,by unfold n; omega,by unfold x; omega,hx,?_,unpaddedNoDiscount K N x hk hx ?_⟩
  · apply realize (by unfold OddN X; omega)
    · intro e he
      have := (List.mem_replicate.mp he).2
      omega
    · obtain ⟨e,f⟩ := twoData n
      rw [e,show (TwoWord n).length = n by simp [TwoWord]]
      unfold x X
      rw [Nat.mul_add, Nat.mul_add (4^n), Nat.mul_one, Nat.mul_one,
          show 3^n * (6 * (4^n * minStart)) = 4^n * (6 * (3^n * minStart)) by ac_rfl]
      omega
  · intro b hb bk
    exact Nat.dvd_mul_right_of_dvd (period b hb bk) _

/-! ## Coalescence and the common infinite tail -/

private theorem appendRun {x u z : Nat} {v w : List Nat} (s : Run x v u) (t : Run u w z) :
    Run x (v ++ w) z := by
  induction v generalizing x with
  | nil => obtain ⟨rfl,_⟩ := s; exact t
  | cons a v ih =>
    obtain ⟨y,step,rest⟩ := s
    exact ⟨y,step,ih rest⟩

theorem inverseTrainCover :
    ∀ (k x X : Nat) (h : List Nat), 0 < k → 3 ^ k ∣ x + 1 →
      Run x h X →
      ∃ y : Nat, y < x ∧ Lock (2 ^ k) (3 ^ k) x y ∧
        Run y (train k) x ∧ Run y (train k ++ h) X := by
  intro k x X h hk hd run
  have ox := (oddEnds run).1
  obtain ⟨y,_,_,lock⟩ := start (p := 2^k) (k := 0) (Nat.two_pow_pos _)
    ((show Nat.Coprime 3 2 by decide).pow_left k) hd
    (show 2 ∣ x+1 by unfold OddN at ox; omega)
  rw [Nat.pow_zero, Nat.mul_one] at lock
  have lt : y < x := by
    have low := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left (by decide : 2 < 3) (Nat.ne_of_gt hk)) (Nat.succ_pos x)
    unfold Lock at lock
    rw [← lock] at low
    exact Nat.lt_of_succ_lt_succ (Nat.lt_of_mul_lt_mul_left low)
  have s : Run y (train k) x := by
    unfold train
    apply realize ox
    · intro e he
      have := (List.mem_replicate.mp he).2
      omega
    · obtain ⟨hw,hb⟩ := onesWeight k
      rw [hb] at hw
      rw [List.length_replicate,hb]
      unfold Lock at lock
      rw [Nat.mul_add,Nat.mul_add (2^k),Nat.mul_one,Nat.mul_one] at lock
      omega
  exact ⟨y,lt,lock,s,appendRun s run⟩

private def prependOne (Z : Orbit) (y : Nat) (s : syrStep y 1 (Z.x 0)) : Orbit where
  x := fun | 0 => y | i+1 => Z.x i
  e := fun | 0 => 1 | i+1 => Z.e i
  B := fun | 0 => 0 | i+1 => 1 + Z.B i
  odd := by intro i; cases i with
            | zero => exact s.1
            | succ i => exact Z.odd i
  gap := by intro i; cases i with
            | zero => exact Nat.zero_lt_one
            | succ i => exact Z.gap i
  step := by intro i; cases i with
             | zero => exact s.2.2.2
             | succ i => exact Z.step i
  base := rfl
  accum := by
    intro i
    cases i with
    | zero => change 1 + Z.B 0 = 0 + 1; rw [Z.base]
    | succ i =>
      change 1 + Z.B (i+1) = 1 + Z.B i + Z.e i
      rw [Z.accum,Nat.add_assoc]

private theorem spliceTrain (X : Orbit) {k y : Nat} (r : Run y (train k) (X.x 0)) :
    ∃ Y : Orbit, Y.x 0 = y ∧ ∀ i, Y.x (k+i) = X.x i ∧ Y.B (k+i) = k + X.B i := by
  induction k generalizing y with
  | zero =>
    obtain ⟨e,_⟩ := r
    exact ⟨X,e.symm,by intro i; simp⟩
  | succ k ih =>
    rw [train,List.replicate_succ] at r
    obtain ⟨z,s,t⟩ := r
    obtain ⟨Z,hz,tail⟩ := ih t
    refine ⟨prependOne Z y (hz.symm ▸ s),rfl,?_⟩
    intro i
    rw [Nat.succ_add]
    change Z.x (k+i) = X.x i ∧ 1 + Z.B (k+i) = k+1 + X.B i
    obtain ⟨e,f⟩ := tail i
    exact ⟨e,by omega⟩

theorem inverseTrainRide :
    ∀ (X : Orbit) (k : Nat), 0 < k → 3 ^ k ∣ X.x 0 + 1 →
      ∃ Y : Orbit, Y.x 0 < X.x 0 ∧ (∀ i : Nat, Y.x (k + i) = X.x i) ∧
        InfiniteRide X Y (2 ^ k) (3 ^ k) := by
  intro X k hk hd
  obtain ⟨y,lt,_,r,_⟩ := inverseTrainCover k _ (X.x 0) [] hk hd ⟨rfl,X.odd 0⟩
  obtain ⟨Y,e,tail⟩ := spliceTrain X r
  refine ⟨Y,by rw [e]; exact lt,fun i => (tail i).1,?_⟩
  intro i
  refine ⟨i,k+i,Nat.le_refl _,by omega,?_⟩
  unfold Matched top
  rw [(tail i).1,(tail i).2,Nat.pow_add,Nat.pow_add]
  ac_rfl

theorem oneThirdExitCert :
    ∀ a : Nat, 3 ≤ a → Cert 1 2 1 0 [1, a] [2, a - 2] := by
  intro a ha
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ha
  have hb := Nat.two_pow_pos b
  rw [show 3+b-2 = 1+b by omega]
  refine ⟨by decide,by decide,by decide,?_,?_,?_,?_,?_,Nat.one_dvd _,Nat.one_dvd _⟩
  · intro e he
    simp at he
    omega
  all_goals
    simp only [bal,betaW,rW,List.length_cons,List.length_nil,Nat.add_zero,
      Nat.pow_add,Nat.mul_zero,Nat.one_mul]
    omega

theorem oneThirdExitCoalescence :
    ∀ a x X : Nat, 3 ≤ a → Run x [1, a] X →
      ∃ y : Nat, y < x ∧ Lock 1 2 x y ∧ Run y [2, a - 2] X := by
  intro a x X ha r
  have h4 : 4 ∣ x+1 := by
    obtain ⟨u,s,_⟩ := r
    obtain ⟨_,_,ou,e⟩ := s
    unfold OddN at ou
    omega
  obtain ⟨y,_,_,l⟩ := start (p := 1) (k := 1) (by decide) (Nat.coprime_one_left 2)
    (Nat.one_dvd (x+1)) h4
  have lock : Lock 1 2 x y := l
  have oX := (oddEnds r).2
  obtain ⟨Y,_,_,last,t⟩ := macroRelock (oneThirdExitCert a ha) r lock
    (show 2 ∣ X+1 by unfold OddN at oX; omega)
  have same : Y = X := by unfold Lock at last; omega
  exact ⟨y,by unfold Lock at lock; omega,lock,same ▸ t⟩

theorem offsetPair :
    ∀ x y X : Nat, y + 2 = x → OddN y → Run x [1, 2] X →
      ∃ Y : Nat, Y + 2 = X ∧ Run y [2, 1] Y := by
  intro x y X e _ r
  have h : 9*x + 5 = 8*X := wordEq r
  have oX := (oddEnds r).2
  unfold OddN at oX
  refine ⟨X-2,by omega,realize (by unfold OddN; omega) ?_ ?_⟩
  · simp
  · change 9*y + 7 = 8*(X-2)
    omega

def OffsetBridge (a r modulus p c shift : Nat) (v : List Nat) : Prop :=
  ∀ x : Nat, x % modulus = r →
    ∃ y X Y : Nat, y + 2 = x ∧ Run x [1, a, 1] X ∧ Run y v Y ∧
      c * (Y + 1) + shift = p * (X + 1)

theorem offsetBridgeEight :
    OffsetBridge 8 358115 524288 243 256 108 [2, 2, 1, 1, 1, 1, 3, 7] := by
  intro x hx
  let t := x / 524288
  have e : x = 358115 + 524288*t := by unfold t; omega
  refine ⟨x-2,9443 + 13824*t,8963 + 13122*t,by omega,?_,?_,by omega⟩
  · apply realize (by unfold OddN; omega) (by simp)
    change 27*x + 527 = 1024*(9443 + 13824*t)
    omega
  · apply realize (by unfold OddN; omega) (by simp)
    change 6561*(x-2) + 17279 = 262144*(8963 + 13122*t)
    omega

theorem offsetBridgeNine :
    OffsetBridge 9 1139939 4194304 729 1024 70 [2, 2, 1, 1, 1, 1, 1, 2, 10] := by
  intro x hx
  let t := x / 4194304
  have e : x = 1139939 + 4194304*t := by unfold t; omega
  refine ⟨x-2,15029 + 55296*t,10699 + 39366*t,by omega,?_,?_,by omega⟩
  · apply realize (by unfold OddN; omega) (by simp)
    change 27*x + 1039 = 2048*(15029 + 55296*t)
    omega
  · apply realize (by unfold OddN; omega) (by simp)
    change 19683*(x-2) + 49277 = 2097152*(10699 + 39366*t)
    omega

def ComposedOffsetBridge (a p c shift : Nat) (v : List Nat) : Prop :=
  ∀ n : Nat,
    ∃ x y m w X Y : Nat, y < x ∧ x = 2 * y + 3 ∧ w + 2 = m ∧
      Run x (2 :: (List.replicate n [1, 2]).flatten) m ∧
      Run y (1 :: (List.replicate n [2, 1]).flatten) w ∧
      Run m [1, a, 1] X ∧ Run w v Y ∧ c * (Y + 1) + shift = p * (X + 1)

/-- Lift one binary digit at a time. The lower bound leaves room for
    the smaller visitor at the initial gap two. -/
private theorem liftTarget (a r target m : Nat) (ha : OddN a) :
    ∃ x z, 9 ≤ x ∧ a*x + r = target + 2^m * z := by
  induction m with
  | zero =>
    have h := Nat.le_mul_of_pos_left (target+9) (show 0 < a by unfold OddN at ha; omega)
    refine ⟨target+9,a*(target+9)+r-target,by omega,?_⟩
    rw [Nat.pow_zero,Nat.one_mul]
    omega
  | succ m ih =>
    obtain ⟨x,z,hx,e⟩ := ih
    rw [Nat.pow_succ]
    by_cases hz : z % 2 = 0
    · refine ⟨x,z/2,hx,?_⟩
      rw [Nat.mul_assoc,show 2*(z/2) = z by omega,e]
    · unfold OddN at ha
      refine ⟨x+2^m,(z+a)/2,Nat.le_trans hx (Nat.le_add_right _ _),?_⟩
      rw [Nat.mul_assoc (2^m),show 2*((z+a)/2) = z+a by omega,
          Nat.mul_add (2^m),← Nat.add_assoc target,← e,Nat.mul_add a]
      ac_rfl

private theorem reachClass {w : List Nat} (hw : ∀ e ∈ w, 0 < e)
    {r k : Nat} (hr : OddN r) (hk : 0 < k) (small : r < 2^k) :
    ∃ x m, 9 ≤ x ∧ Run x w m ∧ m % 2^k = r := by
  have ha : OddN (3^w.length) := by unfold OddN; rw [Nat.pow_mod]; simp
  obtain ⟨x,z,hx,e⟩ := liftTarget _ (rW w) (2^betaW w * r) (betaW w + k) ha
  have even := Nat.dvd_mul_right_of_dvd
    (Nat.dvd_trans (by decide : 2 ∣ 2^1) (Nat.pow_dvd_pow 2 hk)) z
  have odd : OddN (r + 2^k*z) := by unfold OddN at *; omega
  refine ⟨x,_,hx,realize odd hw ?_,?_⟩
  · rw [e,Nat.pow_add,Nat.mul_assoc,Nat.mul_add (2^betaW w) r]
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]

private theorem pairRun (n : Nat) {x y m : Nat} (diff : y+2 = x) (oy : OddN y)
    (host : Run x (List.replicate n [1,2]).flatten m) :
    ∃ w, w+2 = m ∧ Run y (List.replicate n [2,1]).flatten w := by
  induction n generalizing x y with
  | zero =>
    obtain ⟨rfl,_⟩ := host
    exact ⟨y,diff,rfl,oy⟩
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons] at host ⊢
    obtain ⟨u,s,v,t,tail⟩ := host
    have first : Run x [1,2] v := ⟨u,s,v,t,rfl,t.2.2.1⟩
    obtain ⟨z,d,r⟩ := offsetPair _ _ _ diff oy first
    obtain ⟨w,dw,rw'⟩ := ih d (oddEnds r).2 tail
    exact ⟨w,dw,appendRun r rw'⟩

private theorem composeBridge {a r k p c shift : Nat} {v : List Nat}
    (hr : OddN r) (hk : 0 < k) (small : r < 2^k)
    (bridge : OffsetBridge a r (2^k) p c shift v) :
    ComposedOffsetBridge a p c shift v := by
  intro n
  have pos : ∀ e ∈ 2 :: (List.replicate n [1,2]).flatten, 0 < e := by
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · decide
    obtain ⟨l,hl,hel⟩ := List.mem_flatten.mp h
    have eq := (List.mem_replicate.mp hl).2
    subst l
    simp at hel
    omega
  obtain ⟨x,m,hx,host,res⟩ := reachClass pos hr hk small
  obtain ⟨w,X,Y,d,hm,hw,lock⟩ := bridge m res
  obtain ⟨u,s,t⟩ := host
  have hu := s.2.2.2
  have ou := s.2.2.1
  unfold OddN at ou
  let y := (x-3)/2
  have hxy : x = 2*y+3 := by unfold y; omega
  have sy : syrStep y 1 (u-2) := by
    unfold syrStep OddN
    omega
  obtain ⟨z,dz,rz⟩ := pairRun n (show u-2+2 = u by omega) sy.2.2.1 t
  have zw : z = w := by omega
  exact ⟨x,y,m,w,X,Y,by omega,hxy,d,⟨u,s,t⟩,⟨u-2,sy,zw ▸ rz⟩,hm,hw,lock⟩

theorem composedOffsetEight :
    ComposedOffsetBridge 8 243 256 108 [2, 2, 1, 1, 1, 1, 3, 7] := by
  exact composeBridge (r := 358115) (k := 19) (by unfold OddN; decide)
    (by decide) (by decide) offsetBridgeEight

theorem composedOffsetNine :
    ComposedOffsetBridge 9 729 1024 70 [2, 2, 1, 1, 1, 1, 1, 2, 10] := by
  exact composeBridge (r := 1139939) (k := 22) (by unfold OddN; decide)
    (by decide) (by decide) offsetBridgeNine

end GtCoalesceOffset
