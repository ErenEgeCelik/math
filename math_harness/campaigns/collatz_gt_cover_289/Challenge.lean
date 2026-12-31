import Std

/- Frozen standalone snapshot. Proofs retained for independent checking.
   Finite-run foundation adapted from GrowingTrainsV2. -/
namespace GtCover289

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
/-! ## Composing tiles -/

private theorem runJoin {x y z : Nat} {a b : List Nat} (ha : Run x a y) (hb : Run y b z) :
    Run x (a ++ b) z := by
  induction a generalizing x with
  | nil => obtain ⟨rfl,_⟩ := ha; exact hb
  | cons e a ih =>
    obtain ⟨u,s,r⟩ := ha
    exact ⟨u,s,ih r⟩

private theorem betaJoin (a b : List Nat) : betaW (a ++ b) = betaW a + betaW b := by
  induction a with
  | nil => simp [betaW]
  | cons e a ih => simp [betaW, ih, Nat.add_assoc]

/-- One transfer preserves the entry modulus and both boundary locks. -/
def Transfers (p d : Nat) (h v : List Nat) : Prop :=
  ∀ {x X : Nat}, Run x h X → d ∣ x+1 → d ∣ X+1 ∧
    ∃ y Y, OddN y ∧ 0 < y ∧ Lock p d x y ∧ Run y v Y ∧ OddN Y ∧ 0 < Y ∧ Lock p d X Y

/-- Each list entry inserts that many shared ones before the next block. -/
def itinerary (block : List Nat) : List Nat → List Nat
  | [] => []
  | m :: ms => train m ++ (block ++ itinerary block ms)

private theorem splitRun {x X : Nat} {h g : List Nat} (r : Run x (h ++ g) X) :
    ∃ z, Run x h z ∧ Run z g X := by
  induction h generalizing x with
  | nil => exact ⟨x,⟨rfl,(oddEnds (h := g) r).1⟩,r⟩
  | cons e h ih =>
    obtain ⟨u,s,t⟩ := r
    obtain ⟨z,a,b⟩ := ih t
    exact ⟨z,⟨u,s,a⟩,b⟩

private theorem transferJoin {p d : Nat} {h g u v : List Nat} (hd : 0 < d)
    (a : Transfers p d h u) (b : Transfers p d g v) : Transfers p d (h ++ g) (u ++ v) := by
  intro x X r dx
  obtain ⟨z,r₁,r₂⟩ := splitRun r
  obtain ⟨dz,y,t,oy,py,ly,rt,_,_,lt⟩ := a r₁ dx
  obtain ⟨dX,w,Y,_,_,lw,rY,oY,pY,lY⟩ := b r₂ dz
  have eq : t = w := Nat.succ.inj (Nat.mul_left_cancel hd (Eq.trans
    (show d * (t+1) = p * (z+1) from lt) (Eq.symm lw)))
  subst w
  exact ⟨dX,y,Y,oy,py,ly,runJoin rt rY,oY,pY,lY⟩

/-- The two shifted constants are d*q and p*q. Entry divisibility replaces
    the stronger unconditional reset in Cert, so d need not divide 3^length. -/
private theorem fixedTransfer {p d q : Nat} {h v : List Nat}
    (hp : 0 < p) (hd : 0 < d) (cop : Nat.Coprime d 2)
    (pos : ∀ e ∈ v, 0 < e) (len : h.length = v.length) (sum : betaW h = betaW v)
    (dh : 2 ^ betaW h + rW h = 3 ^ h.length + d*q)
    (dv : 2 ^ betaW v + rW v = 3 ^ v.length + p*q) : Transfers p d h v := by
  intro x X r dx
  obtain ⟨ox,oX⟩ := oddEnds r
  have host : 3 ^ h.length * (x+1) + d*q = 2 ^ betaW h * (X+1) := by
    have := wordEq r
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_add (2 ^ betaW h), Nat.mul_one]
    omega
  have dX : d ∣ X+1 := by
    apply (cop.pow_right (betaW h)).dvd_of_dvd_mul_left
    rw [← host]
    exact Nat.dvd_add (Nat.dvd_trans dx (Nat.dvd_mul_left _ _)) (Nat.dvd_mul_right _ _)
  obtain ⟨y,oy,py,ly⟩ := start (k := 0) hp cop dx (by change 2 ∣ x+1; unfold OddN at ox; omega)
  obtain ⟨Y,oY,pY,lY⟩ := start (k := 0) hp cop dX (by change 2 ∣ X+1; unfold OddN at oX; omega)
  simp only [Nat.pow_zero, Nat.mul_one] at ly lY
  refine ⟨dX,y,Y,oy,py,ly,realize oY pos ?_,oY,pY,lY⟩
  unfold Lock at ly lY
  rw [len,sum] at host
  have eq : 3 ^ v.length * (y+1) + p*q = 2 ^ betaW v * (Y+1) := by
    apply Nat.mul_left_cancel hd
    calc
      _ = 3 ^ v.length * (d * (y+1)) + d * (p*q) := by rw [Nat.mul_add d]; ac_rfl
      _ = p * (3 ^ v.length * (x+1) + d*q) := by rw [Nat.mul_add p _ (d*q), ly]; ac_rfl
      _ = 2 ^ betaW v * (p * (X+1)) := by rw [host]; ac_rfl
      _ = _ := by rw [← lY]; ac_rfl
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_add (2 ^ betaW v), Nat.mul_one] at eq
  omega

private theorem repeatTransfer {p d : Nat} {h v : List Nat}
    (hp : 0 < p) (hd : 0 < d) (cop : Nat.Coprime d 2) (step : Transfers p d h v)
    (ms : List Nat) : Transfers p d (itinerary h ms) (itinerary v ms) := by
  have shared : ∀ m, Transfers p d (train m) (train m) := by
    intro m x X r dx
    have hw : 2 ^ betaW (train m) + rW (train m) = 3 ^ (train m).length := by
      unfold train
      rw [List.length_replicate]
      exact (onesWeight m).1
    refine fixedTransfer (q := 0) (h := train m) (v := train m) hp hd cop ?_ rfl rfl
      (by simpa using hw) (by simpa using hw) r dx
    intro e he
    have := (List.mem_replicate.mp he).2
    omega
  induction ms with
  | nil =>
    intro x X r dx
    exact shared 0 r dx
  | cons m ms ih =>
    intro x X r dx
    exact transferJoin hd (shared m) (transferJoin hd step ih) r dx

private theorem oddCoprime {p : Nat} (op : OddN p) : Nat.Coprime p 2 := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, show p % 2 = 1 from op]
  exact Nat.gcd_one_left _


def firstExit (v : List Nat) : Prop :=
  (∃ a t, v = a :: t ∧ 2 ≤ a) ∧ ∀ e ∈ v, 0 < e

def padExits (L : Nat) (w : List Nat) : List Nat :=
  w.flatMap (fun a => a :: train L)

def alphabet289 (w : List Nat) : Prop :=
  w ∈ [[8], [9], [2,8,9,2,2,8], [2,8,9,2,2,9],
       [2,8,9,2,9,8], [2,8,9,8,9,8], [2,8,9,9,9,8]]

def Positive (w : List Nat) := ∀ e ∈ w, 0 < e

private theorem tailPos {a : Nat} {w : List Nat} (h : Positive (a :: w)) : Positive w :=
  fun e he => h e (List.mem_cons_of_mem _ he)

private theorem okBal {w : List Nat} (h : Positive w) :
    2 ^ betaW w + rW w = 3 ^ w.length + bal w := by
  unfold bal
  have := weightBound h
  omega

private theorem balCons {e : Nat} {w : List Nat} (he : 0 < e) (hw : Positive w) :
    bal (e :: w) + 2 * 3^w.length = 2^e * (3^w.length + bal w) := by
  have h := okBal (w := e :: w) (by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact he
    · exact hw _ hi)
  rw [betaW, rW, List.length_cons, Nat.pow_succ, Nat.pow_add, Nat.add_left_comm,
      ← Nat.mul_add, okBal hw] at h
  omega

private theorem balOne {w : List Nat} (hw : Positive w) : bal (1 :: w) = 2 * bal w := by
  have h := balCons (e := 1) (by decide) hw
  omega

private theorem balTwo {w : List Nat} (hw : Positive w) :
    bal (2 :: w) = 2 * 3^w.length + 4 * bal w := by
  have h := balCons (e := 2) (by decide) hw
  omega

private theorem trainPos (m : Nat) : Positive (train m) := by
  intro i hi
  exact (List.mem_replicate.mp hi).2.symm ▸ Nat.zero_lt_one

private theorem appendPos {u v : List Nat} (a : Positive u) (b : Positive v) :
    Positive (u ++ v) := by
  intro i hi
  exact (List.mem_append.mp hi).elim (a i) (b i)

private theorem twoPos {w : List Nat} (a : Positive w) : Positive (2 :: w) := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · decide
  · exact a i hi

@[simp] private theorem trainLen (m : Nat) : (train m).length = m := List.length_replicate
@[simp] private theorem trainBeta (m : Nat) : betaW (train m) = m := (onesWeight m).2

private theorem balLead (m : Nat) {w : List Nat} (hw : Positive w) :
    bal (train m ++ w) = 2^m * bal w := by
  induction m with
  | zero => simp [train]
  | succ m ih =>
    change bal ((1 :: train m) ++ w) = _
    rw [List.cons_append, balOne (appendPos (trainPos m) hw), ih, Nat.pow_succ]
    ac_rfl

private theorem balTrain (m : Nat) : bal (train m) = 0 := by
  unfold bal
  rw [trainLen, train, (onesWeight m).1, Nat.sub_self]

private theorem balTrail (m : Nat) {w : List Nat} (hw : Positive w) :
    bal (w ++ train m) = 3^m * bal w := by
  induction w with
  | nil => rw [List.nil_append, balTrain, show bal [] = 0 by decide, Nat.mul_zero]
  | cons e w ih =>
    have he := hw e (by simp)
    have ht := tailPos hw
    have a := balCons he (appendPos ht (trainPos m))
    rw [List.length_append, trainLen, Nat.pow_add, ih ht] at a
    have b := congrArg (fun n => 3^m * n) (balCons he ht)
    rw [List.cons_append]
    grind only

private theorem exitLower {a : Nat} {w : List Nat} (ha : 2 ≤ a) (hw : Positive w) :
    2 * 3^w.length ≤ bal (a :: w) := by
  have h := balCons (e := a) (by omega) hw
  have q := Nat.mul_le_mul_right (3^w.length + bal w)
    (Nat.pow_le_pow_right (by decide : 0 < 2) ha)
  omega

private theorem extraCount {w : List Nat} (hw : Positive w) : w.length ≤ betaW w := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons a w ih =>
    have := ih (tailPos hw)
    have := hw a (by simp)
    rw [List.length_cons,betaW]
    omega

set_option maxHeartbeats 800000 in
private theorem exitUpper {w : List Nat} (hw : Positive w) :
    3 * bal w + 2 * 3^w.length ≤ 2^(betaW w - w.length) * (2 * 3^w.length) := by
  induction w with
  | nil => decide
  | cons a w ih =>
    have ha := hw a (by simp)
    have ht := tailPos hw
    have hb := extraCount ht
    have hc := balCons ha ht
    have p := ih ht
    rw [show 2^(betaW w - w.length) * (2 * 3^w.length) =
      2 * (2^(betaW w - w.length) * 3^w.length) by ac_rfl] at p
    have b : 3^w.length + bal w ≤ 2^(betaW w - w.length) * 3^w.length := by omega
    rw [betaW, List.length_cons, show a + betaW w - (w.length + 1) =
        (a-1) + (betaW w - w.length) by omega, Nat.pow_add 2, Nat.pow_succ 3]
    rw [show 2^a = 2^(a-1)*2 by rw [← Nat.pow_succ, show (a-1).succ = a by omega]] at hc
    calc
      _ = 3 * (bal (a :: w) + 2 * 3^w.length) := by omega
      _ = 3 * (2^(a-1)*2 * (3^w.length + bal w)) := by rw [hc]
      _ ≤ 3 * (2^(a-1)*2 * (2^(betaW w - w.length) * 3^w.length)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b)
      _ = _ := by ac_rfl

private theorem powerGap (r : Nat) (hr : 2 ≤ r) : 2^(r+1) < 3^r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : 2 ≤ r
    · have := ih h
      rw [Nat.pow_succ 2, Nat.pow_succ 3]
      omega
    · have : r = 1 := by omega
      subst r
      decide

/-- The intercept equation at a normalized single 2, with price p/d. -/
def onTwo (p d : Nat) (v : List Nat) :=
  firstExit v ∧ d * (3 * bal v) = p * (2 * 3^v.length)

private theorem priceBounds {p d : Nat} {v : List Nat} (h : onTwo p d v) :
    d ≤ p ∧ p + d ≤ d * 2^(betaW v - v.length) ∧ 1 ≤ betaW v - v.length := by
  obtain ⟨⟨⟨a,t,rfl,ha⟩,pos⟩,eq⟩ := h
  have ht := tailPos (w := t) (a := a) pos
  have lo : 2 * 3^(a :: t).length ≤ 3 * bal (a :: t) := by
    have := exitLower ha ht
    rw [List.length_cons,Nat.pow_succ]
    omega
  have hi := exitUpper (w := a :: t) pos
  have hp : 0 < 2 * 3^(a :: t).length := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  refine ⟨Nat.le_of_mul_le_mul_right (eq ▸ Nat.mul_le_mul_left d lo) hp, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hp
    rw [Nat.add_mul, ← eq, ← Nat.mul_add, Nat.mul_assoc]
    exact Nat.mul_le_mul_left d hi
  · have := extraCount ht
    rw [betaW, List.length_cons]
    omega

/-- Both intercepts and the first normalized slope. No clock bound is assumed. -/
theorem singleExit22Bound :
    (∀ (p d q f : Nat) (v u : List Nat), 0 < d → 0 < f →
       onTwo p d v → onTwo q f u →
       p * f = q * d * 3^(betaW v - v.length - 1) →
       ((p = d ∧ q = f) ∨ (p = 3*d ∧ q = f))) ∧
    (onTwo 3 1 [3] ∧ onTwo 1 1 [2] ∧ Cert 3 1 3 0 [2,1] [3] ∧
      Run 9 [2,1] 11 ∧ Run 29 [3] 11 ∧ Lock 3 1 9 29 ∧ Lock 1 1 11 11) := by
  constructor
  · intro p d q f v u hd hf hv hu slope
    obtain ⟨_,up,he⟩ := priceBounds hv
    have low := (priceBounds hu).1
    let r := betaW v - v.length - 1
    have ee : betaW v - v.length = r + 1 := by unfold r; omega
    rw [ee] at up
    have lb : d * 3^r ≤ p := by
      apply Nat.le_of_mul_le_mul_right _ hf
      rw [slope, show d * 3^r * f = f * d * 3^r by ac_rfl]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ low)
    have small : r < 2 := by
      apply Nat.lt_of_not_ge
      intro hr
      have := Nat.mul_lt_mul_of_pos_left (powerGap r hr) hd
      omega
    have exactP : p = d * 3^r := by
      rcases (show r = 0 ∨ r = 1 by omega) with h | h <;> rw [h] at up lb ⊢ <;> omega
    have same : q = f := by
      apply Nat.mul_right_cancel (Nat.mul_pos hd (Nat.pow_pos (n := r) (by decide : 0 < 3)))
      change p * f = q * d * 3^r at slope
      rw [Nat.mul_assoc q d (3^r)] at slope
      rw [← slope, exactP]
      ac_rfl
    rcases (show r = 0 ∨ r = 1 by omega) with h | h
    · left; exact ⟨by rw [exactP,h]; simp, same⟩
    · right; exact ⟨by rw [exactP,h]; simp [Nat.mul_comm], same⟩
  · refine ⟨⟨⟨⟨3,[],rfl,by decide⟩,by decide⟩,by decide⟩,
      ⟨⟨⟨2,[],rfl,by decide⟩,by decide⟩,by decide⟩, by unfold Cert; decide,
      ⟨7,by unfold syrStep OddN; decide,11,by unfold syrStep OddN; decide,rfl,by unfold OddN; decide⟩,
      ⟨11,by unfold syrStep OddN; decide,rfl,by unfold OddN; decide⟩,rfl,rfl⟩

/-! ## A geometric upper bound and the second extra halving -/

private theorem padStep (L b : Nat) :
    padExits L (List.replicate (b+1) 2) =
      2 :: (train L ++ padExits L (List.replicate b 2)) := by
  simp [padExits, List.replicate_succ]

private theorem padPos (L b : Nat) : Positive (padExits L (List.replicate b 2)) := by
  induction b with
  | zero => intro i hi; simp [padExits] at hi
  | succ b ih => rw [padStep]; exact twoPos (appendPos (trainPos L) ih)

private theorem ratioBound (L : Nat) (h : 0 < L) :
    3 * 2^L ≤ 2 * 3^L ∧ (2 ≤ L → 2 * 2^L ≤ 3^L) := by
  cases L with
  | zero => omega
  | succ n =>
    have a := Nat.pow_le_pow_left (by decide : 2 ≤ 3) n
    constructor
    · rw [Nat.pow_succ, Nat.pow_succ]; omega
    · intro hn
      cases n with
      | zero => omega
      | succ n =>
        have b := Nat.pow_le_pow_left (by decide : 2 ≤ 3) n
        simp only [Nat.pow_succ]
        omega

private theorem geomBound (L b : Nat) (h : 0 < L) :
    (3 * 3^L - 4 * 2^L) * bal (padExits L (List.replicate b 2)) <
      2 * 3^L * 3^(padExits L (List.replicate b 2)).length := by
  induction b with
  | zero =>
    change _ * bal [] < 2 * 3^L * 3^0
    rw [show bal [] = 0 by decide, Nat.mul_zero]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (by decide)
  | succ b ih =>
    have pos := padPos L b
    rw [padStep, balTwo (appendPos (trainPos L) pos), balLead L pos,
        List.length_cons, List.length_append, trainLen, Nat.pow_succ 3 (L + _),
        Nat.pow_add 3 L]
    have r := (ratioBound L h).1
    have e : (3 * 3^L - 4 * 2^L) + 4 * 2^L = 3 * 3^L := by omega
    generalize padExits L (List.replicate b 2) = w at ih ⊢
    let g := 3 * 3^L - 4 * 2^L
    calc
      _ = g * (2 * (3^L * 3^w.length)) + (4 * 2^L) * (g * bal w) := by
        rw [Nat.mul_add]; unfold g; ac_rfl
      _ < g * (2 * (3^L * 3^w.length)) + (4 * 2^L) * (2 * 3^L * 3^w.length) :=
        Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left ih
          (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))) _
      _ = (g + 4 * 2^L) * (2 * (3^L * 3^w.length)) := by rw [Nat.add_mul]; ac_rfl
      _ = _ := by unfold g; rw [e]; ac_rfl

/-- Either the first n places contain no extra, or one of them alone
    contributes at least (2/3)^n to D/3^length. -/
private theorem earlyExtra (n : Nat) {w : List Nat} (hw : Positive w) :
    2^(n+1) ∣ bal w ∨ 2^n * 3^w.length ≤ 3^n * bal w := by
  induction n generalizing w with
  | zero =>
    left
    cases w with
    | nil => exact Nat.dvd_zero _
    | cons a w =>
      have ha := hw a (by simp)
      have eq := balCons ha (tailPos hw)
      apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right 2 (3^w.length))).mpr
      rw [eq]
      exact Nat.dvd_trans (Nat.pow_dvd_pow 2 ha) (Nat.dvd_mul_right _ _)
  | succ n ih =>
    cases w with
    | nil => exact .inl (Nat.dvd_zero _)
    | cons a w =>
      have ha := hw a (by simp)
      have ht := tailPos hw
      rw [List.length_cons, Nat.pow_succ 3 w.length]
      by_cases one : a = 1
      · subst a
        rw [balOne ht]
        rcases ih ht with d | b
        · left
          rw [Nat.pow_succ, Nat.mul_comm _ 2]
          exact Nat.mul_dvd_mul_left 2 d
        · right
          rw [Nat.pow_succ 2 n, Nat.pow_succ 3 n]
          calc
            _ = 6 * (2^n * 3^w.length) := by rw [show 6 = 2*3 by decide]; ac_rfl
            _ ≤ 6 * (3^n * bal w) := Nat.mul_le_mul_left _ b
            _ = _ := by rw [show 6 = 2*3 by decide]; ac_rfl
      · right
        rw [Nat.pow_succ 2 n, Nat.pow_succ 3 n]
        calc
          _ = (2^n * 3) * (2 * 3^w.length) := by ac_rfl
          _ ≤ _ := Nat.mul_le_mul
            (Nat.mul_le_mul_right 3 (Nat.pow_le_pow_left (by decide : 2 ≤ 3) n))
            (exitLower (by omega) ht)

private theorem secondExtra (n : Nat) {a : Nat} {t : List Nat}
    (ha : 2 ≤ a) (ht : Positive t) {X : Nat} (eq : bal (a :: t) = 2 * 3^t.length + X) :
    2 * 2^(n+1) ∣ X ∨ 6 * 2^n * 3^t.length ≤ 3^n * X := by
  cases n with
  | zero =>
    have b := balCons (e := a) (by omega) ht
    have d : 4 ∣ 2^a * (3^t.length + bal t) :=
      Nat.dvd_trans (Nat.pow_dvd_pow 2 ha) (Nat.dvd_mul_right _ _)
    rw [← b] at d
    left
    change 4 ∣ X
    omega
  | succ n =>
    rw [Nat.pow_succ 2 (n+1), Nat.pow_succ 2 n, Nat.pow_succ 3 n]
    by_cases two : a = 2
    · subst a
      rw [balTwo ht] at eq
      have ex : X = 4 * bal t := by omega
      rw [ex]
      rcases earlyExtra n ht with d | b
      · left
        rw [show 2 * (2^n * 2 * 2) = 4 * 2^(n+1) by rw [Nat.pow_succ]; grind only]
        exact Nat.mul_dvd_mul_left 4 d
      · right
        calc
          _ = 12 * (2^n * 3^t.length) := by rw [show 12 = 6*2 by decide]; ac_rfl
          _ ≤ 12 * (3^n * bal t) := Nat.mul_le_mul_left _ b
          _ = _ := by rw [show 12 = 3*4 by decide]; ac_rfl
    · right
      have b := balCons (e := a) (by omega) ht
      have m := Nat.mul_le_mul_right (3^t.length + bal t)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ a by omega))
      have low : 4 * 3^t.length ≤ X := by omega
      calc
        _ = (2^n * 3) * (4 * 3^t.length) := by grind only
        _ ≤ _ := Nat.mul_le_mul
          (Nat.mul_le_mul_right 3 (Nat.pow_le_pow_left (by decide : 2 ≤ 3) n)) low

private theorem deficitDiv {L P X n : Nat} {t w : List Nat}
    (hn : n ≤ L+1) (dx : 2 * 2^n ∣ X)
    (eq : 3^L * (2 * 3^t.length + X) * (3^L * 3^w.length * 3) =
      P * (2 * (3^L * 3^w.length) + 4 * (2^L * bal w)) * (3^t.length * 3)) :
    2^n ∣ 3^L - P := by
  let z := 3^t.length * (3^L * 3^w.length * 3)
  have cop : Nat.Coprime (2^n) z := by
    have c := (show Nat.Coprime 2 3 by decide).pow_left n
    exact (c.pow_right _).mul_right (((c.pow_right _).mul_right (c.pow_right _)).mul_right c)
  apply cop.dvd_of_dvd_mul_right
  rw [Nat.sub_mul]
  apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
  rw [Nat.mul_sub]
  have e : 2 * (3^L * z) + X * (3^L * (3^L * 3^w.length * 3)) =
      2 * (P * z) + (2 * 2^(L+1)) * (P * bal w * (3^t.length * 3)) := by
    unfold z
    rw [Nat.pow_succ 2 L]
    grind only
  have dl := Nat.dvd_trans dx (Nat.dvd_mul_right X (3^L * (3^L * 3^w.length * 3)))
  have dr := Nat.dvd_trans (Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow 2 hn))
    (Nat.dvd_mul_right _ (P * bal w * (3^t.length * 3)))
  by_cases h : 2 * (P * z) ≤ 2 * (3^L * z)
  · apply (Nat.dvd_add_iff_left dl).mpr
    rw [show 2 * (3^L * z) - 2 * (P * z) + X * (3^L * (3^L * 3^w.length * 3)) =
        (2 * 2^(L+1)) * (P * bal w * (3^t.length * 3)) by omega]
    exact dr
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    exact Nat.dvd_zero _

private theorem priceCeiling {a G P U V H B : Nat}
    (hp : 0 < P) (hu : 0 < U)
    (host : G * H < 2 * a * B) (eq : a * V * B = P * H * (U * 3)) :
    G * V < 6 * P * U := by
  apply Nat.lt_of_mul_lt_mul_left (a := a * B)
  calc
    _ = G * (a * V * B) := by ac_rfl
    _ = (G * H) * (P * (U * 3)) := by rw [eq]; ac_rfl
    _ < (2 * a * B) * (P * (U * 3)) := Nat.mul_lt_mul_of_pos_right host
      (Nat.mul_pos hp (Nat.mul_pos hu (by decide)))
    _ = _ := by rw [show 6 = 2*3 by decide]; ac_rfl

private theorem deficitImpossible {L P U X : Nat} (hl : 0 < L) (_hu : 0 < U)
    (hp : P < 3^L) (odd : OddN P)
    (ceil : (3 * 3^L - 4 * 2^L) * (2 * U + X) < 6 * P * U)
    (test : ∀ n, n ≤ L → 2^(n+1) ∣ 3^L - P ∨ 6 * 2^n * U ≤ 3^n * X) :
    False := by
  let G := 3 * 3^L - 4 * 2^L
  obtain ⟨r,s⟩ := ratioBound L hl
  have eg : G + 4 * 2^L = 3 * 3^L := by unfold G; omega
  have cost : G * X + 6 * ((3^L - P) * U) < 8 * (2^L * U) := by
    change G * (2 * U + X) < _ at ceil
    rw [Nat.mul_add, show G * (2 * U) = 2 * (G * U) by ac_rfl,
        Nat.mul_assoc 6] at ceil
    have e := congrArg (fun n => n * U) eg
    change (G + 4 * 2^L) * U = 3 * 3^L * U at e
    rw [Nat.add_mul, Nat.mul_assoc 4, Nat.mul_assoc 3] at e
    have bound := Nat.mul_le_mul_right U (Nat.le_of_lt hp)
    rw [Nat.sub_mul (3^L) P U]
    omega
  have hd : 0 < 3^L - P := by omega
  have large : 6 * (2^L * U) ≤ 3^L * X := by
    rcases test L (Nat.le_refl _) with d | b
    · have j := Nat.mul_le_mul_right U (Nat.le_of_dvd hd d)
      rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc] at j
      omega
    · rw [Nat.mul_assoc 6] at b
      exact b
  rcases test (L-1) (by omega) with d | b
  · rw [Nat.sub_add_cancel hl] at d
    have low := Nat.mul_le_mul_right U (Nat.le_of_dvd hd d)
    have gx := Nat.mul_le_mul_right X (show 3^L ≤ 3 * G by omega)
    rw [Nat.mul_assoc 3] at gx
    omega
  · have h2 : 2 ≤ L := by
      by_cases h : L = 1
      · subst L
        unfold OddN at odd
        have ep : P = 1 := by omega
        subst P
        simp at ceil b
        omega
      · omega
    have := s h2
    have gx := Nat.mul_le_mul_right X (show 3^L ≤ G by omega)
    have j := Nat.mul_le_mul_left 3 b
    rw [show 3 * (6 * 2^(L-1) * U) = 9 * (2^L * U) by
          have e : 2^L = 2^(L-1)*2 := by rw [← Nat.pow_succ, show (L-1).succ = L by omega]
          rw [e]; grind only,
        show 3 * (3^(L-1) * X) = 3^L * X by
          rw [← Nat.mul_assoc, Nat.mul_comm 3, ← Nat.pow_succ, show (L-1).succ = L by omega]] at j
    omega

theorem pureTwoBound (L b P : Nat) (v : List Nat) (hl : 0 < L) (hb : 0 < b)
    (odd : OddN P) (hv : firstExit v) :
    let h := padExits L (List.replicate b 2)
    3^L * bal v * 3^h.length = P * bal h * 3^v.length → 3^L ≤ P := by
  cases b with
  | zero => omega
  | succ b =>
    obtain ⟨⟨a,t,rfl,ha⟩,pos⟩ := hv
    have ht := tailPos (a := a) (w := t) pos
    obtain ⟨X,ex⟩ := Nat.exists_eq_add_of_le (exitLower ha ht)
    intro h eq
    apply Nat.le_of_not_gt
    intro cheap
    have hp : 0 < P := by unfold OddN at odd; omega
    rw [ex, List.length_cons, Nat.pow_succ 3 t.length] at eq
    have ceil := priceCeiling hp (Nat.pow_pos (by decide : 0 < 3))
      (geomBound L (b+1) hl) eq
    refine deficitImpossible hl (Nat.pow_pos (by decide)) cheap odd ceil ?_
    intro n hn
    rcases secondExtra n ha ht ex with d | high
    · left
      have pw := padPos L b
      unfold h at eq
      rw [padStep, balTwo (appendPos (trainPos L) pw), balLead L pw,
          List.length_cons, List.length_append, trainLen, Nat.pow_succ 3 (L + _),
          Nat.pow_add 3 L] at eq
      exact deficitDiv (by omega) d eq
    · exact .inr high

/-! ## Moving the second exit one place to the right -/

private theorem pairWeight (n m : Nat) :
    bal (2 :: (train n ++ (2 :: train m))) =
      2 * 3^(n + (m+1)) + 4 * (2^n * (2 * 3^m)) := by
  have pos := twoPos (trainPos m)
  rw [balTwo (appendPos (trainPos n) pos), balLead n pos, balTwo (trainPos m),
      List.length_append, List.length_cons, trainLen, trainLen, balTrain,
      Nat.mul_zero]
  simp only [Nat.add_zero]

private theorem noThreePower (L : Nat) (i : Nat) :
    ¬ 3 * (3^(L+1) + 2^(L+2)) ∣ 3^i := by
  intro h
  have div := Nat.dvd_trans (Nat.dvd_mul_left (3^(L+1) + 2^(L+2)) 3) h
  have hc : Nat.Coprime 3 (3^(L+1) + 2^(L+2)) := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.pow_succ 3 L, Nat.mul_comm _ 3,
        Nat.add_comm, Nat.gcd_add_mul_left_right]
    exact ((show Nat.Coprime 3 2 by decide).pow_right _).gcd_eq_one
  have eq := (hc.symm.pow_right i).eq_one_of_dvd div
  have := Nat.pow_pos (n := L+1) (by decide : 0 < 3)
  have := Nat.pow_pos (n := L+2) (by decide : 0 < 2)
  omega

theorem nonThreeTwoTwoWitness (L : Nat) (hl : 0 < L) :
    let h := padExits L [2,2]
    let v := 2 :: (train (L+1) ++ (2 :: train (L-1)))
    let p := 3 * 3^(L+1) + 2 * 2^(L+2)
    let d := 3 * (3^(L+1) + 2^(L+2))
    0 < p ∧ p < d ∧ OddN p ∧ OddN d ∧ Nat.Coprime p d ∧
      (∀ i, ¬ d ∣ 3^i) ∧ d ∣ bal h ∧ Transfers p d h v ∧
      ∀ ms, Transfers p d (itinerary h ms) (itinerary v ms) := by
  intro h v p d
  have hh : h = 2 :: (train L ++ (2 :: train L)) := by simp [h,padExits]
  have ph : Positive h := by rw [hh]; exact twoPos (appendPos (trainPos _) (twoPos (trainPos _)))
  have pv : Positive v := twoPos (appendPos (trainPos _) (twoPos (trainPos _)))
  have len : h.length = v.length := by
    rw [hh]; unfold v; simp only [List.length_cons,List.length_append,trainLen]; omega
  have sum : betaW h = betaW v := by
    rw [hh]; unfold v; simp only [betaW,betaJoin,trainBeta]; omega
  have gap : d = p + 2^(L+2) := by unfold p d; omega
  have a : 3^(L+1) % 2 = 1 := by rw [Nat.pow_mod]; simp
  have op : OddN p := by unfold OddN p; omega
  have od : OddN d := by
    have he : 2 ∣ 2^(L+2) := Nat.pow_dvd_pow 2 (show 1 ≤ L+2 by omega)
    unfold OddN d; omega
  have hp : 0 < p := by unfold OddN at op; omega
  have lt : p < d := by rw [gap]; exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))
  have red : Nat.Coprime p d := by
    rw [gap,Nat.coprime_iff_gcd_eq_one,Nat.gcd_self_add_right]
    exact ((oddCoprime op).pow_right _).gcd_eq_one
  let q := 2 * 3^(L-1)
  have step3 : 3^L = 3^(L-1) * 3 := by
    rw [← Nat.pow_succ,show (L-1).succ = L by omega]
  have dh : bal h = d * q := by
    rw [hh, pairWeight, Nat.pow_add 3 L]
    unfold d q
    rw [Nat.pow_succ 3 L, Nat.pow_add 2 L 2, step3]
    grind only
  have dv : bal v = p * q := by
    unfold v p q
    rw [pairWeight, Nat.pow_add 3 (L+1), Nat.sub_add_cancel hl, Nat.pow_succ 3 L,
        Nat.pow_add 2 L 2, Nat.pow_succ 2 L, step3]
    grind only
  have hd := Nat.lt_trans hp lt
  have tr := @fixedTransfer p d q h v hp hd (oddCoprime od) pv len sum
    (by rw [okBal ph,dh]) (by rw [okBal pv,dv])
  exact ⟨hp,lt,op,od,red,noThreePower L,⟨q,dh⟩,tr,repeatTransfer hp hd (oddCoprime od) tr⟩

/-! ## Retiming a balanced tile -/

def lag (k : Nat) := k = 2 ∨ k = 3
def oddPart (k : Nat) := 3^(4-k)
def denom (k : Nat) := oddPart k * 2^k

private theorem trainAdd (m n : Nat) : train (m+n) = train m ++ train n := by
  induction m with
  | zero => simp [train]
  | succ m ih =>
    rw [Nat.succ_add]
    change 1 :: train (m+n) = (1 :: train m) ++ train n
    rw [ih]; rfl

/-- Only the balanced identity is tile-specific. Both clocks may vary independently. -/
theorem retimeCert {h v w : List Nat} (shape : h = w ++ train 4)
    (pos : Positive w) (pv : Positive v) (len : v.length = h.length)
    (sum : betaW v = betaW h) (eq : 81 * bal v = 19 * bal h)
    (k j : Nat) (hk : k ≤ 4) (hj : j ≤ 4) :
    Cert 19 (3^(4-k) * 2^k) (3^(4-j)) j (train k ++ h.take (h.length-j)) v := by
  let s := w ++ train (4-j)
  have hs := appendPos pos (trainPos (4-j))
  have dec : h = s ++ train j := by
    unfold s
    rw [List.append_assoc, ← trainAdd, Nat.sub_add_cancel hj, shape]
  have take : h.take (h.length-j) = s := by
    rw [dec,List.length_append,trainLen,Nat.add_sub_cancel,List.take_left]
  rw [dec,List.length_append,trainLen] at len
  rw [dec,betaJoin,trainBeta] at sum
  rw [dec,balTrail j hs] at eq
  rw [take]
  have a : 3^(4-k)*3^k = 81 := by rw [← Nat.pow_add,Nat.sub_add_cancel hk]
  have b : 3^(4-j)*3^j = 81 := by rw [← Nat.pow_add,Nat.sub_add_cancel hj]
  refine ⟨by decide, Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)),
    (show Nat.Coprime 3 2 by decide).pow_left _, pv,
    okBal (appendPos (trainPos k) hs), okBal pv, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append,trainLen,betaJoin,trainBeta,len,sum,
        Nat.pow_add 3 k, Nat.pow_add 2 (betaW s), Nat.pow_add 3 s.length, Nat.pow_add 2 k]
    calc
      _ = (3^(4-k)*3^k) * (2^k * 3^s.length * 2^(betaW s) * 2^j) := by ac_rfl
      _ = (3^(4-j)*3^j) * (2^k * 3^s.length * 2^(betaW s) * 2^j) := by rw [a,b]
      _ = _ := by ac_rfl
  · rw [List.length_append,trainLen,len, Nat.pow_add 3 k, Nat.pow_add 3 s.length,
        balLead k hs]
    calc
      _ = ((3^(4-k)*3^k) * bal v) * (2^k * 3^s.length) := by ac_rfl
      _ = _ := by rw [a,eq]; ac_rfl
  · apply Nat.pow_dvd_pow
    unfold s
    rw [List.length_append,List.length_append,trainLen (4-j)]
    omega
  · rw [balLead k hs]
    rw [balTrail _ pos, Nat.mul_left_comm]
    exact Nat.dvd_mul_right _ _

private def balanced (h v w : List Nat) : Prop :=
  h = w ++ train 4 ∧ (∀ e ∈ w, 0 < e) ∧ (∀ e ∈ v, 0 < e) ∧
  v.length = h.length ∧ betaW v = betaW h ∧ 81 * bal v = 19 * bal h

private def stem := [3,1,1,2,2,2,1,2,1,4,2,2,1,1,2,1,1,1]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem tileData (w : List Nat) (hw : alphabet289 w) :
    ∃ v u, balanced (padExits 4 w) v u := by
  let h := padExits 4 w
  suffices ∃ v, balanced h v (h.take (h.length-4)) by
    obtain ⟨v,hv⟩ := this
    exact ⟨v,_,hv⟩
  unfold h
  simp only [alphabet289,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[2,2,3,1,4], by unfold balanced; decide⟩
  · exact ⟨[2,2,3,3,3], by unfold balanced; decide⟩
  · exact ⟨stem ++ [3,1,3,3,2,3,1,1,1,3,2,2], by unfold balanced; decide⟩
  · exact ⟨stem ++ [3,1,3,3,2,3,1,1,1,4,1,3], by unfold balanced; decide⟩
  · exact ⟨stem ++ [3,1,3,2,1,2,2,3,2,3,8,2], by unfold balanced; decide⟩
  · exact ⟨stem ++ [5,2,2,4,1,1,2,2,3,2,12,2], by unfold balanced; decide⟩
  · exact ⟨stem ++ [5,2,4,1,3,1,2,2,3,2,12,2], by unfold balanced; decide⟩

theorem twoClock289 (w : List Nat) (hw : alphabet289 w) :
    let h := padExits 4 w
    ∃ v : List Nat, v.length = h.length ∧ betaW v = betaW h ∧
      ∀ k j : Nat, (k = 2 ∨ k = 3) → (j = 2 ∨ j = 3) →
        Cert 19 (3^(4-k) * 2^k) (3^(4-j)) j
          (train k ++ h.take (h.length-j)) v := by
  obtain ⟨v,u,shape,pu,pv,len,sum,eq⟩ := tileData w hw
  exact ⟨v,len,sum,fun k j hk hj => retimeCert shape pu pv len sum eq k j (by omega) (by omega)⟩

/-! ## Arbitrary finite schedules with real locks at every junction -/

structure Leg where
  word : List Nat
  allowed : alphabet289 word
  m : Nat
  j : Nat
  next : lag j

def cut (a : Leg) : List Nat :=
  let h := padExits 4 a.word
  h.take (h.length - a.j)

def host : Nat → List Leg → List Nat
  | _, [] => []
  | k, a :: ts => train a.m ++ ((train k ++ cut a) ++ host a.j ts)

def finalLag : Nat → List Leg → Nat
  | k, [] => k
  | _, a :: ts => finalLag a.j ts

/-- A trace records the actual run segments, including the lock after the shared train.
    The final lookahead belongs to the host only. -/
inductive Trace : Nat → List Leg → Nat → Nat → Nat → Nat → List Nat → Prop where
  | nil {k x y : Nat} : Lock 19 (denom k) x y → Trace k [] x y x y []
  | cons {k x y t u z r X Y : Nat} {a : Leg} {ts : List Leg} {v vs : List Nat} :
      Lock 19 (denom k) x y →
      Run x (train a.m) t → Run y (train a.m) u → Lock 19 (denom k) t u →
      Run t (train k ++ cut a) z → Run u v r →
      Cert 19 (denom k) (oddPart a.j) a.j (train k ++ cut a) v →
      Lock 19 (denom a.j) z r →
      Trace a.j ts z r X Y vs → Trace k (a :: ts) x y X Y (train a.m ++ (v ++ vs))

private theorem supplyAt {k x X R : Nat} {ts : List Leg} (run : Run x (host k ts) X)
    (tail : Run X (train (finalLag k ts)) R) : 2^(k+1) ∣ x+1 := by
  cases ts with
  | nil =>
    obtain ⟨rfl,_⟩ := run
    exact onesDiv (m := k) tail
  | cons a ts =>
    rw [host] at run
    obtain ⟨t,shared,rest⟩ := splitRun run
    obtain ⟨z,edge,_⟩ := splitRun rest
    obtain ⟨u,lead,_⟩ := splitRun edge
    have both := runJoin shared lead
    rw [← trainAdd] at both
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (show k+1 ≤ a.m+k+1 by omega)) (onesDiv both)

private theorem denomPos (k : Nat) : 0 < denom k :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

private theorem traceFrom {k x y X R : Nat} {ts : List Leg} (hk : lag k)
    (run : Run x (host k ts) X) (tail : Run X (train (finalLag k ts)) R)
    (dx : oddPart k ∣ x+1) (oy : OddN y) (py : 0 < y) (ly : Lock 19 (denom k) x y) :
    ∃ vs Y, Run y vs Y ∧ OddN Y ∧ 0 < Y ∧ Lock 19 (denom (finalLag k ts)) X Y ∧
      Trace k ts x y X Y vs := by
  induction ts generalizing k x y with
  | nil =>
    obtain ⟨rfl,_⟩ := run
    exact ⟨[],y,⟨rfl,oy⟩,oy,py,ly,.nil ly⟩
  | cons a ts ih =>
    rw [host] at run
    obtain ⟨t,shared,rest⟩ := splitRun run
    obtain ⟨z,edge,later⟩ := splitRun rest
    obtain ⟨_,lead,_⟩ := splitRun edge
    have cop : Nat.Coprime (oddPart k) 2 := (show Nat.Coprime 3 2 by decide).pow_left _
    have dt : oddPart k ∣ t+1 := by
      apply (cop.pow_right a.m).dvd_of_dvd_mul_left
      rw [← onesEq shared]
      exact Nat.dvd_trans dx (Nat.dvd_mul_left _ _)
    obtain ⟨u,ou,_,lu⟩ := start (p := 19) (by decide) cop dt (onesDiv lead)
    have ride := common (denomPos k) shared ly lu ou
    obtain ⟨v,_,_,all⟩ := twoClock289 a.word a.allowed
    have cert := all k a.j hk a.next
    obtain ⟨r,orr,pr,lr,rv⟩ := macroRelock cert edge lu (supplyAt later tail)
    have dz : oddPart a.j ∣ z+1 := by
      have red : Nat.Coprime (oddPart a.j) 19 := (show Nat.Coprime 3 19 by decide).pow_left _
      apply red.dvd_of_dvd_mul_left
      rw [← show denom a.j * (r+1) = 19 * (z+1) from lr]
      exact Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
    obtain ⟨vs,Y,ry,oY,pY,lY,trace⟩ := ih a.next later tail dz orr pr lr
    exact ⟨train a.m ++ (v ++ vs),Y,runJoin ride (runJoin rv ry),oY,pY,lY,
      .cons ly shared ride lu edge rv cert lr trace⟩

theorem twoClockCompose (k : Nat) (ts : List Leg) (x X R : Nat) (hk : lag k)
    (dx : oddPart k ∣ x+1) (run : Run x (host k ts) X)
    (tail : Run X (train (finalLag k ts)) R) :
    ∃ y vs Y, OddN y ∧ 0 < y ∧ Lock 19 (denom k) x y ∧ Run y vs Y ∧
      OddN Y ∧ 0 < Y ∧ Lock 19 (denom (finalLag k ts)) X Y ∧ Trace k ts x y X Y vs := by
  have cop : Nat.Coprime (oddPart k) 2 := (show Nat.Coprime 3 2 by decide).pow_left _
  obtain ⟨y,oy,py,ly⟩ := start (p := 19) (by decide) cop dx (supplyAt run tail)
  obtain ⟨vs,Y,h⟩ := traceFrom hk run tail dx oy py ly
  exact ⟨y,vs,Y,oy,py,ly,h⟩

/-! ## A terminal cut eliminates the entire prime-to-six denominator

For the obstruction it suffices to use a word of twos only. A macro consumes
b padded exits. Normalization strips the common leading ones and the host lag,
then completes the host's trailing padding. Trailing ones leave D/3^length
and the excess invariant. Each departure has a normalized lock at its first
exit. We do not even require a terminal price or terminal visitor run. -/

abbrev twos (L b : Nat) := padExits L (List.replicate b 2)

/-- Reduced normalized Q = p / (c * 3^s). The departure price is Q * (3/2)^k.
    Allowing k > s only enlarges the class tested by the obstruction. -/
structure Price where
  p : Nat
  c : Nat
  s : Nat
  k : Nat
  odd : OddN p
  cpos : 0 < c
  two : Nat.Coprime c 2
  three : Nat.Coprime c 3
  reduced : Nat.Coprime c p
  red3 : 0 < s → Nat.Coprime p 3

def Price.den (q : Price) := q.c * 3^q.s
def Price.numPay (q : Price) := q.p * 3^q.k
def Price.denPay (q : Price) := q.den * 2^q.k

def Intercept (L b : Nat) (q : Price) (v : List Nat) :=
  q.den * bal v * 3^(twos L b).length = q.p * bal (twos L b) * 3^v.length

def Slope (b : Nat) (q r : Price) (v : List Nat) :=
  q.p * 3^b * r.den = r.p * 3^(betaW v - v.length) * q.den

/-- Normalized affine schedules on bunched twos. Each step records the host
    at fully padded cuts, a normalized visitor entry and both affine equations.
    M/D counts actual departure prices only. -/
inductive Affine (L K : Nat) : Nat → Price → Nat → Nat → Nat → Prop where
  | done (q : Price) (x : Nat) : Affine L K 0 q x 1 1
  | step {b n x X y M D : Nat} {q r : Price} {v : List Nat} :
      0 < b → b ≤ K → Run x (twos L b) X → Lock q.p q.den x y →
      firstExit v → Intercept L b q v → Slope b q r v →
      Affine L K n r X M D →
      Affine L K (b+n) q x (q.numPay * M) (q.denPay * D)

private theorem Price.pos (q : Price) : 0 < q.p := by
  have h := q.odd
  unfold OddN at h
  omega

private theorem Price.dpos (q : Price) : 0 < q.den :=
  Nat.mul_pos q.cpos (Nat.pow_pos (by decide))

private theorem persistent {b : Nat} {q r : Price} {v : List Nat} (h : Slope b q r v) :
    q.c = r.c := by
  have aux : ∀ (a z : Price) (i j : Nat), a.p * 3^i * z.den = z.p * 3^j * a.den →
      a.c ∣ z.c := by
    intro a z i j e
    apply (a.three.pow_right z.s).dvd_of_dvd_mul_right
    apply (a.reduced.mul_right (a.three.pow_right i)).dvd_of_dvd_mul_left
    change a.c ∣ a.p * 3^i * z.den
    rw [e]
    exact Nat.dvd_trans (Nat.dvd_mul_right a.c (3^a.s)) (Nat.dvd_mul_left _ _)
  exact Nat.dvd_antisymm (aux q r _ _ h) (aux r q _ _ (Eq.symm h))

private theorem dividesBlock {L b : Nat} {q : Price} {v : List Nat} (h : Intercept L b q v) :
    q.c ∣ bal (twos L b) := by
  apply q.reduced.dvd_of_dvd_mul_left
  apply (q.three.pow_right v.length).dvd_of_dvd_mul_right
  rw [← show q.den * bal v * 3^(twos L b).length = _ from h]
  exact Nat.dvd_trans (Nat.dvd_mul_right q.c (3^q.s))
    (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))

private theorem balJoin {u v : List Nat} (pu : Positive u) (pv : Positive v) :
    bal (u ++ v) = 3^v.length * bal u + 2^betaW u * bal v := by
  induction u with
  | nil => rw [List.nil_append,show bal [] = 0 by decide,betaW]; simp
  | cons e u ih =>
    have he := pu e (by simp)
    have pt := tailPos pu
    have a := balCons he (appendPos pt pv)
    rw [List.length_append, Nat.pow_add 3, ih pt] at a
    have b := congrArg (fun n => 3^v.length * n) (balCons he pt)
    rw [List.cons_append, betaW, Nat.pow_add 2]
    grind only

private theorem twosAdd (L a b : Nat) : twos L (a+b) = twos L a ++ twos L b := by
  induction a with
  | zero => simp [twos,padExits]
  | succ a ih =>
    rw [Nat.succ_add]
    unfold twos at *
    rw [padStep, padStep L a, ih, List.cons_append,List.append_assoc]

private theorem blockJoin {L a b c : Nat} (h : c ∣ bal (twos L a))
    (g : c ∣ bal (twos L b)) : c ∣ bal (twos L (a+b)) := by
  rw [twosAdd, balJoin (padPos L a) (padPos L b)]
  exact Nat.dvd_add (Nat.dvd_trans h (Nat.dvd_mul_left _ _))
    (Nat.dvd_trans g (Nat.dvd_mul_left _ _))

private theorem allBlocks {L K n x M D : Nat} {q : Price} (h : Affine L K n q x M D) :
    q.c ∣ bal (twos L n) := by
  induction h with
  | done => exact Nat.dvd_zero _
  | step _ _ _ _ _ eq slope _ ih =>
    rw [← persistent slope] at ih
    exact blockJoin (dividesBlock eq) ih

private theorem periodDiv {L b c N : Nat} (d : c ∣ bal (twos L b)) (per : b ∣ N) :
    c ∣ bal (twos L N) := by
  obtain ⟨j,rfl⟩ := per
  induction j with
  | zero => rw [Nat.mul_zero]; exact Nat.dvd_zero _
  | succ j ih => rw [Nat.mul_succ]; exact blockJoin ih d

private theorem eliminate {L K N x M D : Nat} {q : Price} (h : Affine L K (N+1) q x M D)
    (period : ∀ b, 0 < b → b ≤ K → b ∣ N) : q.c = 1 := by
  have full := allBlocks h
  have part : q.c ∣ bal (twos L N) := by
    generalize size : N+1 = n at h
    cases h with
    | done => omega
    | step hb bk _ _ _ eq _ _ => exact periodDiv (dividesBlock eq) (period _ hb bk)
  unfold twos at full
  rw [padStep,balTwo (appendPos (trainPos L) (padPos L N)),balLead L (padPos L N)] at full
  have rest := Nat.dvd_trans part (Nat.dvd_trans (Nat.dvd_mul_left _ (2^L))
    (Nat.dvd_mul_left _ 4))
  exact (q.two.mul_right (q.three.pow_right _)).eq_one_of_dvd
    ((Nat.dvd_add_iff_left rest).mpr full)

/-! ## Normalized prices after a 2 -/

private theorem afterTwo {L b x X : Nat} (hb : 0 < b) (run : Run x (twos L b) X) :
    ∀ s : Nat, 3^s ∣ X+1 → s ≤ L := by
  rw [show b = (b-1) + 1 by omega, twosAdd] at run
  obtain ⟨_,_,last⟩ := splitRun run
  have e : twos L 1 = 2 :: train L := by simp [twos,padExits]
  rw [e] at last
  obtain ⟨u,⟨_,_,_,step⟩,ones⟩ := last
  have eq := onesEq (m := L) ones
  intro s ds
  apply Nat.le_of_not_gt
  intro gt
  have d := Nat.dvd_trans (Nat.pow_dvd_pow 3 gt) ds
  have bad : 3^(L+1) ∣ 3^L * (u+1) := by
    rw [eq]
    exact Nat.dvd_trans d (Nat.dvd_mul_left _ _)
  rw [Nat.pow_succ] at bad
  have := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide)) bad
  omega

private theorem exponentFits {q : Price} {x y L : Nat}
    (supply : ∀ s : Nat, 3^s ∣ x+1 → s ≤ L) (lock : Lock q.p q.den x y) : q.s ≤ L := by
  by_cases hs : 0 < q.s
  · apply supply
    apply ((q.red3 hs).symm.pow_left q.s).dvd_of_dvd_mul_left
    rw [← show q.den * (y+1) = q.p * (x+1) from lock]
    exact Nat.dvd_trans (Nat.dvd_mul_left (3^q.s) q.c) (Nat.dvd_mul_right _ _)
  · omega

private theorem purePrice {L b : Nat} {q : Price} {v : List Nat} (hl : 0 < L)
    (hb : 0 < b) (pure : q.c = 1) (fit : q.s ≤ L) (hv : firstExit v)
    (h : Intercept L b q v) : q.den ≤ q.p := by
  have de : q.den = 3^q.s := by rw [Price.den,pure,Nat.one_mul]
  let a := 3^(L-q.s)
  have ha : 0 < a := Nat.pow_pos (by decide)
  have eq : a * q.den = 3^L := by
    unfold a
    rw [de, ← Nat.pow_add, Nat.sub_add_cancel fit]
  have op : OddN (a * q.p) := by
    have ho := q.odd
    unfold OddN at *
    unfold a
    rw [Nat.mul_mod,ho,Nat.pow_mod]
    simp
  apply Nat.le_of_mul_le_mul_left _ ha
  rw [eq]
  apply pureTwoBound L b _ v hl hb op hv
  change 3^L * bal v * 3^(twos L b).length = a * q.p * bal (twos L b) * 3^v.length
  rw [← eq]
  calc
    _ = a * (q.den * bal v * 3^(twos L b).length) := by ac_rfl
    _ = _ := by unfold Intercept at h; rw [h]; ac_rfl

private theorem entryFloor {L b : Nat} {q : Price} {v : List Nat} (hl : 0 < L)
    (hv : firstExit v) (eq : Intercept L b q v) : q.den < 9 * q.p := by
  obtain ⟨⟨a,t,rfl,ha⟩,pos⟩ := hv
  have lo := exitLower ha (tailPos (w := t) (a := a) pos)
  have hi := geomBound L b hl
  have r := (ratioBound L hl).1
  let g := 3 * 3^L - 4 * 2^L
  have low : 3^L ≤ 3 * g := by unfold g; omega
  have bd : bal (twos L b) < 6 * 3^(twos L b).length := by
    apply Nat.lt_of_mul_lt_mul_left (a := g)
    apply Nat.lt_of_lt_of_le hi
    have := Nat.mul_le_mul_right (3^(twos L b).length) low
    rw [Nat.mul_assoc 3] at this
    rw [Nat.mul_assoc 2,show g * (6 * 3^(twos L b).length) =
        6 * (g * 3^(twos L b).length) by ac_rfl]
    unfold twos at this ⊢; omega
  unfold Intercept at eq
  rw [List.length_cons,Nat.pow_succ 3 t.length] at eq
  apply Nat.lt_of_mul_lt_mul_right (a := 2 * 3^t.length * 3^(twos L b).length)
  calc
    _ = q.den * (2 * 3^t.length) * 3^(twos L b).length := by ac_rfl
    _ ≤ q.den * bal (a :: t) * 3^(twos L b).length :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lo)
    _ = _ := eq
    _ < q.p * (6 * 3^(twos L b).length) * (3^t.length * 3) :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left bd q.pos)
        (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide))
    _ = _ := by grind only

/-- If the entry price is cheap, its numerator has a factor away from 3.
    The slope preserves that property, so equality can never occur later. -/
def Sticky (q : Price) := ∀ n, ¬ q.p ∣ 3^n

private theorem cheapSticky {L b : Nat} {q : Price} {v : List Nat} (hl : 0 < L)
    (hb : 0 < b) (pure : q.c = 1) (hv : firstExit v) (eq : Intercept L b q v)
    (cheap : q.p < q.den) : Sticky q := by
  have big : L < q.s := Nat.lt_of_not_ge (fun fit =>
    Nat.not_le_of_gt cheap (purePrice hl hb pure fit hv eq))
  intro n d
  have one := ((q.red3 (by omega)).pow_right n).eq_one_of_dvd d
  have bound := entryFloor hl hv eq
  rw [one,Price.den,pure,Nat.one_mul] at bound
  have := Nat.pow_le_pow_right (by decide : 0 < 3) (show 2 ≤ q.s by omega)
  omega

private theorem stickyStep {q r : Price} {b : Nat} {v : List Nat}
    (pure : q.c = 1) (h : Slope b q r v) (hq : Sticky q) : Sticky r := by
  intro n d
  have e := h
  unfold Slope at e
  rw [show q.den = q.c * 3^q.s from rfl,pure,Nat.one_mul] at e
  apply hq (n + (betaW v - v.length) + q.s)
  rw [Nat.pow_add 3 _ q.s, Nat.pow_add 3 n]
  have div : q.p ∣ q.p * 3^b * r.den :=
    Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
  rw [e] at div
  exact Nat.dvd_trans div (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right d _) _)

/-! ## Paying for the first departure -/

private theorem payMono {q : Price} {a z : Nat} (h : z * q.den ≤ a * q.p) :
    z * q.denPay ≤ a * q.numPay := by
  unfold Price.denPay Price.numPay
  rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)

private theorem premium {q : Price} {L : Nat} (pure : q.c = 1) (fit : q.s ≤ L)
    (base : q.den ≤ q.p) (hq : Sticky q) :
    (3^L + 1) * q.denPay ≤ 3^L * q.numPay := by
  have ne : q.p ≠ q.den := by
    intro e
    apply hq q.s
    rw [e,Price.den,pure,Nat.one_mul]
    exact Nat.dvd_refl _
  have bound : q.den ≤ 3^L := by
    rw [Price.den,pure,Nat.one_mul]
    exact Nat.pow_le_pow_right (by decide) fit
  apply payMono
  have h := Nat.mul_le_mul_left (3^L) (show q.den + 1 ≤ q.p by omega)
  rw [Nat.mul_add, Nat.mul_one] at h
  rw [Nat.add_mul,Nat.one_mul]
  omega

private theorem growProduct {a t d p D M : Nat} (ha : 0 < a)
    (edge : (a+1)*d ≤ a*p) (tail : (a+t)*D ≤ a*M) :
    (a+(t+1)) * (d*D) ≤ a * (p*M) := by
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    _ = (a * (a+(t+1))) * (d*D) := by ac_rfl
    _ ≤ ((a+1)*(a+t)) * (d*D) := by
      apply Nat.mul_le_mul_right
      rw [show (a+1)*(a+t) = a * (a+(t+1)) + t by grind only]
      exact Nat.le_add_right _ _
    _ = ((a+1)*d) * ((a+t)*D) := by ac_rfl
    _ ≤ (a*p) * (a*M) := Nat.mul_le_mul edge tail
    _ = _ := by ac_rfl

private theorem tailProduct {L K n x M D : Nat} {q : Price} (hl : 0 < L) (hk : 0 < K)
    (h : Affine L K n q x M D) (pure : q.c = 1)
    (supply : ∀ s : Nat, 3^s ∣ x+1 → s ≤ L)
    (t : Nat) (room : t*K ≤ n) (sticky : 0 < t → Sticky q) :
    (3^L + t) * D ≤ 3^L * M := by
  induction h generalizing t with
  | done =>
    have := Nat.le_mul_of_pos_right t hk
    have e : t = 0 := by omega
    rw [e,Nat.add_zero]
    exact Nat.le_refl _
  | @step b n x X y M D q r v hb bk run lock hv eq slope rest ih =>
    have fit := exponentFits supply lock
    have base := purePrice hl hb pure fit hv eq
    have next := (persistent slope).symm.trans pure
    have avail := afterTwo hb run
    cases t with
    | zero =>
      have bound := ih next avail 0 (by simp) (by omega)
      rw [Nat.add_zero] at bound ⊢
      have le := Nat.le_of_mul_le_mul_left bound (Nat.pow_pos (by decide))
      have edge : q.denPay ≤ q.numPay := by
        simpa using payMono (q := q) (a := 1) (z := 1) (by simpa using base)
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul edge le)
    | succ t =>
      have hq := sticky (Nat.succ_pos _)
      rw [Nat.succ_mul] at room
      have tail := ih next avail t (by omega) (fun _ => stickyStep pure slope hq)
      exact growProduct (Nat.pow_pos (by decide)) (premium pure fit base hq) tail

private theorem paid {L K n x M D : Nat} {q : Price} (hl : 0 < L) (hk : 0 < K)
    (h : Affine L K n q x M D) (pure : q.c = 1) (room : K + 8*3^L*K ≤ n) : D ≤ M := by
  cases h with
  | done => omega
  | @step b n x X y M D q r v hb bk run lock hv eq slope rest =>
    have next := (persistent slope).symm.trans pure
    have tail := tailProduct hl hk rest next (afterTwo hb run)
    by_cases cheap : q.p < q.den
    · have hq := cheapSticky hl hb pure hv eq cheap
      have bound := tail (8*3^L) (by omega) (fun _ => stickyStep pure slope hq)
      have gain : 9 * D ≤ M := by
        apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := L) (by decide : 0 < 3))
        rw [show 3^L * (9 * D) = (3^L + 8*3^L) * D by grind only]
        exact bound
      have guard : q.denPay ≤ 9 * q.numPay := by
        simpa using payMono (q := q) (z := 1) (a := 9)
          (by rw [Nat.one_mul]; exact Nat.le_of_lt (entryFloor hl hv eq))
      calc
        _ ≤ 9 * q.numPay * D := Nat.mul_le_mul_right D guard
        _ = q.numPay * (9 * D) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ gain
    · have bound := tail 0 (by simp) (by omega)
      rw [Nat.add_zero] at bound
      have le := Nat.le_of_mul_le_mul_left bound (Nat.pow_pos (by decide))
      have edge : q.denPay ≤ q.numPay := by
        simpa using payMono (q := q) (a := 1) (z := 1) (by simp; omega)
      exact Nat.mul_le_mul edge le

private theorem commonPeriod (K : Nat) :
    ∃ m : Nat, 0 < m ∧ ∀ b, 0 < b → b ≤ K → b ∣ m := by
  induction K with
  | zero => exact ⟨1,by decide,by intros; omega⟩
  | succ K ih =>
    obtain ⟨m,hm,h⟩ := ih
    refine ⟨m*(K+1), Nat.mul_pos hm (Nat.succ_pos _), ?_⟩
    intro b hb bk
    by_cases e : b = K+1
    · rw [e]; exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_trans (h b hb (by omega)) (Nat.dvd_mul_right _ _)

/-- For any required minimum prefix length, take N twos followed by S = [2].
    No restriction on the number of states, visitor lengths or departure lags. -/
theorem uniformAffineNoGo289 (L K : Nat) (hl : 0 < L) (hk : 0 < K) (minimum : Nat) :
    ∃ N : Nat, minimum ≤ N ∧
      ∀ (q : Price) (x M D : Nat), Affine L K (N+1) q x M D → D ≤ M := by
  obtain ⟨m,hm,period⟩ := commonPeriod K
  let w := minimum + (K + 8*3^L*K)
  have size : minimum + (K + 8*3^L*K) ≤ m*w := Nat.le_mul_of_pos_left w hm
  refine ⟨m*w,by omega,?_⟩
  intro q x M D h
  have pure := eliminate h (fun b hb bk => Nat.dvd_trans (period b hb bk) (Nat.dvd_mul_right _ _))
  exact paid hl hk h pure (by omega)


/-! ## Nonvacuity of the obstruction -/

private theorem liftTwo (a r m : Nat) (ha : OddN a) :
    ∃ x z, a*x + r = 2^m * z := by
  induction m with
  | zero => exact ⟨0,r,by simp⟩
  | succ m ih =>
    obtain ⟨x,z,e⟩ := ih
    rw [Nat.pow_succ]
    by_cases h : z % 2 = 0
    · refine ⟨x,z/2,?_⟩
      rw [e,Nat.mul_assoc,show 2 * (z/2) = z by omega]
    · unfold OddN at ha
      refine ⟨x+2^m,(z+a)/2,?_⟩
      rw [Nat.mul_assoc (2^m), show 2 * ((z+a)/2) = z+a by omega,
          Nat.mul_add (2^m), ← e, Nat.mul_add a]
      ac_rfl

private theorem actualRun {w : List Nat} (hw : Positive w) : ∃ x z, Run x w z := by
  have ha : OddN (3^w.length) := by unfold OddN; rw [Nat.pow_mod]; simp
  obtain ⟨x,z,e⟩ := liftTwo _ (rW w) (betaW w) ha
  by_cases h : OddN z
  · exact ⟨x,z,realize h hw e⟩
  · have ho : OddN (z+3^w.length) := by unfold OddN at *; omega
    refine ⟨x+2^betaW w,_,realize ho hw ?_⟩
    rw [Nat.mul_add (2^betaW w), ← e, Nat.mul_add (3^w.length)]
    ac_rfl

def unitPrice : Price :=
  ⟨1,1,0,0,by unfold OddN; decide,by decide,by decide,by decide,by decide,by decide⟩

private theorem copyRun {L K n x X : Nat} (hk : 0 < K) (run : Run x (twos L n) X) :
    Affine L K n unitPrice x 1 1 := by
  induction n generalizing x with
  | zero => exact .done _ _
  | succ n ih =>
    rw [Nat.add_comm n 1,twosAdd] at run
    obtain ⟨t,edge,later⟩ := splitRun run
    have shape : twos L 1 = 2 :: train L := by simp [twos,padExits]
    have hv : firstExit (twos L 1) := ⟨⟨2,train L,shape,by decide⟩,padPos L 1⟩
    have slope : Slope 1 unitPrice unitPrice (twos L 1) := by
      unfold Slope
      rw [shape,betaW,trainBeta,List.length_cons,trainLen,show 2+L-(L+1) = 1 by omega]
    rw [Nat.add_comm n 1]
    exact .step (q := unitPrice) (y := x) (by decide : 0 < 1) hk edge rfl hv rfl slope (ih later)

/-- Every host length admits an actual run, attaining the bound with a lock per exit. -/
theorem identitySchedule (L K n : Nat) (hk : 0 < K) :
    ∃ x X, Run x (twos L n) X ∧ Affine L K n unitPrice x 1 1 := by
  obtain ⟨x,X,run⟩ := actualRun (padPos L n)
  exact ⟨x,X,run,copyRun hk run⟩


/-- A lock priced at the departure rate becomes the normalized lock used in
    Affine after the host traverses its k leading ones. -/
theorem normalizeLock (q : Price) {x t y : Nat} (run : Run x (train q.k) t)
    (lock : Lock q.numPay q.denPay x y) : Lock q.p q.den t y := by
  unfold Lock Price.numPay Price.denPay at lock
  unfold Lock
  apply Nat.mul_left_cancel (Nat.pow_pos (n := q.k) (by decide : 0 < 2))
  calc
    _ = q.den * 2^q.k * (y+1) := by ac_rfl
    _ = q.p * (3^q.k * (x+1)) := by rw [lock]; ac_rfl
    _ = _ := by rw [onesEq run]; ac_rfl

theorem paymentPositive {L K n x M D : Nat} {q : Price} (h : Affine L K n q x M D) :
    0 < M ∧ 0 < D := by
  induction h with
  | done => decide
  | @step _ _ _ _ _ _ _ q _ _ _ _ _ _ _ _ _ _ ih =>
    exact ⟨Nat.mul_pos (Nat.mul_pos q.pos (Nat.pow_pos (by decide))) ih.1,
      Nat.mul_pos (Nat.mul_pos q.dpos (Nat.pow_pos (by decide))) ih.2⟩

end GtCover289
