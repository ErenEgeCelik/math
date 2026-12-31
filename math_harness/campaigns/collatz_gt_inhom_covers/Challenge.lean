/- Frozen standalone challenge for Campaign #14 (collatz_gt_inhom_covers).
   Built on frozen GrowingTrainsV2 definitions; 15 non-vacuous targets (critic-repaired highFinite & composedEightFinite). -/
import Std

/- Frozen statement and definition snapshot. Proofs are retained for standalone checking. -/
namespace GrowingTrainsV2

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

/-- The supply of j ones may be the beginning of g, it is never counted twice. -/
def RidesPair (p d f j : Nat) (h g u v : List Nat) : Prop :=
  ∀ {m x t Z X R : Nat}, d ∣ x+1 →
    Run x (List.replicate m 1) t → Run t h Z → Run Z (List.replicate j 1) R → Run Z g X →
    ∃ y w z Y, OddN y ∧ 0 < y ∧ Lock p d x y ∧
      Run y (List.replicate m 1) w ∧ Lock p d t w ∧
      Run w u z ∧ Lock p (f * 2^j) Z z ∧ OddN z ∧ 0 < z ∧
      Run z v Y ∧ Lock p d X Y ∧ OddN Y ∧ 0 < Y

theorem pairOfCert {p d f j : Nat} {h g u v : List Nat}
    (a : Cert p d f j h u) (b : Cert p (f * 2^j) d 0 g v) :
    RidesPair p d f j h g u v := by
  intro m x t Z X R dx shared left more right
  have cop := b.2.2.1
  have dt : d ∣ t+1 := by
    apply (cop.pow_right m).dvd_of_dvd_mul_left
    rw [← onesEq shared]
    exact Nat.dvd_trans dx (Nat.dvd_mul_left _ _)
  have ot := (oddEnds left).1
  have oX := (oddEnds right).2
  obtain ⟨y,oy,py,ly⟩ := start a.1 cop dx
    (Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 0+1 ≤ m+1 by omega)) (onesDiv shared))
  obtain ⟨w,ow,_,lw⟩ := start (k := 0) a.1 cop dt (by unfold OddN at ot; change 2 ∣ t+1; omega)
  simp only [Nat.pow_zero, Nat.mul_one] at ly lw
  obtain ⟨z,oz,pz,lz,rz⟩ := macroRelock a left lw (onesDiv more)
  obtain ⟨Y,oY,pY,lY,rY⟩ := macroRelock b right lz (by unfold OddN at oX; change 2 ∣ X+1; omega)
  simp only [Nat.pow_zero, Nat.mul_one] at lY
  exact ⟨y,w,z,Y,oy,py,ly,common a.2.1 shared ly lw ow,lw,rz,lz,oz,pz,rY,lY,oY,pY⟩

def train (m : Nat) := List.replicate m 1
def g9 := [9] ++ train 8 ++ [9] ++ train 6
def u9 := [2,1,1,2,1,1,1,4]
def v9 := [6,1,1,1,1,2,4,1,1,1,1,1,1,1,2,1,1,1,2,2]
def g8 := [8] ++ train 7 ++ [8] ++ train 3 ++ [8] ++ train 8
def u8 := [3,1,1,1,1,1,1,2,2,3]
def v8 := [5,1,5,1,1,2,2,2,1,1,1,2,2,1,1,1,2,1,1,1,1,1,2,1,1,2]

set_option maxRecDepth 4096 in
theorem ride299 : RidesPair 7067 2187 2187 4 (2 :: train 7) (train 4 ++ g9) u9 v9 := by
  apply pairOfCert <;> unfold Cert <;> decide

set_option maxRecDepth 4096 in
theorem ride299Async : RidesPair 7067 2187 177147 0 (2 :: train 11) g9 u9 v9 := by
  apply pairOfCert <;> unfold Cert <;> decide

set_option maxRecDepth 4096 in
theorem ride2888 : RidesPair 31459 6561 6561 5 (2 :: train 9) (train 5 ++ g8) u8 v8 := by
  apply pairOfCert <;> unfold Cert <;> decide

set_option maxRecDepth 4096 in
theorem ride2888Async : RidesPair 31459 6561 1594323 0 (2 :: train 14) g8 u8 v8 := by
  apply pairOfCert <;> unfold Cert <;> decide

/-! ## Composing tiles -/

private theorem runJoin {x y z : Nat} {a b : List Nat} (ha : Run x a y) (hb : Run y b z) :
    Run x (a ++ b) z := by
  induction a generalizing x with
  | nil => obtain ⟨rfl,_⟩ := ha; exact hb
  | cons e a ih =>
    obtain ⟨u,s,r⟩ := ha
    exact ⟨u,s,ih r⟩

/-- The host supplies actual segment boundaries. A tile resets the same state. -/
inductive Tiled (p d : Nat) : Nat → List Nat → List Nat → Nat → Prop where
  | nil {x : Nat} : OddN x → Tiled p d x [] [] x
  | shared {m x z : Nat} : Run x (List.replicate m 1) z →
      Tiled p d x (List.replicate m 1) (List.replicate m 1) z
  | piece {x z : Nat} {h v : List Nat} : Run x h z → OddN z →
      h.length = v.length → betaW h = betaW v → Cert p d d 0 h v → Tiled p d x h v z
  | join {x t z : Nat} {a b u v : List Nat} :
      Tiled p d x a u t → Tiled p d t b v z → Tiled p d x (a ++ b) (u ++ v) z

private theorem betaJoin (a b : List Nat) : betaW (a ++ b) = betaW a + betaW b := by
  induction a with
  | nil => simp [betaW]
  | cons e a ih => simp [betaW, ih, Nat.add_assoc]

theorem tileTransfer {p d x z : Nat} {h v : List Nat} (hp : 0 < p) (hd : 0 < d)
    (cop : Nat.Coprime d 2) (red : Nat.Coprime d p) (path : Tiled p d x h v z) :
    Run x h z ∧ h.length = v.length ∧ betaW h = betaW v ∧
    ∀ y, OddN y → Lock p d x y → ∃ t, OddN t ∧ 0 < t ∧ Lock p d z t ∧ Run y v t := by
  induction path with
  | nil ox =>
    refine ⟨⟨rfl,ox⟩,rfl,rfl,?_⟩
    intro y oy ly
    exact ⟨y,oy,by unfold OddN at oy; omega,ly,rfl,oy⟩
  | @shared m x z trainRun =>
    refine ⟨trainRun,rfl,rfl,?_⟩
    intro y oy ly
    have dx : d ∣ x+1 := by
      apply red.dvd_of_dvd_mul_left
      rw [← show d * (y+1) = p * (x+1) from ly]
      exact Nat.dvd_mul_right _ _
    have dz : d ∣ z+1 := by
      apply (cop.pow_right m).dvd_of_dvd_mul_left
      rw [← onesEq trainRun]
      exact Nat.dvd_trans dx (Nat.dvd_mul_left _ _)
    have oz := (oddEnds trainRun).2
    obtain ⟨t,ot,pt,lt⟩ := start (k := 0) hp cop dz (by unfold OddN at oz; change 2 ∣ z+1; omega)
    simp only [Nat.pow_zero, Nat.mul_one] at lt
    exact ⟨t,ot,pt,lt,common hd trainRun ly lt ot⟩
  | piece run oz len sum cert =>
    refine ⟨run,len,sum,?_⟩
    intro y _ ly
    obtain ⟨t,ot,pt,lt,rt⟩ := macroRelock cert run ly (by unfold OddN at oz; change 2 ∣ _+1; omega)
    simp only [Nat.pow_zero, Nat.mul_one] at lt
    exact ⟨t,ot,pt,lt,rt⟩
  | join _ _ ih1 ih2 =>
    obtain ⟨r1,l1,b1,f1⟩ := ih1
    obtain ⟨r2,l2,b2,f2⟩ := ih2
    refine ⟨runJoin r1 r2, by simp only [List.length_append,l1,l2],
      by rw [betaJoin,betaJoin,b1,b2],?_⟩
    intro y oy ly
    obtain ⟨w,ow,_,lw,rw'⟩ := f1 y oy ly
    obtain ⟨t,ot,pt,lt,rt⟩ := f2 w ow lw
    exact ⟨t,ot,pt,lt,runJoin rw' rt⟩

theorem mixedSeven {x z : Nat} {a : Nat} (run : Run x [2,1,a,1,1] z)
    (ha : a = 8 ∨ a = 9) :
    Tiled 7 9 x [2,1,a,1,1] [4,4,1,if a = 8 then 2 else 4,if a = 8 then 2 else 1] z := by
  have oz := (oddEnds run).2
  rcases ha with rfl | rfl
  · exact .piece run oz rfl rfl (by unfold Cert; decide)
  · exact .piece run oz rfl rfl (by unfold Cert; decide)

/-! ## Moving the final extra halving -/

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

/-- With a leading gap at least two the shifted constant is 2 modulo 4. -/
private theorem halfOdd {a : Nat} {t : List Nat} (ha : 2 ≤ a)
    (pos : ∀ i ∈ a :: t, 0 < i) :
    ∃ d, 2 ^ betaW (a :: t) + rW (a :: t) = 3 ^ (a :: t).length + d*2 ∧ OddN d := by
  have bound := weightBound pos
  have odd : 3 ^ t.length % 2 = 1 := by rw [Nat.pow_mod]; simp
  have four : 4 ∣ 2^a * (2^betaW t + rW t) :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 ha) (Nat.dvd_mul_right _ _)
  obtain ⟨k,hk⟩ := four
  refine ⟨bal (a :: t) / 2, ?_⟩
  unfold bal OddN
  simp only [betaW, rW, List.length_cons, Nat.pow_add, Nat.pow_succ] at bound ⊢
  rw [Nat.add_left_comm, ← Nat.mul_add, hk] at bound
  rw [Nat.add_left_comm, ← Nat.mul_add, hk]
  omega

private theorem extraDelta (w : List Nat) {e : Nat} (he : 2 ≤ e) :
    rW (w ++ [e,1]) = rW (w ++ [e-1,2]) + 2 ^ (betaW w + (e-1)) := by
  induction w with
  | nil =>
    have eq : 2^e = 2^(e-1) * 2 := by
      rw [← Nat.pow_succ, show (e-1).succ = e by omega]
    simp [rW, betaW, eq]
    omega
  | cons a w ih =>
    simp only [List.cons_append, rW, List.length_append, List.length_cons, betaW]
    rw [ih, Nat.mul_add, Nat.add_assoc a, Nat.pow_add 2 a]
    exact (Nat.add_assoc _ _ _).symm

private theorem oddCoprime {p : Nat} (op : OddN p) : Nat.Coprime p 2 := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, show p % 2 = 1 from op]
  exact Nat.gcd_one_left _

/-- Moving one halving to the last gap gives a reduced price below one.
    Each repetition may have its own common train, including the empty train. -/
theorem finalExtra {w h v : List Nat} {e : Nat}
    (first : ∃ a t, w = a :: t ∧ 2 ≤ a) (pos : ∀ i ∈ w, 0 < i) (he : 2 ≤ e)
    (hh : h = w ++ [e,1]) (hv : v = w ++ [e-1,2]) :
    ∃ p d : Nat, 2*d = bal h ∧ 2*p = bal v ∧ 0 < p ∧ p < d ∧
      OddN p ∧ OddN d ∧ Nat.Coprime p d ∧ d-p = 2^(betaW w + e - 2) ∧
      Transfers p d h v ∧ ∀ ms, Transfers p d (itinerary h ms) (itinerary v ms) := by
  have ph : ∀ i ∈ h, 0 < i := by
    intro i hi
    simp [hh] at hi
    rcases hi with hi | rfl | rfl
    · exact pos i hi
    · omega
    · decide
  have pv : ∀ i ∈ v, 0 < i := by
    intro i hi
    simp [hv] at hi
    rcases hi with hi | rfl | rfl
    · exact pos i hi
    · omega
    · decide
  have len : h.length = v.length := by simp [hh,hv]
  have sum : betaW h = betaW v := by rw [hh,hv,betaJoin,betaJoin]; simp only [betaW]; omega
  have delta : rW h = rW v + 2^(betaW w + e - 2) * 2 := by
    rw [hh,hv,extraDelta w he,← Nat.pow_succ,show (betaW w + e - 2).succ = betaW w + (e-1) by omega]
  obtain ⟨a,t,rfl,ha⟩ := first
  subst h v
  obtain ⟨d,dh,od⟩ := halfOdd (t := t ++ [e,1]) ha ph
  obtain ⟨p,dv,op⟩ := halfOdd (t := t ++ [e-1,2]) ha pv
  have gap : d = p + 2^(betaW (a :: t) + e - 2) := by
    simp only [List.cons_append] at sum len delta
    rw [sum,len,delta] at dh
    omega
  have hp : 0 < p := by unfold OddN at op; omega
  have lt : p < d := by rw [gap]; exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))
  have red : Nat.Coprime p d := by
    rw [gap,Nat.coprime_iff_gcd_eq_one,Nat.gcd_self_add_right]
    exact ((oddCoprime op).pow_right _).gcd_eq_one
  have step := @fixedTransfer p d 2 _ _ hp (Nat.lt_trans hp lt) (oddCoprime od) pv len sum dh dv
  refine ⟨p,d,?_,?_,hp,lt,op,od,red,by omega,step,repeatTransfer hp (Nat.lt_trans hp lt) (oddCoprime od) step⟩
  · simp only [List.cons_append,bal,dh]; omega
  · simp only [List.cons_append,bal,dv]; omega

/-! ## Cofinal matches and rational cuts -/

/-- A full positive odd orbit with its accumulated gap sum. -/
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

private theorem scoreStep (X : Orbit) (i : Nat) : 3 * top X i ≤ top X (i+1) := by
  have h2 : 2 ≤ 2 ^ X.e i := Nat.pow_le_pow_right (by decide : 0 < 2) (X.gap i)
  have hs := X.step i
  have h : 3 * (X.x i + 1) ≤ 2 ^ X.e i * (X.x (i+1) + 1) := by
    rw [Nat.mul_add (2 ^ X.e i), Nat.mul_one]
    omega
  unfold top
  rw [X.accum, Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm 3]
  exact Nat.mul_le_mul_left _ h

private theorem hitMono {X : Orbit} {a b i j : Nat} (h : Hit X a b i) (ij : i ≤ j) :
    Hit X a b j := by
  unfold Hit at *
  induction ij with
  | refl => exact h
  | @step k _ ih =>
    calc
      a * 3^(k+1) = 3 * (a * 3^k) := by rw [Nat.pow_succ]; ac_rfl
      _ < 3 * (b * top X k) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = b * (3 * top X k) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left b (scoreStep X k)

private theorem matchedHit {X Y : Orbit} {P C i j : Nat}
    (hc : 0 < C) (m : Matched X Y P C i j) (a b : Nat) :
    Hit Y a b j ↔ Hit X (a*C) (b*P) i := by
  unfold Matched at m
  unfold Hit
  have hl : (C * 3^i) * (a * 3^j) = 3^j * (a*C * 3^i) := by ac_rfl
  have hr : (C * 3^i) * (b * top Y j) = 3^j * (b*P * top X i) := by
    calc
      _ = b * (C * (top Y j * 3^i)) := by ac_rfl
      _ = _ := by rw [m]; ac_rfl
  constructor
  · intro h
    have t := Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos hc (Nat.pow_pos (n := i) (by decide : 0 < 3)))
    rw [hl, hr] at t
    exact Nat.lt_of_mul_lt_mul_left t
  · intro h
    have t := Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (n := j) (by decide : 0 < 3))
    rw [← hl, ← hr] at t
    exact Nat.lt_of_mul_lt_mul_left t

/-- Entire lower cuts, even when the supremum is infinite. -/
theorem infiniteRideScoreTransfer {X Y : Orbit} {P C : Nat}
    (hc : 0 < C) (h : InfiniteRide X Y P C) (a b : Nat) :
    Below Y a b ↔ Below X (a*C) (b*P) := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨i,j,_,hj,m⟩ := h n
    exact ⟨i, (matchedHit hc m a b).mp (hitMono hn hj)⟩
  · rintro ⟨n, hn⟩
    obtain ⟨i,j,hi,_,m⟩ := h n
    exact ⟨j, (matchedHit hc m a b).mpr (hitMono hn hi)⟩

private theorem peak (f : Nat → Prop) (hf : f 0) (u : Nat) :
    ∃ k, f k ∧ k ≤ u ∧ ∀ t, f t → t ≤ u → t ≤ k := by
  induction u with
  | zero => exact ⟨0, hf, Nat.le_refl _, fun _ _ h => h⟩
  | succ u ih =>
    by_cases h : f (u+1)
    · exact ⟨u+1, h, Nat.le_refl _, fun _ _ ht => ht⟩
    · obtain ⟨k,hk,hu,hm⟩ := ih
      refine ⟨k,hk,by omega,?_⟩
      intro t ht htu
      have ne : t ≠ u+1 := fun he => h (he ▸ ht)
      exact hm t ht (by omega)

/-- A single rational separates every visitor score from all sufficiently late host scores. -/
theorem infiniteRideStrict {X Y : Orbit} {P C : Nat} (hp : 0 < P) (cheap : P < C)
    (h : InfiniteRide X Y P C) (fin : BoundedScore X) :
    ∃ k n : Nat, (∀ j, P * top Y j ≤ k * 3^j) ∧ (∀ i, n ≤ i → k * 3^i < P * top X i) := by
  obtain ⟨K, hK⟩ := fin
  have bound : ∀ t, Below X t P → t ≤ P*K := by
    rintro t ⟨i,hi⟩
    have g := Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left P (hK i))
    rw [← Nat.mul_assoc] at g
    exact Nat.le_of_mul_le_mul_right (Nat.le_of_lt g) (Nat.pow_pos (by decide))
  have h1 : P < P * top X 0 := by
    have hx := X.odd 0
    have ht : 1 < top X 0 := by unfold top; rw [X.base, Nat.pow_zero, Nat.one_mul]; omega
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left ht hp
  have hP : Below X P P := ⟨0, by unfold Hit; simpa using h1⟩
  have h0 : Below X 0 P := ⟨0, by unfold Hit; simp; omega⟩
  obtain ⟨k,hk,_,hm⟩ := peak (fun t => Below X t P) h0 (P*K)
  have pk := hm P hP (bound P hP)
  obtain ⟨n, hn⟩ := hk
  refine ⟨k, n, ?_, fun i hi => hitMono hn hi⟩
  intro j
  apply Nat.le_of_not_gt
  intro hj
  obtain ⟨i,hi⟩ := (infiniteRideScoreTransfer (by omega : 0 < C) h k P).mp ⟨j,hj⟩
  have le : P * (k+1) ≤ k*C := by
    have t := Nat.mul_le_mul_left k (show P+1 ≤ C by omega)
    rw [Nat.mul_add, Nat.mul_one] at t
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm P k]
    omega
  have ht : Below X (k+1) P := by
    refine ⟨i, ?_⟩
    unfold Hit at hi ⊢
    have g := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (3^i) le) hi
    rw [Nat.mul_assoc, Nat.mul_assoc P P] at g
    exact Nat.lt_of_mul_lt_mul_left g
  have := hm (k+1) ht (bound _ ht)
  omega

/-- Exact balance at a lock, allowing different cumulative gaps and step counts. -/
theorem clockMatch {X Y : Orbit} {P C p c i j : Nat} (hc : 0 < c)
    (lock : c * (Y.x j + 1) = p * (X.x i + 1))
    (clock : C * 2^Y.B j * 3^i * p = P * 2^X.B i * 3^j * c) :
    Matched X Y P C i j := by
  unfold Matched top
  apply Nat.mul_left_cancel hc
  calc
    _ = C * 2^Y.B j * 3^i * (c * (Y.x j + 1)) := by ac_rfl
    _ = C * 2^Y.B j * 3^i * p * (X.x i + 1) := by rw [lock, Nat.mul_assoc _ p]
    _ = _ := by rw [clock]; ac_rfl

theorem delayedJoinStrictIff {X Y : Orbit} {P C i j : Nat} (hc : 0 < C)
    (m : Matched X Y P C i j) :
    top Y j * 3^i < top X i * 3^j ↔ P < C := by
  unfold Matched at m
  have pos : 0 < top X i * 3^j := Nat.mul_pos
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)) (Nat.pow_pos (by decide))
  constructor
  · intro h
    have g := Nat.mul_lt_mul_of_pos_left h hc
    rw [m] at g
    exact Nat.lt_of_mul_lt_mul_right g
  · intro h
    have g := Nat.mul_lt_mul_of_pos_right h pos
    rw [← m] at g
    exact Nat.lt_of_mul_lt_mul_left g

/-! ## Schedules and composition -/

/-- The four increments are host steps, visitor steps, host gaps, visitor gaps. -/
structure Schedule (X Y : Orbit) where
  i : Nat → Nat
  j : Nat → Nat
  p : Nat → Nat
  c : Nat → Nat
  start : j 0 = 0
  pos : ∀ t, 0 < c t
  lock : ∀ t, c t * (Y.x (j t) + 1) = p t * (X.x (i t) + 1)
  advance : ∀ t, ∃ h v b d : Nat, 0 < h ∧ 0 < v ∧
    i (t+1) = i t + h ∧ j (t+1) = j t + v ∧
    X.B (i (t+1)) = X.B (i t) + b ∧ Y.B (j (t+1)) = Y.B (j t) + d ∧
    p (t+1) * c t * 2^d * 3^h = p t * c (t+1) * 2^b * 3^v

theorem scheduleRide {X Y : Orbit} (s : Schedule X Y) :
    InfiniteRide X Y (s.p 0 * 3^(s.i 0)) (s.c 0 * 2^(X.B (s.i 0))) := by
  let P := s.p 0 * 3^(s.i 0)
  let C := s.c 0 * 2^(X.B (s.i 0))
  have inv : ∀ t, t ≤ s.i t ∧ t ≤ s.j t ∧
      C * 2^Y.B (s.j t) * 3^(s.i t) * s.p t =
      P * 2^X.B (s.i t) * 3^(s.j t) * s.c t := by
    intro t
    induction t with
    | zero =>
      refine ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
      unfold C P
      simp only [s.start, Y.base, Nat.pow_zero, Nat.mul_one]
      ac_rfl
    | succ t ih =>
      obtain ⟨h,v,b,d,hh,hv,ei,ej,eb,ed,bal⟩ := s.advance t
      obtain ⟨hi,hj,price⟩ := ih
      refine ⟨by omega,by omega,?_⟩
      rw [eb, ed, ei, ej, Nat.pow_add 2, Nat.pow_add 2, Nat.pow_add 3, Nat.pow_add 3]
      apply Nat.mul_left_cancel (s.pos t)
      calc
        _ = C * 2^Y.B (s.j t) * 3^(s.i t) * (s.p (t+1) * s.c t * 2^d * 3^h) := by ac_rfl
        _ = (C * 2^Y.B (s.j t) * 3^(s.i t) * s.p t) * s.c (t+1) * 2^b * 3^v := by
          rw [bal]; ac_rfl
        _ = _ := by rw [price]; ac_rfl
  intro n
  obtain ⟨i,j,clock⟩ := inv n
  exact ⟨s.i n, s.j n, i, j, clockMatch (s.pos n) (s.lock n) clock⟩

theorem scheduleStrict {X Y : Orbit} (s : Schedule X Y)
    (hp : 0 < s.p 0) (budget : s.p 0 * 3^(s.i 0) < s.c 0 * 2^(X.B (s.i 0)))
    (fin : BoundedScore X) :
    ∃ k n : Nat, (∀ j, (s.p 0 * 3^(s.i 0)) * top Y j ≤ k * 3^j) ∧
      (∀ i, n ≤ i → k * 3^i < (s.p 0 * 3^(s.i 0)) * top X i) :=
  infiniteRideStrict (Nat.mul_pos hp (Nat.pow_pos (by decide))) budget (scheduleRide s) fin

/-- A product is justified across a chain of distinct comparisons. -/
inductive Comparison : Orbit → Orbit → List Nat → List Nat → Prop where
  | refl (X : Orbit) : Comparison X X [] []
  | link {X Y Z : Orbit} {P C : Nat} {ps cs : List Nat} :
      0 < C → InfiniteRide X Y P C → Comparison Y Z ps cs →
      Comparison X Z (P :: ps) (C :: cs)

theorem productTransfer {X Y : Orbit} {ps cs : List Nat}
    (h : Comparison X Y ps cs) (a b : Nat) :
    Below Y a b ↔ Below X (a * cs.prod) (b * ps.prod) := by
  induction h with
  | refl => simp
  | @link X Y Z P C ps cs hc h _ ih =>
    rw [ih, infiniteRideScoreTransfer hc h, List.prod_cons, List.prod_cons,
        Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm cs.prod C, Nat.mul_comm ps.prod P]

/-! ## Escape and the conditional minimum -/

def raw (X : Orbit) (i : Nat) := 2^X.B i * X.x i
def Escapes (X : Orbit) := ∀ M : Nat, ∃ n, ∀ i, n ≤ i → M < X.x i

private theorem rawStep (X : Orbit) (i : Nat) :
    raw X (i+1) = 3 * raw X i + 2^X.B i := by
  unfold raw
  rw [X.accum, Nat.pow_add, Nat.mul_assoc, ← X.step i, Nat.mul_add,
      Nat.mul_one, Nat.mul_left_comm _ 3]

private theorem rawMono {X : Orbit} {a b n i : Nat} (h : a * 3^n ≤ b * raw X n) (hi : n ≤ i) :
    a * 3^i ≤ b * raw X i := by
  induction hi with
  | refl => exact h
  | @step i _ ih =>
    rw [Nat.pow_succ, rawStep, Nat.mul_add]
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    calc
      _ = 3 * (a * 3^i) := by ac_rfl
      _ ≤ 3 * (b * raw X i) := Nat.mul_le_mul_left _ ih
      _ = _ := by ac_rfl

/-- A visit to x ≤ M raises the unshifted score by at least 1/(3*(M+1)).
    A maximal attained grid level therefore excludes all such late visits. -/
theorem boundedEscapes {X : Orbit} (fin : BoundedScore X) : Escapes X := by
  obtain ⟨K,hK⟩ := fin
  intro M
  let Q := 3*(M+1)
  let f := fun k : Nat => ∃ i : Nat, k * 3^i ≤ Q * raw X i
  have bound : ∀ k, f k → k ≤ Q*K := by
    rintro k ⟨i,hi⟩
    have le : raw X i ≤ top X i := Nat.mul_le_mul_left _ (Nat.le_succ _)
    have g := Nat.le_trans hi (Nat.mul_le_mul_left Q (Nat.le_trans le (hK i)))
    rw [← Nat.mul_assoc] at g
    exact Nat.le_of_mul_le_mul_right g (Nat.pow_pos (by decide))
  obtain ⟨k,⟨n,hn⟩,_,hm⟩ := peak f ⟨0,by simp⟩ (Q*K)
  refine ⟨n, ?_⟩
  intro i hi
  apply Nat.lt_of_not_ge
  intro small
  have init : 1 * 3^0 ≤ 1 * raw X 0 := by
    have h := X.odd 0
    simp only [raw, X.base, Nat.pow_zero, Nat.one_mul]
    omega
  have lo := rawMono init (Nat.zero_le i)
  rw [Nat.one_mul, Nat.one_mul] at lo
  have inc : 3^(i+1) ≤ Q * 2^X.B i := by
    calc
      _ = 3 * 3^i := Nat.pow_succ'
      _ ≤ 3 * raw X i := Nat.mul_le_mul_left 3 lo
      _ ≤ 3 * (2^X.B i * (M+1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by unfold Q; ac_rfl
  have fk : f (k+1) := by
    refine ⟨i+1, ?_⟩
    rw [Nat.add_mul, Nat.one_mul, rawStep, Nat.mul_add Q]
    apply Nat.add_le_add _ inc
    calc
      _ = 3 * (k * 3^i) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ 3 * (Q * raw X i) := Nat.mul_le_mul_left 3 (rawMono hn hi)
      _ = _ := by ac_rfl
  have := hm _ fk (bound _ fk)
  omega

theorem visitorEscapes {X Y : Orbit} {P C : Nat} (hp : 0 < P) (cheap : P < C)
    (h : InfiniteRide X Y P C) (fin : BoundedScore X) : Escapes Y := by
  obtain ⟨k,_,bound,_⟩ := infiniteRideStrict hp cheap h fin
  apply boundedEscapes
  refine ⟨k, fun j => Nat.le_trans ?_ (bound j)⟩
  simpa only [Nat.one_mul] using Nat.mul_le_mul_right (top Y j) (show 1 ≤ P by omega)

/-- A rational threshold attained strictly by X and never exceeded by Y. -/
def Improves (Y X : Orbit) := ∃ a b, Below X a b ∧ ¬ Below Y a b

theorem cheaperRide {X Y : Orbit} {P C : Nat} (hp : 0 < P) (cheap : P < C)
    (h : InfiniteRide X Y P C) (fin : BoundedScore X) : Improves Y X := by
  obtain ⟨k,n,hk,hn⟩ := infiniteRideStrict hp cheap h fin
  refine ⟨k,P,⟨n,hn n (Nat.le_refl _)⟩,?_⟩
  rintro ⟨j,hj⟩
  exact Nat.not_lt.mpr (hk j) hj

private theorem cutSubset {X Y : Orbit} (h : Improves Y X) {a b : Nat}
    (hy : Below Y a b) : Below X a b := by
  obtain ⟨u,v,⟨i,hi⟩,no⟩ := h
  obtain ⟨j,hj⟩ := hy
  have le : v * top Y j ≤ u * 3^j := Nat.le_of_not_gt (fun t => no ⟨j,t⟩)
  have lt : top Y j * 3^i < top X i * 3^j := by
    apply Nat.lt_of_mul_lt_mul_left (a := v)
    calc
      _ = v * top Y j * 3^i := by ac_rfl
      _ ≤ u * 3^j * 3^i := Nat.mul_le_mul_right _ le
      _ = u * 3^i * 3^j := by ac_rfl
      _ < v * top X i * 3^j := Nat.mul_lt_mul_of_pos_right hi (Nat.pow_pos (by decide))
      _ = _ := by ac_rfl
  refine ⟨i, ?_⟩
  unfold Hit
  apply Nat.lt_of_mul_lt_mul_right (a := 3^j)
  calc
    _ = a * 3^j * 3^i := by ac_rfl
    _ < b * top Y j * 3^i := Nat.mul_lt_mul_of_pos_right hj (Nat.pow_pos (by decide))
    _ = b * (top Y j * 3^i) := by ac_rfl
    _ ≤ b * (top X i * 3^j) := Nat.mul_le_mul_left _ (Nat.le_of_lt lt)
    _ = _ := by ac_rfl

private theorem gapOrder {e f u v : Nat} (odd : u % 2 = 1)
    (eq : 2^e * u = 2^f * v) : f ≤ e := by
  apply Nat.le_of_not_gt
  intro lt
  have div : 2^(e+1) ∣ 2^e * u := by
    rw [eq]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 lt) (Nat.dvd_mul_right _ _)
  rw [Nat.pow_succ] at div
  have bad : 2 ∣ u := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide)) div
  have := Nat.dvd_iff_mod_eq_zero.mp bad
  omega

private theorem distinctStart {Y X : Orbit} (h : Improves Y X) : Y.x 0 ≠ X.x 0 := by
  intro same
  have agree : ∀ n, Y.x n = X.x n ∧ Y.B n = X.B n := by
    intro n
    induction n with
    | zero => exact ⟨same, Y.base.trans X.base.symm⟩
    | succ n ih =>
      have eq := (Y.step n).symm
      rw [ih.1, X.step] at eq
      have eg := Nat.le_antisymm (gapOrder (X.odd _) eq.symm) (gapOrder (Y.odd _) eq)
      rw [eg] at eq
      exact ⟨Nat.mul_left_cancel (Nat.pow_pos (by decide)) eq,
             by rw [Y.accum, X.accum, ih.2, eg]⟩
  obtain ⟨a,b,⟨i,hi⟩,no⟩ := h
  apply no
  refine ⟨i,?_⟩
  unfold Hit top
  rw [(agree i).1, (agree i).2]
  exact hi

private theorem passBound {X Y : Orbit} {K : Nat} (h : Improves Y X)
    (bound : ∀ i, top X i ≤ K * 3^i) : ∀ i, top Y i ≤ K * 3^i := by
  intro i
  apply Nat.le_of_not_gt
  intro lt
  have hy : Below Y K 1 := ⟨i, by unfold Hit; rw [Nat.one_mul]; exact lt⟩
  obtain ⟨j,hj⟩ := cutSubset h hy
  unfold Hit at hj
  rw [Nat.one_mul] at hj
  exact Nat.not_lt.mpr (bound j) hj

/-- Conditional minimum principle for this score, over all actual positive odd orbits. -/
theorem leastBoundedScore (X : Orbit) (fin : BoundedScore X) :
    ∃ Y : Orbit, BoundedScore Y ∧ Escapes Y ∧ ∀ Z : Orbit, ¬ Improves Z Y := by
  obtain ⟨K,hK⟩ := fin
  have build : ∀ n : Nat, ∃ Y : Orbit, (∀ i, top Y i ≤ K * 3^i) ∧
      ∀ Z : Orbit, Improves Z Y → n ≤ Z.x 0 := by
    intro n
    induction n with
    | zero => exact ⟨X,hK,fun _ _ => Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨Y,hy,low⟩ := ih
      by_cases better : ∃ Z, Improves Z Y ∧ Z.x 0 = n
      · obtain ⟨Z,hz,zn⟩ := better
        refine ⟨Z,passBound hz hy,?_⟩
        intro W hw
        have trans : Improves W Y := by
          obtain ⟨a,b,hb,no⟩ := hw
          exact ⟨a,b,cutSubset hz hb,no⟩
        have := low W trans
        have ne := distinctStart hw
        omega
      · refine ⟨Y,hy,?_⟩
        intro Z hz
        have := low Z hz
        have ne : Z.x 0 ≠ n := fun h => better ⟨Z,hz,h⟩
        omega
  obtain ⟨Y,hy,low⟩ := build K
  refine ⟨Y,⟨K,hy⟩,boundedEscapes ⟨K,hy⟩,?_⟩
  intro Z hz
  have up := passBound hz hy 0
  simp only [top, Z.base, Nat.pow_zero, Nat.one_mul, Nat.mul_one] at up
  have := low Z hz
  omega

/-! ## Suffix comparisons -/

def tailSum (X : Orbit) (n : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => tailSum X n j + X.e (n+j)

def suffix (X : Orbit) (n : Nat) : Orbit where
  x j := X.x (n+j)
  e j := X.e (n+j)
  B := tailSum X n
  odd j := X.odd (n+j)
  gap j := X.gap (n+j)
  step j := X.step (n+j)
  base := rfl
  accum _ := rfl

theorem suffixRide (X : Orbit) (n : Nat) :
    InfiniteRide X (suffix X n) (3^n) (2^X.B n) := by
  have sums : ∀ j, X.B (n+j) = X.B n + tailSum X n j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      change X.B ((n+j)+1) = X.B n + (tailSum X n j + X.e (n+j))
      rw [X.accum, ih, Nat.add_assoc]
  intro j
  refine ⟨n+j, j, by omega, Nat.le_refl _, ?_⟩
  unfold Matched top
  change 2^X.B n * (2^tailSum X n j * (X.x (n+j) + 1) * 3^(n+j)) = _
  rw [sums j, Nat.pow_add 2, Nat.pow_add 3]
  ac_rfl

theorem leastPrefix {X : Orbit} (fin : BoundedScore X) (least : ∀ Y, ¬ Improves Y X)
    (n : Nat) : 2^X.B n ≤ 3^n :=
  Nat.le_of_not_gt (fun lt => least _ (cheaperRide (Nat.pow_pos (by decide)) lt (suffixRide X n) fin))

end GrowingTrainsV2
namespace GrowingTrainsV2
namespace Round4

def UpperMatched (X Y : Orbit) (P C i j : Nat) : Prop :=
  C * (top Y j * 3 ^ i) ≤ P * (top X i * 3 ^ j)

def UpperInfiniteRide (X Y : Orbit) (P C : Nat) : Prop :=
  ∀ n, ∃ i j, n ≤ i ∧ n ≤ j ∧ UpperMatched X Y P C i j

def AffineUpperRide (X Y : Orbit) (p c A P C : Nat) : Prop :=
  ∀ n, ∃ i j, n ≤ i ∧ n ≤ j ∧
    c * (Y.x j + 1) ≤ p * (X.x i + 1) + A ∧
    C * 2 ^ Y.B j * 3 ^ i * p = P * 2 ^ X.B i * 3 ^ j * c

theorem upperTransfer {X Y : Orbit} {P C : Nat} (hc : 0 < C)
    (ride : UpperInfiniteRide X Y P C) {a b : Nat} :
    Below Y a b → Below X (a * C) (b * P) := by
  sorry

theorem upperStrict {X Y : Orbit} {P C : Nat} (hp : 0 < P) (cheap : P < C)
    (ride : UpperInfiniteRide X Y P C) (fin : BoundedScore X) :
    ∃ k n : Nat, (∀ j, P * top Y j ≤ k * 3^j) ∧
      (∀ i, n ≤ i → k * 3^i < P * top X i) := by
  sorry

theorem upperImproves {X Y : Orbit} {P C : Nat} (hp : 0 < P) (cheap : P < C)
    (ride : UpperInfiniteRide X Y P C) (fin : BoundedScore X) :
    Improves Y X ∧ Escapes Y := by
  sorry

theorem affineUpper {X Y : Orbit} {p c A P C : Nat}
    (hp : 0 < p) (hc : 0 < c) (hP : 0 < P) (cheap : P < C)
    (ride : AffineUpperRide X Y p c A P C) (fin : BoundedScore X) :
    UpperInfiniteRide X Y (P + C) (2 * C) := by
  sorry

theorem affineImproves {X Y : Orbit} {p c A P C : Nat}
    (hp : 0 < p) (hc : 0 < c) (hP : 0 < P) (cheap : P < C)
    (ride : AffineUpperRide X Y p c A P C) (fin : BoundedScore X) :
    Improves Y X ∧ Escapes Y := by
  sorry

def AffineLock (p c : Nat) (s : Int) (x y : Nat) : Prop :=
  (c : Int) * ((y : Int) + 1) = (p : Int) * ((x : Int) + 1) + s

def highHost (b : Bool) : List Nat := if b then [1, 9, 1] else [1, 8, 1]
def highVisitor (q b : Bool) : List Nat :=
  if q then (if b then [3, 5, 3] else [2, 5, 3])
  else (if b then [1, 3, 7] else [2, 1, 7])
def highP (q : Bool) : Nat := if q then 57 else 243
def highC (q : Bool) : Nat := if q then 128 else 256
def highShift (q : Bool) : Int := if q then 60 else -108

theorem highTile :
    ∀ (q b next : Bool) (x X Z : Nat),
      Run x (highHost b) X → Run X (highHost next) Z →
      ∃ y Y : Nat, 0 < y ∧ y < x ∧ 0 < Y ∧ Y < X ∧
        AffineLock (highP q) (highC q) (highShift q) x y ∧
        Run y (highVisitor q b) Y ∧
        AffineLock (highP q) (highC q) (highShift q) X Y := by
  sorry

/-- Critic-repaired non-vacuous finite multi-block version of `HighOrbitTarget` (no infinite Nat descent). -/
theorem highFinite :
    ∀ (q next : Bool) (bs : List Bool) (x X Z : Nat),
      Run x (bs.flatMap highHost) X → Run X (highHost next) Z →
      ∃ y Y : Nat, 0 < y ∧ y < x ∧ 0 < Y ∧ Y < X ∧
        AffineLock (highP q) (highC q) (highShift q) x y ∧
        Run y (bs.flatMap (highVisitor q)) Y ∧
        AffineLock (highP q) (highC q) (highShift q) X Y := by
  sorry

def eightHostPrefix (n : Nat) : List Nat :=
  (2 :: (List.replicate n [1, 2]).flatten) ++ [1, 8, 1]
def eightVisitorPrefix (n : Nat) : List Nat :=
  (1 :: (List.replicate n [2, 1]).flatten) ++ [2, 2, 1, 1, 1, 1, 3, 7]

/-- Critic-repaired non-vacuous finite multi-block version of `ComposedEightTarget` (zero exfalso trap). -/
theorem composedEightFinite :
    ∀ (n : Nat) (bs : List Bool) (next : Bool),
      ∃ x y m w X Y Z : Nat,
        0 < y ∧ y < x ∧ x = 2 * y + 3 ∧ 0 < w ∧ w < m ∧ 0 < Y ∧ Y < X ∧
        Run x (eightHostPrefix n) m ∧ Run y (eightVisitorPrefix n) w ∧
        AffineLock 243 256 (-108) m w ∧
        Run m (bs.flatMap highHost) X ∧ Run X (highHost next) Z ∧
        Run w (bs.flatMap (highVisitor false)) Y ∧
        AffineLock 243 256 (-108) X Y := by
  sorry

def cut (start : Nat) (w : Nat → List Nat) : Nat → Nat
  | 0 => start
  | n + 1 => cut start w n + (w n).length

def OrbitWords (X : Orbit) (start : Nat) (w : Nat → List Nat) : Prop :=
  ∀ n u (hu : u < (w n).length), X.e (cut start w n + u) = (w n)[u]

def D (m : Nat) : Nat := 3^(m+1) - 2^(m+1)
def trailingHost (m a : Nat) : List Nat := a :: List.replicate m 1
def trailingVisitor (m a : Nat) : List Nat :=
  (a - 1) :: (List.replicate (m - 1) 1 ++ [2])
def trailingP (m : Nat) : Nat := 3^(m+1) - 2^m

theorem trailingTile :
    ∀ m a x X : Nat, 1 ≤ m → 2 ≤ a → Run x (trailingHost m a) X →
      4 ∣ trailingP m * (x+1) + 2 * D (m-1) ∧
      (D m ∣ 3*x+1 ↔ D m ∣ 3*X+1) ∧
      (D m ∣ 3*x+1 → X % 4 = 1 → ∃ y Y : Nat, 0 < y ∧ y < x ∧
        AffineLock (trailingP m) (2 * D m) (2 * (D (m-1) : Int)) x y ∧
        Run y (trailingVisitor m a) Y ∧
        AffineLock (trailingP m) (2 * D m) (2 * (D (m-1) : Int)) X Y) := by
  sorry

theorem trailingOrbit :
    ∀ (m : Nat) (X : Orbit) (a : Nat → Nat),
      1 ≤ m → (∀ t, 2 ≤ a t) → D m ∣ 3 * X.x 0 + 1 →
      OrbitWords X 0 (fun t => trailingHost m (a t)) →
      ∃ Y : Orbit, Y.x 0 < X.x 0 ∧
        OrbitWords Y 0 (fun t => trailingVisitor m (a t)) ∧
        (∀ t, AffineLock (trailingP m) (2 * D m) (2 * (D (m-1) : Int))
          (X.x ((m+1)*t)) (Y.x ((m+1)*t))) ∧
        (BoundedScore X → Improves Y X ∧ Escapes Y) := by
  sorry

theorem leadingTile :
    ∀ L a b x X Z : Nat, 2 ≤ a → 2 ≤ b →
      Run x (List.replicate L 1 ++ [a, 1]) X →
      Run X (List.replicate L 1 ++ [b, 1]) Z →
      (D (L+1) ∣ 2*x-1 ↔ D (L+1) ∣ 2*X-1) ∧
      (D (L+1) ∣ 2*x-1 → ∃ y Y : Nat, 0 < y ∧ y < x ∧
        let lock := AffineLock (5 * 3^(L+1) - 2^(L+3)) (2 * D (L+1)) ((2 : Int)^(L+1))
        lock x y ∧ Run y (List.replicate L 1 ++ [a-1, 2]) Y ∧ lock X Y) := by
  sorry

theorem leadingOrbit :
    ∀ (L : Nat) (X : Orbit) (a : Nat → Nat),
      (∀ t, 2 ≤ a t) → D (L+1) ∣ 2 * X.x 0 - 1 →
      OrbitWords X 0 (fun t => List.replicate L 1 ++ [a t, 1]) →
      ∃ Y : Orbit, Y.x 0 < X.x 0 ∧
        OrbitWords Y 0 (fun t => List.replicate L 1 ++ [a t - 1, 2]) ∧
        (∀ t, AffineLock (5 * 3^(L+1) - 2^(L+3)) (2 * D (L+1)) ((2 : Int)^(L+1))
          (X.x ((L+2)*t)) (Y.x ((L+2)*t))) ∧
        (BoundedScore X → Improves Y X ∧ Escapes Y) := by
  sorry

theorem unpaddedEscape :
    ∀ N k minStart : Nat, 0 < k →
      ∃ x y X Y : Nat, minStart ≤ x ∧ 0 < y ∧ y < x ∧ ¬ (3 ∣ x+1) ∧
        Run x (List.replicate (N+1) 2) X ∧ Run y (List.replicate (N+1) 2) Y ∧
        1 + 2^k * (y-1) = x ∧ 1 + 2^k * (Y-1) = X ∧ Y < X := by
  sorry

theorem unpaddedNineBridge :
    ∀ x : Nat, x % 262144 = 235349 →
      ∃ y X Y : Nat, 0 < y ∧ y < x ∧ x = 2*y-1 ∧
        Run x [9] X ∧ Run y [1,2,2,2,1,8] Y ∧ 256*Y = 243*X+7 := by
  sorry

theorem fullCylinderBudget :
    ∀ (h v : List Nat) (k p : Nat) (s : Int),
      OddN p →
      (∃ r : Nat, ∀ t : Nat, ∃ x y X Y : Nat,
        x = r + 2^(betaW h + 1)*t ∧
        (2 : Int)^k * (y : Int) = (p : Int) * (x : Int) + s ∧
        Run x h X ∧ Run y v Y) →
      k + betaW v ≤ betaW h := by
  sorry

end Round4
end GrowingTrainsV2
