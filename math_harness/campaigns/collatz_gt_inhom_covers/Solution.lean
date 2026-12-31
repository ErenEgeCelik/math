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
  rintro ⟨t, ht⟩
  obtain ⟨i, j, _, tj, m⟩ := ride t
  have hj := hitMono ht tj
  unfold Hit at hj
  refine ⟨i, ?_⟩
  unfold Hit
  apply Nat.lt_of_mul_lt_mul_right (a := 3^j)
  calc
    _ = (C * 3^i) * (a * 3^j) := by ac_rfl
    _ < (C * 3^i) * (b * top Y j) :=
      Nat.mul_lt_mul_of_pos_left hj (Nat.mul_pos hc (Nat.pow_pos (by decide)))
    _ = b * (C * (top Y j * 3^i)) := by ac_rfl
    _ ≤ b * (P * (top X i * 3^j)) := Nat.mul_le_mul_left b m
    _ = _ := by ac_rfl

theorem upperStrict {X Y : Orbit} {P C : Nat} (hp : 0 < P) (cheap : P < C)
    (ride : UpperInfiniteRide X Y P C) (fin : BoundedScore X) :
    ∃ k n : Nat, (∀ j, P * top Y j ≤ k * 3^j) ∧
      (∀ i, n ≤ i → k * 3^i < P * top X i) := by
  obtain ⟨K, hK⟩ := fin
  have bound : ∀ t, Below X t P → t ≤ P*K := by
    rintro t ⟨i,hi⟩
    have g := Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left P (hK i))
    rw [← Nat.mul_assoc] at g
    exact Nat.le_of_mul_le_mul_right (Nat.le_of_lt g) (Nat.pow_pos (by decide))
  have h0 : Below X 0 P := by
    refine ⟨0, ?_⟩
    unfold Hit top
    exact Nat.mul_pos hp (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _))
  obtain ⟨k,hk,_,hm⟩ := peak (fun t => Below X t P) h0 (P*K)
  have h1 : P < P * top X 0 := by
    have hx := X.odd 0
    have ht : 1 < top X 0 := by unfold top; rw [X.base, Nat.pow_zero, Nat.one_mul]; omega
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left ht hp
  have hBelow : Below X P P := ⟨0, by unfold Hit; simpa using h1⟩
  have pk := hm P hBelow (bound P hBelow)
  obtain ⟨n, hn⟩ := hk
  refine ⟨k, n, ?_, fun i hi => hitMono hn hi⟩
  intro j
  apply Nat.le_of_not_gt
  intro hj
  obtain ⟨i,hi⟩ := upperTransfer (by omega : 0 < C) ride (a := k) (b := P) ⟨j,hj⟩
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

theorem upperImproves {X Y : Orbit} {P C : Nat} (hp : 0 < P) (cheap : P < C)
    (ride : UpperInfiniteRide X Y P C) (fin : BoundedScore X) :
    Improves Y X ∧ Escapes Y := by
  obtain ⟨k,n,hy,hx⟩ := upperStrict hp cheap ride fin
  constructor
  · refine ⟨k,P,⟨n,hx n (Nat.le_refl _)⟩,?_⟩
    rintro ⟨j,hj⟩
    exact Nat.not_lt.mpr (hy j) hj
  · apply boundedEscapes
    refine ⟨k, fun j => Nat.le_trans ?_ (hy j)⟩
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (top Y j) (show 1 ≤ P by omega)

theorem affineUpper {X Y : Orbit} {p c A P C : Nat}
    (hp : 0 < p) (hc : 0 < c) (hP : 0 < P) (cheap : P < C)
    (ride : AffineUpperRide X Y p c A P C) (fin : BoundedScore X) :
    UpperInfiniteRide X Y (P + C) (2 * C) := by
  obtain ⟨N, large⟩ := boundedEscapes fin (2 * P * A)
  intro n
  obtain ⟨i,j,hi,hj,lock,clock⟩ := ride (max N n)
  refine ⟨i, j, Nat.le_trans (Nat.le_max_right _ _) hi,
    Nat.le_trans (Nat.le_max_right _ _) hj, ?_⟩
  have wide := large i (Nat.le_trans (Nat.le_max_left _ _) hi)
  let u := p * (X.x i + 1)
  have hu : X.x i + 1 ≤ u := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (X.x i + 1) (show 1 ≤ p by omega)
  have room : 2 * P * A ≤ (C - P) * u := by
    apply Nat.le_trans (show 2 * P * A ≤ u by omega)
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right u (show 1 ≤ C - P by omega)
  have budget : (2 * P) * (u + A) ≤ (P + C) * u := by
    rw [Nat.mul_add, Nat.add_mul]
    have eq : C * u = P * u + (C - P) * u := by
      rw [← Nat.add_mul, Nat.add_comm P, Nat.sub_add_cancel (Nat.le_of_lt cheap)]
    rw [eq, Nat.mul_assoc, Nat.two_mul]
    omega
  have cut : (2 * P) * (c * (Y.x j + 1)) ≤ (P + C) * u :=
    Nat.le_trans (Nat.mul_le_mul_left _ lock) budget
  unfold UpperMatched top
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos hP hc)
  calc
    _ = (C * 2 ^ Y.B j * 3 ^ i) * ((2 * P) * (c * (Y.x j + 1))) := by ac_rfl
    _ ≤ (C * 2 ^ Y.B j * 3 ^ i) * ((P + C) * u) :=
      Nat.mul_le_mul_left _ cut
    _ = (C * 2 ^ Y.B j * 3 ^ i * p) * ((P + C) * (X.x i + 1)) := by unfold u; ac_rfl
    _ = _ := by rw [clock]; ac_rfl

theorem affineImproves {X Y : Orbit} {p c A P C : Nat}
    (hp : 0 < p) (hc : 0 < c) (hP : 0 < P) (cheap : P < C)
    (ride : AffineUpperRide X Y p c A P C) (fin : BoundedScore X) :
    Improves Y X ∧ Escapes Y :=
  upperImproves (P := P + C) (C := 2 * C) (by omega) (by omega)
    (affineUpper hp hc hP cheap ride fin) fin

def AffineLock (p c : Nat) (s : Int) (x y : Nat) : Prop :=
  (c : Int) * ((y : Int) + 1) = (p : Int) * ((x : Int) + 1) + s

def highHost (b : Bool) : List Nat := if b then [1, 9, 1] else [1, 8, 1]
def highVisitor (q b : Bool) : List Nat :=
  if q then (if b then [3, 5, 3] else [2, 5, 3])
  else (if b then [1, 3, 7] else [2, 1, 7])
def highP (q : Bool) : Nat := if q then 57 else 243
def highC (q : Bool) : Nat := if q then 128 else 256
def highShift (q : Bool) : Int := if q then 60 else -108


private theorem highEntry (q : Bool) {b : Bool} {x X : Nat} (h : Run x (highHost b) X) :
    ∃ y, 0 < y ∧ y < x ∧ OddN y ∧ AffineLock (highP q) (highC q) (highShift q) x y := by
  have eq := wordEq h
  have res : x % 512 = 227 := by
    cases b
    · change 27*x+527 = 1024*X at eq
      omega
    · change 27*x+1039 = 2048*X at eq
      omega
  cases q
  · refine ⟨(243*x-121)/256, ?_⟩
    simp only [highP, highC, highShift, Bool.false_eq_true, ↓reduceIte, OddN, AffineLock]
    omega
  · refine ⟨(57*x-11)/128, ?_⟩
    simp only [highP, highC, highShift, ↓reduceIte, OddN, AffineLock]
    omega

set_option maxHeartbeats 2000000 in
private theorem highRun {q b : Bool} {x y X Y : Nat} (h : Run x (highHost b) X)
    (l : AffineLock (highP q) (highC q) (highShift q) x y)
    (r : AffineLock (highP q) (highC q) (highShift q) X Y) (o : OddN Y) :
    Run y (highVisitor q b) Y := by
  have eq := wordEq h
  apply realize o
  · cases q <;> cases b <;> simp [highVisitor]
  cases q <;> cases b <;>
    simp [highHost, highVisitor, highP, highC, highShift, AffineLock, betaW, rW] at l r eq ⊢ <;>
    omega

theorem highTile :
    ∀ (q b next : Bool) (x X Z : Nat),
      Run x (highHost b) X → Run X (highHost next) Z →
      ∃ y Y : Nat, 0 < y ∧ y < x ∧ 0 < Y ∧ Y < X ∧
        AffineLock (highP q) (highC q) (highShift q) x y ∧
        Run y (highVisitor q b) Y ∧
        AffineLock (highP q) (highC q) (highShift q) X Y := by
  intro q b next x X Z h g
  obtain ⟨y,py,ly,_,l⟩ := highEntry q h
  obtain ⟨Y,pY,lY,o,r⟩ := highEntry q g
  exact ⟨y,Y,py,ly,pY,lY,l,highRun h l r o,r⟩

theorem highFinite :
    ∀ (q next : Bool) (bs : List Bool) (x X Z : Nat),
      Run x (bs.flatMap highHost) X → Run X (highHost next) Z →
      ∃ y Y : Nat, 0 < y ∧ y < x ∧ 0 < Y ∧ Y < X ∧
        AffineLock (highP q) (highC q) (highShift q) x y ∧
        Run y (bs.flatMap (highVisitor q)) Y ∧
        AffineLock (highP q) (highC q) (highShift q) X Y := by
  intro q next bs
  induction bs with
  | nil =>
    intro x X Z h g
    obtain ⟨rfl,_⟩ := h
    obtain ⟨y,p,l,o,k⟩ := highEntry q g
    exact ⟨y,y,p,l,p,l,k,⟨rfl,o⟩,k⟩
  | cons b bs ih =>
    intro x X Z h g
    rw [List.flatMap_cons] at h ⊢
    obtain ⟨u,h₁,h₂⟩ := splitRun h
    obtain ⟨v,Y,pv,lv,pY,lY,k,t,r⟩ := ih u X Z h₂ g
    obtain ⟨y,py,ly,_,l⟩ := highEntry q h₁
    exact ⟨y,Y,py,ly,pY,lY,l,runJoin (highRun h₁ l k (oddEnds t).1) t,r⟩

def eightHostPrefix (n : Nat) : List Nat :=
  (2 :: (List.replicate n [1, 2]).flatten) ++ [1, 8, 1]
def eightVisitorPrefix (n : Nat) : List Nat :=
  (1 :: (List.replicate n [2, 1]).flatten) ++ [2, 2, 1, 1, 1, 1, 3, 7]


/-- Lift an odd quotient by one bit, using the two possible odd increments. -/
private theorem oddLift (A r b : Nat) (oa : OddN A) :
    ∃ x z, OddN z ∧ A*x+r = 2^b*z := by
  induction b with
  | zero =>
    unfold OddN at *
    by_cases e : r%2 = 1
    · exact ⟨0,r,e,by simp⟩
    · exact ⟨1,A+r,by omega,by simp⟩
  | succ b ih =>
    obtain ⟨x,z,oz,h⟩ := ih
    have aux : ∃ t, (z+A*t)%4 = 2 := by
      unfold OddN at *
      by_cases e : (z+A)%4 = 2
      · exact ⟨1,by simpa using e⟩
      · exact ⟨3,by omega⟩
    obtain ⟨t,ht⟩ := aux
    refine ⟨x+2^b*t,(z+A*t)/2,by unfold OddN; omega,?_⟩
    rw [Nat.pow_succ, Nat.mul_assoc, show 2*((z+A*t)/2) = z+A*t by omega,
        Nat.mul_add, Nat.add_right_comm, h, Nat.mul_add (2^b)]
    ac_rfl

private theorem anyRun (w : List Nat) (pos : ∀ e ∈ w, 0 < e) : ∃ x z, Run x w z := by
  obtain ⟨x,z,o,h⟩ := oddLift (3^w.length) (rW w) (betaW w)
    (by unfold OddN; rw [Nat.pow_mod]; simp)
  exact ⟨x,z,realize o pos h⟩

set_option maxHeartbeats 2000000 in
private theorem eightBack (n : Nat) {x m w : Nat} (h : Run x (eightHostPrefix n) m)
    (l : AffineLock 243 256 (-108) m w) (o : OddN w) :
    ∃ y, x = 2*y+3 ∧ Run y (eightVisitorPrefix n) w := by
  induction n generalizing x with
  | zero =>
    have eq := wordEq h
    change 81*x + 2135 = 4096*m at eq
    have ox := (oddEnds h).1
    have om := (oddEnds h).2
    unfold OddN at ox om
    have xy : x = 2*((x-3)/2)+3 := by omega
    unfold AffineLock at l
    refine ⟨(x-3)/2,xy,realize o (by simp [eightVisitorPrefix]) ?_⟩
    change 19683*((x-3)/2) + 41119 = 524288*w
    omega
  | succ n ih =>
    simp only [eightHostPrefix, List.replicate_succ, List.flatten_cons, List.cons_append,
      List.nil_append] at h
    obtain ⟨u,a,b⟩ := splitRun (h := [2,1]) (g := eightHostPrefix n) h
    obtain ⟨v,uv,t⟩ := ih b
    have eq := wordEq a
    change 9*x+7 = 8*u at eq
    have ox := (oddEnds a).1
    unfold OddN at ox
    have xy : x = 2*((x-3)/2)+3 := by omega
    refine ⟨(x-3)/2,xy,?_⟩
    simp only [eightVisitorPrefix, List.replicate_succ, List.flatten_cons, List.cons_append,
      List.nil_append]
    refine runJoin (a := [1,2]) (realize (oddEnds t).1 (by decide) ?_) t
    change 9*((x-3)/2)+5 = 8*v
    omega

theorem composedEightFinite :
    ∀ (n : Nat) (bs : List Bool) (next : Bool),
      ∃ x y m w X Y Z : Nat,
        0 < y ∧ y < x ∧ x = 2 * y + 3 ∧ 0 < w ∧ w < m ∧ 0 < Y ∧ Y < X ∧
        Run x (eightHostPrefix n) m ∧ Run y (eightVisitorPrefix n) w ∧
        AffineLock 243 256 (-108) m w ∧
        Run m (bs.flatMap highHost) X ∧ Run X (highHost next) Z ∧
        Run w (bs.flatMap (highVisitor false)) Y ∧
        AffineLock 243 256 (-108) X Y := by
  intro n bs next
  have pos : ∀ e ∈ eightHostPrefix n ++ (bs.flatMap highHost ++ highHost next), 0 < e := by
    intro e he
    simp only [eightHostPrefix, List.mem_append, List.mem_cons, List.mem_flatten,
      List.mem_replicate, List.mem_flatMap] at he
    rcases he with ((rfl | ⟨w,⟨_,rfl⟩,hw⟩) | hh) | (⟨b,_,hb⟩ | hn)
    · decide
    · simp at hw; omega
    · simp at hh; omega
    · cases b <;> simp [highHost] at hb <;> omega
    · cases next <;> simp [highHost] at hn <;> omega
  obtain ⟨x,Z,h⟩ := anyRun _ pos
  obtain ⟨m,a,t⟩ := splitRun h
  obtain ⟨X,b,g⟩ := splitRun t
  obtain ⟨w,Y,pw,lw,pY,lY,l,v,r⟩ := highFinite false next bs m X Z b g
  obtain ⟨y,xy,u⟩ := eightBack n a l (oddEnds v).1
  have oy := (oddEnds u).1
  unfold OddN at oy
  exact ⟨x,y,m,w,X,Y,Z,by omega,by omega,xy,pw,lw,pY,lY,a,u,l,b,g,v,r⟩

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


/- At a cut let δ be the deficit from the diagonal, c(x-y).
   Its evolution uses just the difference of the two word constants. -/
private theorem lockNat {p c s x y : Nat} :
    AffineLock p c (s : Int) x y ↔ c*(y+1) = p*(x+1)+s := by
  unfold AffineLock
  rw [← Int.ofNat_inj (m := c*(y+1))]
  simp

private theorem modulus (m : Nat) :
    0 < D m ∧ D m + 2^(m+1) = 3^(m+1) ∧
    Nat.Coprime (D m) 2 ∧ Nat.Coprime (D m) (3^(m+1)) := by
  have lt : 2^(m+1) < 3^(m+1) := Nat.pow_lt_pow_left (by decide) (by omega)
  have e : D m + 2^(m+1) = 3^(m+1) := Nat.sub_add_cancel (Nat.le_of_lt lt)
  have cop : Nat.Coprime (D m) (2^(m+1)) := by
    have t := ((show Nat.Coprime 3 2 by decide).pow (m+1) (m+1))
    rw [← e, Nat.coprime_iff_gcd_eq_one, Nat.gcd_add_self_left] at t
    exact t
  refine ⟨by unfold D; omega,e,cop.coprime_dvd_right (Nat.pow_dvd_pow 2 (Nat.succ_pos m)),?_⟩
  rw [← e, Nat.coprime_iff_gcd_eq_one, Nat.gcd_self_add_right]
  exact cop

private theorem invariantD {m u v k b : Nat}
    (eq : 2^b*v = 3^(m+1)*u + D m*k) : D m ∣ u ↔ D m ∣ v := by
  obtain ⟨_,_,c₂,c₃⟩ := modulus m
  constructor
  · intro h
    apply (c₂.pow_right b).dvd_of_dvd_mul_left
    rw [eq]
    exact Nat.dvd_add (Nat.dvd_trans h (Nat.dvd_mul_left _ _)) (Nat.dvd_mul_right _ _)
  · intro h
    apply c₃.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right (D m) k)).mpr
    rw [← eq]
    exact Nat.dvd_trans h (Nat.dvd_mul_left _ _)

private theorem makeLock {m p s x δ : Nat} (hp : 0 < p) (ox : OddN x)
    (eq : p*(x+1)+s+δ = 2*D m*(x+1)) (pos : 0 < δ)
    (hd : D m ∣ δ) (four : 4 ∣ δ) :
    ∃ y, 0 < y ∧ y < x ∧ OddN y ∧ AffineLock p (2*D m) (s : Int) x y := by
  obtain ⟨pd,_,cop,_⟩ := modulus m
  have h : 4 * D m ∣ p*(x+1)+s := by
    obtain ⟨u,hu⟩ : 2 ∣ x+1 := by unfold OddN at ox; omega
    apply (Nat.dvd_add_iff_left ((cop.symm.pow_left 2).mul_dvd_of_dvd_of_dvd four hd)).mpr
    rw [eq,hu]
    exact ⟨u,by grind only⟩
  obtain ⟨t,ht⟩ := h
  have pn := Nat.mul_pos hp (Nat.succ_pos x)
  have pt : 0 < t := by
    cases t with
    | zero => rw [Nat.mul_zero] at ht; exact False.elim ((Nat.ne_of_gt (Nat.add_pos_left pn s)) ht)
    | succ => omega
  have l : 2*D m*(2*t-1+1) = p*(x+1)+s := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*t), ht]
    grind only
  have lt : 2*t-1+1 < x+1 := Nat.lt_of_mul_lt_mul_left (a := 2*D m) (by rw [l]; omega)
  exact ⟨2*t-1,by omega,by omega,by unfold OddN; omega,lockNat.mpr l⟩

private theorem deficitRun {x y X Y c a b r : Nat} {h v : List Nat}
    (hc : 0 < c) (run : Run x h X) (o : OddN Y) (pos : ∀ e ∈ v, 0 < e)
    (len : h.length = v.length) (sum : betaW h = betaW v) (diff : rW h = rW v+r)
    (inL : c*(y+1)+a = c*(x+1)) (outL : c*(Y+1)+b = c*(X+1))
    (move : 2^betaW h*b = 3^h.length*a+c*r) : Run y v Y := by
  have host := wordEq run
  apply realize o pos
  rw [← len, ← sum]
  apply Nat.mul_left_cancel hc
  rw [diff] at host
  have i : c*y+a = c*x := by simp only [Nat.mul_add, Nat.mul_one] at inL; omega
  have j : c*Y+b = c*X := by simp only [Nat.mul_add, Nat.mul_one] at outL; omega
  calc
    _ = c*(2^betaW h*Y) := by
      apply Nat.add_right_cancel (m := 2^betaW h*b)
      calc
        _ = 3^h.length*(c*y+a)+c*(rW v+r) := by rw [move]; grind only
        _ = 2^betaW h*(c*X) := by rw [i, ← Nat.mul_assoc, Nat.mul_comm (3^h.length) c,
          Nat.mul_assoc, ← Nat.mul_add, host]; ac_rfl
        _ = _ := by rw [← j]; grind only

private theorem exitFour {x a u : Nat} (ha : 2 ≤ a) (h : syrStep x a u) : x%4 = 1 := by
  have f : 4 ∣ 3*x+1 := by
    rw [h.2.2.2]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 ha) (Nat.dvd_mul_right _ _)
  omega

private theorem lastGap (m : Nat) :
    rW (List.replicate m 1 ++ [2]) = rW (List.replicate (m+1) 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, List.replicate_succ (n := m+1), rW, rW, ih]
    simp


private theorem trailingPrice {m : Nat} (hm : 1 ≤ m) :
    0 < D (m-1) ∧ 0 < trailingP m ∧ trailingP m + 3*D (m-1) = 2*D m := by
  obtain ⟨h,e,_⟩ := modulus (m-1)
  rw [Nat.sub_add_cancel hm] at e
  have f := (modulus m).2.1
  unfold trailingP
  rw [Nat.pow_succ, Nat.pow_succ] at f
  rw [Nat.pow_succ]
  omega

private theorem trailDef {m : Nat} (hm : 1 ≤ m) (x : Nat) :
    trailingP m*(x+1)+2*D (m-1)+D (m-1)*(3*x+1) = 2*D m*(x+1) := by
  rw [← (trailingPrice hm).2.2]
  grind only

private theorem fourTrail {m x : Nat} (hm : 1 ≤ m) (hx : x%4 = 1) :
    4 ∣ trailingP m*(x+1)+2*D (m-1) := by
  have h : 4 ∣ D (m-1)*(3*x+1) :=
    Nat.dvd_trans (show 4 ∣ 3*x+1 by omega) (Nat.dvd_mul_left _ _)
  rw [Nat.dvd_add_iff_left h, trailDef hm]
  obtain ⟨u,hu⟩ : 2 ∣ x+1 := by omega
  rw [hu]
  exact ⟨D m*u,by grind only⟩

private theorem trailEntry {m x : Nat} (hm : 1 ≤ m) (hx : x%4 = 1)
    (h : D m ∣ 3*x+1) :
    ∃ y, 0 < y ∧ y < x ∧ OddN y ∧
      AffineLock (trailingP m) (2*D m) (2*(D (m-1) : Int)) x y := by
  obtain ⟨pd,hp,_⟩ := trailingPrice hm
  have f : 4 ∣ 3*x+1 := by omega
  have l := makeLock hp (by unfold OddN; omega : OddN x) (trailDef hm x)
    (Nat.mul_pos pd (Nat.succ_pos _)) (Nat.dvd_trans h (Nat.dvd_mul_left _ _))
    (Nat.dvd_trans f (Nat.dvd_mul_left _ _))
  simpa using l

private theorem trailWords {m a : Nat} (hm : 1 ≤ m) (ha : 2 ≤ a) :
    (trailingHost m a).length = m+1 ∧ (trailingVisitor m a).length = m+1 ∧
    betaW (trailingHost m a) = a+m ∧ betaW (trailingVisitor m a) = a+m ∧
    rW (trailingHost m a) = rW (trailingVisitor m a) + 2^(a-1)*D (m-1) := by
  obtain ⟨h,b⟩ := onesWeight m
  have t := lastGap (m-1)
  rw [Nat.sub_add_cancel hm] at t
  rw [b] at h
  have e : rW (List.replicate m 1) = D (m-1) := by
    unfold D
    rw [Nat.sub_add_cancel hm]
    omega
  have pow : 2^a = 2^(a-1)*2 := by rw [← Nat.pow_succ, show (a-1).succ = a by omega]
  unfold trailingHost trailingVisitor
  simp only [List.length_cons, List.length_replicate, List.length_append, List.length_nil,
    betaW, betaJoin, b, (onesWeight (m-1)).2, rW, t, e, Nat.sub_add_cancel hm, pow]
  grind only

theorem trailingTile :
    ∀ m a x X : Nat, 1 ≤ m → 2 ≤ a → Run x (trailingHost m a) X →
      4 ∣ trailingP m * (x+1) + 2 * D (m-1) ∧
      (D m ∣ 3*x+1 ↔ D m ∣ 3*X+1) ∧
      (D m ∣ 3*x+1 → X % 4 = 1 → ∃ y Y : Nat, 0 < y ∧ y < x ∧
        AffineLock (trailingP m) (2 * D m) (2 * (D (m-1) : Int)) x y ∧
        Run y (trailingVisitor m a) Y ∧
        AffineLock (trailingP m) (2 * D m) (2 * (D (m-1) : Int)) X Y) := by
  intro m a x X hm ha run
  have hx : x%4 = 1 := by
    obtain ⟨u,h,_⟩ := run
    exact exitFour ha h
  have move : 2^(a+m)*(3*X+1) = 3^(m+1)*(3*x+1) + D m*2^a := by
    obtain ⟨u,h,t⟩ := run
    have eq := onesEq t
    have d := (modulus m).2.1
    have g := h.2.2.2
    rw [Nat.pow_succ, Nat.pow_succ] at d
    rw [Nat.pow_add, Nat.pow_succ,g]
    have cut : 2^m*(3*X+1) = 3^m*3*u+D m := by
      simp only [Nat.mul_add, Nat.mul_one] at eq
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, Nat.mul_right_comm (3^m)]
      omega
    rw [Nat.mul_assoc, cut]
    grind only
  have inv := invariantD move
  refine ⟨fourTrail hm hx,inv,?_⟩
  intro dx hX
  obtain ⟨y,py,ly,_,l⟩ := trailEntry hm hx dx
  obtain ⟨Y,_,_,o,r⟩ := trailEntry hm hX (inv.mp dx)
  refine ⟨y,Y,py,ly,l,?_,r⟩
  obtain ⟨lh,lv,bh,bv,diff⟩ := trailWords hm ha
  rw [← show ((2*D (m-1) : Nat) : Int) = 2*(D (m-1) : Int) by simp, lockNat] at l r
  refine deficitRun (Nat.mul_pos (by decide : 0 < 2) (modulus m).1) run o ?_
    (lh.trans lv.symm) (bh.trans bv.symm) diff
    (a := D (m-1)*(3*x+1)) (b := D (m-1)*(3*X+1))
    (by rw [l,trailDef hm]) (by rw [r,trailDef hm]) ?_
  · intro e he
    simp [trailingVisitor] at he
    omega
  · rw [lh,bh,Nat.mul_left_comm,move]
    have pow : 2^a = 2^(a-1)*2 := by rw [← Nat.pow_succ, show (a-1).succ = a by omega]
    rw [pow]
    grind only


private def leadP (L : Nat) := 5*3^(L+1)-2^(L+3)
private def loss (L x : Nat) := 3^(L+1)*(x+1)-2^(L+1)

private theorem leadPrice (L : Nat) :
    0 < leadP L ∧ leadP L + 3^(L+1) = 2*D (L+1) := by
  have h := (modulus (L+1)).2.1
  have t : 2^(L+1) < 3^(L+1) := Nat.pow_lt_pow_left (by decide) (by omega)
  rw [Nat.pow_succ, Nat.pow_succ] at h
  unfold leadP
  simp only [Nat.pow_succ] at h t ⊢
  omega

private theorem lossSpec (L x : Nat) (ox : OddN x) :
    0 < loss L x ∧
    leadP L*(x+1)+2^(L+1)+loss L x = 2*D (L+1)*(x+1) ∧
    2*loss L x = 3^(L+1)*(2*x-1)+D (L+1) := by
  have lt : 2^(L+1) < 3^(L+1) := Nat.pow_lt_pow_left (by decide) (by omega)
  have ge : 3^(L+1) ≤ 3^(L+1)*(x+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos x)
  have e : loss L x + 2^(L+1) = 3^(L+1)*(x+1) := Nat.sub_add_cancel (by omega)
  refine ⟨by omega,?_,?_⟩
  · rw [← (leadPrice L).2,Nat.add_mul,← e]
    omega
  · have h := (modulus (L+1)).2.1
    rw [Nat.pow_succ, Nat.pow_succ] at h
    have t : 2*x-1+1 = 2*x := by unfold OddN at ox; omega
    have g : 3^(L+1)*(2*x-1)+3^(L+1) = 2*(3^(L+1)*x) := by
      rw [← Nat.mul_succ, show (2*x-1).succ = 2*x from t]; ac_rfl
    rw [Nat.mul_add,Nat.mul_one] at e
    omega

private theorem leadEntry {L a x X : Nat} (ha : 2 ≤ a)
    (r : Run x (List.replicate L 1 ++ [a,1]) X) (dx : D (L+1) ∣ 2*x-1) :
    ∃ y, 0 < y ∧ y < x ∧ OddN y ∧
      AffineLock (leadP L) (2*D (L+1)) ((2^(L+1) : Nat) : Int) x y := by
  have ox := (oddEnds r).1
  obtain ⟨pos,e,t⟩ := lossSpec L x ox
  refine makeLock (leadPrice L).1 ox e pos ?_ ?_
  · apply (modulus (L+1)).2.2.1.dvd_of_dvd_mul_left
    rw [t]
    exact Nat.dvd_add (Nat.dvd_trans dx (Nat.dvd_mul_left _ _)) (Nat.dvd_refl _)
  · cases L with
    | zero =>
      obtain ⟨u,h,_⟩ := r
      have hx := exitFour ha h
      change 4 ∣ 3*(x+1)-2
      omega
    | succ L =>
      obtain ⟨u,h,_⟩ := splitRun r
      have f : 4 ∣ 2^(L.succ+1) := Nat.pow_dvd_pow 2 (by omega : 2 ≤ L.succ+1)
      exact Nat.dvd_sub (Nat.dvd_trans (Nat.dvd_trans f (onesDiv h)) (Nat.dvd_mul_left _ _)) f

private theorem leadMove {L a x X : Nat} (r : Run x (List.replicate L 1 ++ [a,1]) X) :
    2^(L+(a+1))*(2*X-1) = 3^(L+1+1)*(2*x-1)+D (L+1)*3 := by
  obtain ⟨ox,oX⟩ := oddEnds r
  unfold OddN at ox oX
  obtain ⟨u,h,g⟩ := splitRun r
  obtain ⟨v,hv,w,hw,hwX,_⟩ := g
  subst w
  have e := onesEq h
  have f := hv.2.2.2
  have j : 3*v+1 = 2*X := hw.2.2.2
  have d := (modulus (L+1)).2.1
  have sub : 2*x-1+1 = 2*x := by omega
  have left : 2^a*(2*X-1)+6 = 9*(u+1) := by
    rw [show 2*X-1 = 3*v by omega,Nat.mul_left_comm,← f]
    omega
  have right : 3^L*(2*x-1)+3^L = 2*(3^L*x) := by
    rw [← Nat.mul_succ, show (2*x-1).succ = 2*x from sub]; ac_rfl
  have lifted := congrArg (fun n => 2^L*n) left
  change 2^L*(2^a*(2*X-1)+6) = 2^L*(9*(u+1)) at lifted
  rw [Nat.mul_add, Nat.mul_left_comm (2^L) 9, ← e, Nat.mul_add (3^L),Nat.mul_one] at lifted
  simp only [Nat.pow_succ] at d
  rw [Nat.pow_add,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,
      show 2^L*(2^a*2)*(2*X-1) = 2*(2^L*(2^a*(2*X-1))) by ac_rfl,
      show 3^L*3*3*(2*x-1) = 9*(3^L*(2*x-1)) by grind only]
  omega

private theorem leadSum (L a : Nat) :
    betaW (List.replicate L 1 ++ [a,1]) = L+(a+1) := by
  rw [betaJoin,(onesWeight L).2]; rfl

theorem leadingTile :
    ∀ L a b x X Z : Nat, 2 ≤ a → 2 ≤ b →
      Run x (List.replicate L 1 ++ [a, 1]) X →
      Run X (List.replicate L 1 ++ [b, 1]) Z →
      (D (L+1) ∣ 2*x-1 ↔ D (L+1) ∣ 2*X-1) ∧
      (D (L+1) ∣ 2*x-1 → ∃ y Y : Nat, 0 < y ∧ y < x ∧
        let lock := AffineLock (5 * 3^(L+1) - 2^(L+3)) (2 * D (L+1)) ((2 : Int)^(L+1))
        lock x y ∧ Run y (List.replicate L 1 ++ [a-1, 2]) Y ∧ lock X Y) := by
  intro L a b x X Z ha hb h g
  have move := leadMove h
  have inv := invariantD move
  refine ⟨inv,?_⟩
  intro dx
  obtain ⟨y,py,ly,_,l⟩ := leadEntry ha h dx
  obtain ⟨Y,_,_,o,r⟩ := leadEntry hb g (inv.mp dx)
  refine ⟨y,Y,py,ly,?_⟩
  dsimp only
  rw [← show ((2^(L+1) : Nat) : Int) = (2 : Int)^(L+1) by simp]
  refine ⟨l,?_,r⟩
  obtain ⟨_,ix,tx⟩ := lossSpec L x (oddEnds h).1
  obtain ⟨_,iX,tX⟩ := lossSpec L X (oddEnds h).2
  have diff := extraDelta (List.replicate L 1) ha
  rw [(onesWeight L).2] at diff
  refine deficitRun (Nat.mul_pos (by decide : 0 < 2) (modulus (L+1)).1) h o ?_
    (by simp) ?_ diff (a := loss L x) (b := loss L X)
    (by rw [lockNat.mp l,ix]) (by rw [lockNat.mp r,iX]) ?_
  · intro i hi
    simp at hi
    omega
  · rw [leadSum,betaJoin,(onesWeight L).2]; simp only [betaW]; omega
  · have pow : 2^(L+(a+1)) = 2^(L+(a-1))*4 := by
      rw [show L+(a+1) = L+(a-1)+2 by omega,Nat.pow_add]
    rw [leadSum, List.length_append, List.length_replicate,
      show L+[a,1].length = L+1+1 by simp [Nat.add_assoc]]
    apply Nat.mul_left_cancel (by decide : 0 < 2)
    rw [Nat.mul_left_comm, tX, Nat.mul_add, Nat.mul_left_comm (2^(L+(a+1))), move,
        Nat.mul_add 2, Nat.mul_left_comm 2 (3^(L+1+1)),tx,pow,Nat.pow_succ (n := 3) (m := L+1)]
    grind only


/- Realize the infinite visitor from its initial odd integer. Determinism
   then identifies every finite block with the one supplied by its tile. -/
private theorem splitTwos (n : Nat) (hn : 0 < n) :
    ∃ e z, OddN z ∧ n = 2^e*z := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases o : n%2 = 1
    · exact ⟨0,n,o,by simp⟩
    obtain ⟨e,z,oz,h⟩ := ih (n/2) (by omega) (by omega)
    refine ⟨e+1,z,oz,?_⟩
    rw [Nat.pow_succ',Nat.mul_assoc,← h]
    omega

private theorem fromOdd {y : Nat} (oy : OddN y) : ∃ Y : Orbit, Y.x 0 = y := by
  have step : ∀ x, ∃ t : Nat × Nat, OddN x → syrStep x t.1 t.2 := by
    intro x
    obtain ⟨e,z,o,h⟩ := splitTwos (3*x+1) (by omega)
    refine ⟨(e,z),fun ox => ⟨ox,?_,o,h⟩⟩
    change 0 < e
    cases e with
    | zero => simp at h; unfold OddN at o ox; omega
    | succ => omega
  let f := fun x => Classical.choose (step x)
  let u : Nat → Nat := Nat.rec y (fun _ x => (f x).2)
  let g := fun i => (f (u i)).1
  have odd : ∀ i, OddN (u i) := by
    intro i
    induction i with
    | zero => exact oy
    | succ i ih => exact (Classical.choose_spec (step (u i)) ih).2.2.1
  have s : ∀ i, syrStep (u i) (g i) (u (i+1)) :=
    fun i => Classical.choose_spec (step (u i)) (odd i)
  exact ⟨⟨u,g,Nat.rec 0 (fun i b => b+g i),odd,fun i => (s i).2.1,
    fun i => (s i).2.2.2,rfl,fun _ => rfl⟩,rfl⟩

private def reads (X : Orbit) (i : Nat) (w : List Nat) :=
  ∀ j (hj : j < w.length), X.e (i+j) = w[j]

private theorem readRun (X : Orbit) (i : Nat) (w : List Nat) (h : reads X i w) :
    Run (X.x i) w (X.x (i+w.length)) := by
  induction w generalizing i with
  | nil => exact ⟨rfl,X.odd i⟩
  | cons e w ih =>
    have e0 : X.e i = e := h 0 (by simp)
    rw [List.length_cons,show i+(w.length+1) = i+1+w.length by omega]
    refine ⟨X.x (i+1),?_,ih (i+1) ?_⟩
    · rw [← e0]
      exact ⟨X.odd i,X.gap i,X.odd _,X.step i⟩
    · intro j hj
      rw [show i+1+j = i+(j+1) by omega]
      exact h (j+1) (by simp [hj])

private theorem followRun (X : Orbit) (i : Nat) {w : List Nat} {z : Nat} (h : Run (X.x i) w z) :
    X.x (i+w.length) = z ∧ X.B (i+w.length) = X.B i + betaW w ∧ reads X i w := by
  induction w generalizing i with
  | nil => exact ⟨h.1,rfl,by intro j hj; simp at hj⟩
  | cons e w ih =>
    obtain ⟨u,s,t⟩ := h
    have a := (X.step i).symm.trans s.2.2.2
    have eg := Nat.le_antisymm (gapOrder s.2.2.1 a.symm) (gapOrder (X.odd _) a)
    rw [eg] at a
    have eq := Nat.mul_left_cancel (Nat.pow_pos (by decide)) a
    subst u
    obtain ⟨endEq,clock,word⟩ := ih (i+1) t
    rw [List.length_cons,show i+(w.length+1) = i+1+w.length by omega]
    refine ⟨endEq,by rw [clock,X.accum,eg,betaW,Nat.add_assoc],?_⟩
    intro j hj
    cases j with
    | zero => exact eg
    | succ j =>
      rw [show i+j.succ = i+1+j by omega]
      exact word j (by simpa using hj)

private theorem fixedCut {w : Nat → List Nat} {k : Nat} (len : ∀ t, (w t).length = k)
    (t : Nat) : cut 0 w t = k*t := by
  induction t with
  | zero => simp [cut]
  | succ t ih => rw [cut,ih,len,Nat.mul_succ]

private theorem pairedOrbit {X : Orbit} {h v : Nat → List Nat} {p c s k : Nat}
    (entry : Nat → Prop) (init : entry (X.x 0)) (hp : 0 < p) (cheap : p < c)
    (hk : 0 < k) (lh : ∀ t, (h t).length = k) (lv : ∀ t, (v t).length = k)
    (sums : ∀ t, betaW (h t) = betaW (v t)) (words : OrbitWords X 0 h)
    (tile : ∀ t x z u, Run x (h t) z → Run z (h (t+1)) u → entry x →
      entry z ∧ ∃ y w, 0 < y ∧ y < x ∧ AffineLock p c (s : Int) x y ∧
        Run y (v t) w ∧ AffineLock p c (s : Int) z w) :
    ∃ Y : Orbit, Y.x 0 < X.x 0 ∧ OrbitWords Y 0 v ∧
      (∀ t, AffineLock p c (s : Int) (X.x (k*t)) (Y.x (k*t))) ∧
      (BoundedScore X → Improves Y X ∧ Escapes Y) := by
  have host (t : Nat) : Run (X.x (k*t)) (h t) (X.x (k*(t+1))) := by
    have a : reads X (cut 0 h t) (h t) := words t
    rw [fixedCut lh] at a
    simpa only [lh,Nat.mul_succ] using readRun X _ _ a
  have ok : ∀ t, entry (X.x (k*t)) := by
    intro t
    induction t with
    | zero => simpa using init
    | succ t ih => exact (tile t _ _ _ (host t) (host (t+1)) ih).1
  have links := fun t => (tile t _ _ _ (host t) (host (t+1)) (ok t)).2
  obtain ⟨y,_,_,ly,l,r,_⟩ := links 0
  obtain ⟨Y,startY⟩ := fromOdd (oddEnds r).1
  have next (t : Nat) (a : AffineLock p c (s : Int) (X.x (k*t)) (Y.x (k*t))) :
      Run (Y.x (k*t)) (v t) (Y.x (k*(t+1))) ∧
      AffineLock p c (s : Int) (X.x (k*(t+1))) (Y.x (k*(t+1))) := by
    obtain ⟨u,w,_,_,b,f,g⟩ := links t
    have same := Nat.succ.inj (Nat.mul_left_cancel (Nat.lt_trans hp cheap)
      ((lockNat.mp a).trans (lockNat.mp b).symm))
    subst u
    have e := (followRun Y _ f).1
    rw [lv,← Nat.mul_succ] at e
    rw [e]
    exact ⟨f,g⟩
  have locks : ∀ t, AffineLock p c (s : Int) (X.x (k*t)) (Y.x (k*t)) := by
    intro t
    induction t with
    | zero => simpa [startY] using l
    | succ t ih => exact (next t ih).2
  have visitor := fun t => (next t (locks t)).1
  refine ⟨Y,by simpa [startY] using ly,?_,locks,?_⟩
  · intro t
    rw [fixedCut lv]
    exact (followRun Y _ (visitor t)).2.2
  · intro fin
    have clocks : ∀ t, Y.B (k*t) = X.B (k*t) := by
      intro t
      induction t with
      | zero => simp [Y.base,X.base]
      | succ t ih =>
        have a := (followRun X _ (host t)).2.1
        have b := (followRun Y _ (visitor t)).2.1
        rw [lh, sums] at a
        rw [lv,ih] at b
        rw [Nat.mul_succ,b,a]
    refine affineImproves hp (Nat.lt_trans hp cheap) hp cheap (A := s) ?_ fin
    intro n
    have ge := Nat.le_mul_of_pos_left n hk
    exact ⟨k*n,k*n,ge,ge,Nat.le_of_eq (lockNat.mp (locks n)),by rw [clocks]; ac_rfl⟩


theorem trailingOrbit :
    ∀ (m : Nat) (X : Orbit) (a : Nat → Nat),
      1 ≤ m → (∀ t, 2 ≤ a t) → D m ∣ 3 * X.x 0 + 1 →
      OrbitWords X 0 (fun t => trailingHost m (a t)) →
      ∃ Y : Orbit, Y.x 0 < X.x 0 ∧
        OrbitWords Y 0 (fun t => trailingVisitor m (a t)) ∧
        (∀ t, AffineLock (trailingP m) (2 * D m) (2 * (D (m-1) : Int))
          (X.x ((m+1)*t)) (Y.x ((m+1)*t))) ∧
        (BoundedScore X → Improves Y X ∧ Escapes Y) := by
  intro m X a hm ha dx words
  have pr := trailingPrice hm
  have data := fun t => trailWords hm (ha t)
  rw [← show ((2*D (m-1) : Nat) : Int) = 2*(D (m-1) : Int) by simp]
  refine pairedOrbit (fun x => D m ∣ 3*x+1) dx pr.2.1 (by omega) (by omega)
    (fun t => (data t).1) (fun t => (data t).2.1)
    (fun t => (data t).2.2.1.trans (data t).2.2.2.1.symm) words ?_
  intro t x z u h g d
  obtain ⟨_,inv,f⟩ := trailingTile m (a t) x z hm (ha t) h
  obtain ⟨v,e,_⟩ := g
  exact ⟨inv.mp d,by simpa using f d (exitFour (ha (t+1)) e)⟩

theorem leadingOrbit :
    ∀ (L : Nat) (X : Orbit) (a : Nat → Nat),
      (∀ t, 2 ≤ a t) → D (L+1) ∣ 2 * X.x 0 - 1 →
      OrbitWords X 0 (fun t => List.replicate L 1 ++ [a t, 1]) →
      ∃ Y : Orbit, Y.x 0 < X.x 0 ∧
        OrbitWords Y 0 (fun t => List.replicate L 1 ++ [a t - 1, 2]) ∧
        (∀ t, AffineLock (5 * 3^(L+1) - 2^(L+3)) (2 * D (L+1)) ((2 : Int)^(L+1))
          (X.x ((L+2)*t)) (Y.x ((L+2)*t))) ∧
        (BoundedScore X → Improves Y X ∧ Escapes Y) := by
  intro L X a ha dx words
  have pr := leadPrice L
  rw [← show ((2^(L+1) : Nat) : Int) = (2 : Int)^(L+1) by simp]
  have lt : leadP L < 2*D (L+1) := by
    have : 0 < 3^(L+1) := Nat.pow_pos (by decide)
    omega
  refine pairedOrbit (fun x => D (L+1) ∣ 2*x-1) dx pr.1 lt (by omega)
    (fun t => by simp) (fun t => by simp) ?_ words ?_
  · intro t
    have := ha t
    rw [leadSum,betaJoin,(onesWeight L).2]
    simp only [betaW]
    omega
  · intro t x z u h g d
    obtain ⟨inv,f⟩ := leadingTile L (a t) (a (t+1)) x z u (ha t) (ha _) h g
    exact ⟨inv.mp d,by simpa [leadP] using f d⟩


private theorem twosRun (n t : Nat) :
    Run (1+2*(4^n*t)) (List.replicate n 2) (1+2*(3^n*t)) := by
  induction n generalizing t with
  | zero => exact ⟨rfl,by unfold OddN; omega⟩
  | succ n ih =>
    rw [List.replicate_succ,Nat.pow_succ,Nat.pow_succ, Nat.mul_assoc (3^n)]
    exact ⟨1+2*(4^n*(3*t)),⟨by unfold OddN; omega, by decide,
      by unfold OddN; omega,by grind only⟩,ih (3*t)⟩

theorem unpaddedEscape :
    ∀ N k minStart : Nat, 0 < k →
      ∃ x y X Y : Nat, minStart ≤ x ∧ 0 < y ∧ y < x ∧ ¬ (3 ∣ x+1) ∧
        Run x (List.replicate (N+1) 2) X ∧ Run y (List.replicate (N+1) 2) Y ∧
        1 + 2^k * (y-1) = x ∧ 1 + 2^k * (Y-1) = X ∧ Y < X := by
  intro N k minStart hk
  let t := 3*(minStart+1)
  have big : minStart < t := by unfold t; omega
  have mul : 1 < 2^k := Nat.one_lt_pow (by omega) (by decide)
  have gap (a : Nat) (ha : 0 < a) :
      1+2*(a*t) < 1+2*(a*(2^k*t)) ∧ minStart ≤ 1+2*(a*(2^k*t)) := by
    have g : t < 2^k*t := by
      simpa using Nat.mul_lt_mul_of_pos_right mul (show 0 < t by omega)
    have u := Nat.mul_lt_mul_of_pos_left g ha
    have v := Nat.le_mul_of_pos_left t ha
    omega
  have front := gap (4^(N+1)) (Nat.pow_pos (by decide))
  have back := gap (3^(N+1)) (Nat.pow_pos (by decide))
  refine ⟨_,_,_,_,front.2,by omega,front.1,?_,twosRun (N+1) (2^k*t),twosRun (N+1) t,
    ?_,?_,back.1⟩
  · have d : 3 ∣ 2*(4^(N+1)*(2^k*t)) := by
      exact ⟨2*(4^(N+1)*(2^k*(minStart+1))),by unfold t; ac_rfl⟩
    omega
  · rw [Nat.add_sub_cancel_left]; ac_rfl
  · rw [Nat.add_sub_cancel_left]; ac_rfl

theorem unpaddedNineBridge :
    ∀ x : Nat, x % 262144 = 235349 →
      ∃ y X Y : Nat, 0 < y ∧ y < x ∧ x = 2*y-1 ∧
        Run x [9] X ∧ Run y [1,2,2,2,1,8] Y ∧ 256*Y = 243*X+7 := by
  intro x hx
  obtain ⟨t,ht⟩ : ∃ t, x = 235349+262144*t :=
    ⟨x/262144,by rw [← hx,Nat.mod_add_div]⟩
  subst x
  refine ⟨117675+131072*t,1379+1536*t,1309+1458*t,by omega,by omega,by omega,
    realize (by unfold OddN; omega) (by simp) ?_,realize (by unfold OddN; omega) (by simp) ?_,
    by omega⟩
  · change 3*(235349+262144*t)+1 = 512*(1379+1536*t)
    omega
  · change 729*(117675+131072*t)+1549 = 65536*(1309+1458*t)
    omega

/-- Compare the two consecutive lifts before cancelling their odd multiplier. -/
private theorem liftBudget {E F k A p y z u v r : Nat}
    (oa : OddN A) (op : OddN p) (ou : OddN u) (ov : OddN v)
    (a : A*y+r = 2^F*u) (b : A*z+r = 2^F*v)
    (step : 2^k*z = 2^k*y+p*2^(E+1)) : k+F ≤ E := by
  have eq : 2^(k+F)*v = 2^(k+F)*u + (A*p)*2^(E+1) := by
    rw [Nat.pow_add,Nat.mul_assoc,← b,Nat.mul_assoc (2^k) (2^F),← a,
        Nat.mul_add, Nat.mul_left_comm (2^k) A, step]
    grind only
  have le : u ≤ v := Nat.le_of_mul_le_mul_left (c := 2^(k+F)) (by omega) (Nat.pow_pos (by decide))
  obtain ⟨t,ht⟩ : ∃ t, v = u+2*t := by
    unfold OddN at ou ov
    exact ⟨(v-u)/2,by omega⟩
  rw [ht,Nat.mul_add] at eq
  have diff := Nat.add_left_cancel eq
  rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm, ← Nat.mul_assoc (A*p)] at diff
  have dvd : 2^(k+F) ∣ A*p*2^E :=
    ⟨t,(Nat.mul_right_cancel (by decide : 0 < 2) diff).symm⟩
  have cop := ((oddCoprime oa).mul_left (oddCoprime op)).symm.pow_left (k+F)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_dvd (Nat.pow_pos (by decide)) (cop.dvd_of_dvd_mul_left dvd))

theorem fullCylinderBudget :
    ∀ (h v : List Nat) (k p : Nat) (s : Int),
      OddN p →
      (∃ r : Nat, ∀ t : Nat, ∃ x y X Y : Nat,
        x = r + 2^(betaW h + 1)*t ∧
        (2 : Int)^k * (y : Int) = (p : Int) * (x : Int) + s ∧
        Run x h X ∧ Run y v Y) →
      k + betaW v ≤ betaW h := by
  rintro h v k p s op ⟨r,f⟩
  obtain ⟨x,y,_,u,hx,l,_,a⟩ := f 0
  obtain ⟨X,z,_,w,hX,m,_,b⟩ := f 1
  simp only [Nat.mul_zero,Nat.add_zero] at hx
  simp only [Nat.mul_one] at hX
  subst x X
  refine liftBudget (E := betaW h) (k := k) (by unfold OddN; rw [Nat.pow_mod]; simp)
    op (oddEnds a).2 (oddEnds b).2 (wordEq a) (wordEq b) ?_
  rw [← Int.ofNat_inj]
  simp at m ⊢
  rw [m,l,Int.mul_add]
  ac_rfl

end Round4
end GrowingTrainsV2

