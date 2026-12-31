/- Standalone Lean 4.37.1 solution for Campaign #18 (collatz_gt_pure_dyadic_capstone).
   Built on GrowingTrainsV2.Round5; zero sorry, zero Mathlib, zero native_decide. -/
/- Standalone Lean 4.37.1 solution for Campaign #16 (collatz_gt_tree_rigidity).
   Built on frozen GrowingTrainsV2 definitions; zero sorry, zero Mathlib, zero native_decide. -/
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

namespace GrowingTrainsV2.Round5

private theorem gapsPositive {x z : Nat} {v : List Nat} (h : Run x v z) :
    ∀ e ∈ v, 0 < e := by
  induction v generalizing x with
  | nil => simp
  | cons f v ih =>
    obtain ⟨w, step, tail⟩ := h
    intro e mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact step.2.1
    · exact ih tail e mem

/-- An affine image of a full host cylinder. The forced run leaves exactly r bits. -/
structure Cylinder where
  x0 : Nat
  y0 : Nat
  z0 : Nat
  p : Nat
  k : Nat
  r : Nat
  word : List Nat
  hostOdd : OddN x0
  pOdd : OddN p
  rPos : 0 < r
  baseRun : Run y0 word z0
  singular : 2 ^ r ∣ 3 * z0 + 1

def Cylinder.width (C : Cylinder) : Nat := C.k + (betaW C.word + C.r)
def Cylinder.host (C : Cylinder) (t : Nat) : Nat := C.x0 + 2 ^ C.width * t
def Cylinder.visitor (C : Cylinder) (t : Nat) : Nat :=
  C.y0 + 2 ^ (betaW C.word + C.r) * (C.p * t)
def Cylinder.last (C : Cylinder) (t : Nat) : Nat :=
  C.z0 + 2 ^ C.r * (3 ^ C.word.length * (C.p * t))

theorem Cylinder.lock (C : Cylinder) (s : Int)
    (base : (2 : Int) ^ C.k * (C.y0 : Int) = (C.p : Int) * (C.x0 : Int) + s)
    (t : Nat) :
    (2 : Int) ^ C.k * (C.visitor t : Int) = (C.p : Int) * (C.host t : Int) + s := by
  simp only [Cylinder.visitor, Cylinder.host, Cylinder.width, Int.natCast_add,
    Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int, Int.pow_add, Int.mul_add]
  rw [base]
  ac_rfl

private theorem hostOddLift (C : Cylinder) (t : Nat) : OddN (C.host t) := by
  have widthPos : 1 ≤ C.width := by
    unfold Cylinder.width
    have := C.rPos
    omega
  have even : 2 ∣ 2 ^ C.width * t :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 widthPos)
      (Nat.dvd_mul_right _ _)
  have h := Nat.dvd_iff_mod_eq_zero.mp even
  have base : C.x0 % 2 = 1 := C.hostOdd
  unfold Cylinder.host OddN
  omega

private theorem liftRun (C : Cylinder) (t : Nat) : Run (C.visitor t) C.word (C.last t) := by
  have even : 2 ∣ 2 ^ C.r * (3 ^ C.word.length * (C.p * t)) :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 C.rPos) (Nat.dvd_mul_right _ _)
  have zOdd := (oddEnds C.baseRun).2
  have h := Nat.dvd_iff_mod_eq_zero.mp even
  apply realize (w := C.word) (z := C.last t)
  · unfold OddN Cylinder.last at *
    omega
  · exact gapsPositive C.baseRun
  · unfold Cylinder.visitor Cylinder.last
    rw [Nat.mul_add, Nat.add_right_comm, wordEq C.baseRun, Nat.mul_add, Nat.pow_add]
    ac_rfl

private theorem liftDvd (q A : Nat) (odd : OddN A) (n : Nat) :
    ∃ t : Nat, 2 ^ n ∣ q + A * t := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨t, b, eq⟩ := ih
    by_cases even : b % 2 = 0
    · refine ⟨t, ?_⟩
      rw [eq, Nat.pow_succ]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_iff_mod_eq_zero.mpr even)
    · refine ⟨t + 2 ^ n, ?_⟩
      have hb : 2 ∣ b + A := by
        apply Nat.dvd_iff_mod_eq_zero.mpr
        unfold OddN at odd
        omega
      rw [Nat.mul_add, ← Nat.add_assoc, eq, Nat.mul_comm A, ← Nat.mul_add, Nat.pow_succ]
      exact Nat.mul_dvd_mul_left _ hb

private theorem nextAffine (C : Cylinder) :
    ∃ q A : Nat, OddN A ∧ ∀ t, 3 * C.last t + 1 = 2 ^ C.r * (q + A * t) := by
  obtain ⟨q, hq⟩ := C.singular
  refine ⟨q, 3 ^ (C.word.length + 1) * C.p, ?_, ?_⟩
  · have hp : C.p % 2 = 1 := C.pOdd
    have h3 : 3 ^ (C.word.length + 1) % 2 = 1 := by rw [Nat.pow_mod]; simp
    unfold OddN
    rw [Nat.mul_mod, hp, h3]
  · intro t
    unfold Cylinder.last
    rw [Nat.mul_add, Nat.add_right_comm, hq, Nat.mul_add, Nat.pow_succ]
    ac_rfl

private theorem gapBound {x e z N : Nat} (step : syrStep x e z)
    (hd : 2 ^ N ∣ 3 * x + 1) : N ≤ e := by
  obtain ⟨_, _, hz, he⟩ := step
  obtain ⟨b, hb⟩ := hd
  exact gapOrder hz (he.symm.trans hb)

private theorem compareRun {x y z : Nat} {u v : List Nat}
    (hu : Run x u y) (hv : Run x v z) :
    v <+: u ∨ ∃ e tail w, v = u ++ e :: tail ∧ syrStep y e w := by
  induction u generalizing x v with
  | nil =>
    obtain ⟨rfl, _⟩ := hu
    cases v with
    | nil => exact Or.inl (List.prefix_refl _)
    | cons e t => obtain ⟨w, hw, _⟩ := hv; exact Or.inr ⟨e, t, w, rfl, hw⟩
  | cons a u ih =>
    cases v with
    | nil => exact Or.inl List.nil_prefix
    | cons b v =>
      obtain ⟨j, ⟨_, _, oj, hj⟩, uj⟩ := hu
      obtain ⟨k, ⟨_, _, ok, hk⟩, vk⟩ := hv
      have eq := hj.symm.trans hk
      have : a = b := Nat.le_antisymm (gapOrder ok eq.symm) (gapOrder oj eq)
      subst b
      have : j = k := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 2)) eq
      subst k
      rcases ih uj vk with ⟨tail, ht⟩ | ⟨e, tail, w, he, hw⟩
      · exact Or.inl ⟨tail, congrArg (List.cons a) ht⟩
      · exact Or.inr ⟨e, tail, w, congrArg (List.cons a) he, hw⟩

structure Leaf where
  residue : Nat
  depth : Nat
  word : List Nat

def Leaf.contains (L : Leaf) (x : Nat) : Prop := x % 2 ^ L.depth = L.residue

private theorem betaAppend (u v : List Nat) :
    betaW (u ++ v) = betaW u + betaW v := by
  induction u with
  | nil => simp [betaW]
  | cons e u ih => simp [betaW, ih, Nat.add_assoc]

private theorem leafBound (leaves : List Leaf) :
    ∃ B : Nat, ∀ L ∈ leaves, L.depth ≤ B ∧ betaW L.word < B := by
  induction leaves with
  | nil => exact ⟨0, by simp⟩
  | cons hd more ih =>
    obtain ⟨B, hb⟩ := ih
    refine ⟨max (max hd.depth (betaW hd.word + 1)) B, ?_⟩
    intro L hL
    rcases List.mem_cons.mp hL with same | mem
    · subst L
      have h₁ := Nat.le_max_left hd.depth (betaW hd.word + 1)
      have h₂ := Nat.le_max_right hd.depth (betaW hd.word + 1)
      have h₃ := Nat.le_max_left (max hd.depth (betaW hd.word + 1)) B
      constructor <;> omega
    · have h₁ := hb L mem
      have h₂ := Nat.le_max_right (max hd.depth (betaW hd.word + 1)) B
      omega

/-- The selected leaf contains a positive odd lift and agrees with the singular
    lift to at least its full depth. Disjointness is unnecessary. -/
theorem FixedWordTreeRigidity (C : Cylinder) (leaves : List Leaf)
    (cover : ∀ t, ∃ L ∈ leaves, L.contains (C.host t))
    (valid : ∀ t L, L ∈ leaves → L.contains (C.host t) →
      ∃ z, Run (C.visitor t) L.word z) :
    ∃ t L, L ∈ leaves ∧ L.contains (C.host t) ∧ OddN (C.host t) ∧
      0 < C.host t ∧ L.word <+: C.word ∧
      2 ^ L.depth ∣ 3 * C.last t + 1 := by
  obtain ⟨B, hB⟩ := leafBound leaves
  obtain ⟨q, A, hA, eq⟩ := nextAffine C
  obtain ⟨t, ht⟩ := liftDvd q A hA B
  have div : 2 ^ B ∣ 3 * C.last t + 1 := by
    rw [eq]
    exact Nat.dvd_trans ht (Nat.dvd_mul_left _ _)
  obtain ⟨L, mem, contains⟩ := cover t
  obtain ⟨z, run⟩ := valid t L mem contains
  have odd := hostOddLift C t
  have pos : 0 < C.host t := by unfold OddN at odd; omega
  obtain ⟨depth, budget⟩ := hB L mem
  refine ⟨t, L, mem, contains, odd, pos, ?_,
    Nat.dvd_trans (Nat.pow_dvd_pow 2 depth) div⟩
  rcases compareRun (liftRun C t) run with pre | ⟨e, tail, w, hw, step⟩
  · exact pre
  · have big := gapBound step div
    have small : e ≤ betaW L.word := by
      rw [hw, betaAppend, betaW]
      omega
    omega

private theorem onesFrom {x M : Nat} (div : 2 ^ (M+1) ∣ x+1) :
    ∃ z, Run x (List.replicate M 1) z := by
  obtain ⟨b, hb⟩ := div
  let z := 2 * (3 ^ M * b) - 1
  have pos : 0 < 3 ^ M * b := by
    have bp : 0 < b := by
      apply Nat.pos_of_ne_zero
      intro h
      simp [h] at hb
    exact Nat.mul_pos (Nat.pow_pos (by decide)) bp
  have odd : OddN z := by unfold OddN z; omega
  refine ⟨z, realize odd ?_ ?_⟩
  · intro e he
    simp [(List.mem_replicate.mp he).2]
  · obtain ⟨hr, hβ⟩ := onesWeight M
    rw [hβ] at hr
    rw [List.length_replicate, hβ]
    have hz : z + 1 = 2 * (3 ^ M * b) := by unfold z; omega
    have eq : 3 ^ M * (x+1) = 2 ^ M * (z+1) := by
      rw [hb, hz, Nat.pow_succ]
      ac_rfl
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one] at eq
    omega

/-- A literal positive lift with the minimum gap followed by M unit gaps. -/
theorem AllOnesVariableGapObstruction (C : Cylinder) (M : Nat) :
    ∃ t z, OddN (C.host t) ∧ 0 < C.host t ∧
      Run (C.visitor t) (C.word ++ C.r :: List.replicate M 1) z := by
  obtain ⟨q, A, hA, eq⟩ := nextAffine C
  obtain ⟨t, ht⟩ := liftDvd (q+1) A hA (M+1)
  have d : 2 ^ (M+1) ∣ (q + A*t) + 1 := by simpa [Nat.add_right_comm] using ht
  obtain ⟨z, hz⟩ := onesFrom d
  have odd : OddN (q + A*t) := (oddEnds hz).1
  have h := hostOddLift C t
  refine ⟨t, z, h, ?_, runJoin (liftRun C t) ⟨q + A*t, ?_, hz⟩⟩
  · unfold OddN at h
    omega
  · exact ⟨(oddEnds (liftRun C t)).2, C.rPos, odd, eq t⟩


/-- Cross-multiplied endpoint slope bound for a fixed common positive scale. -/
def PriceLower (P D : Nat) (v : List Nat) : Prop :=
  D * 2 ^ betaW v ≤ P * 3 ^ v.length

theorem FixedWordTreePrice (C : Cylinder) (leaves : List Leaf) (P D : Nat)
    (cover : ∀ t, ∃ L ∈ leaves, L.contains (C.host t))
    (valid : ∀ t L, L ∈ leaves → L.contains (C.host t) →
      ∃ z, Run (C.visitor t) L.word z)
    (lower : ∀ u, u <+: C.word → PriceLower P D u) :
    ∃ L ∈ leaves, PriceLower P D L.word := by
  obtain ⟨_, L, mem, _, _, _, pre, _⟩ := FixedWordTreeRigidity C leaves cover valid
  exact ⟨L, mem, lower _ pre⟩

private theorem priceOnes (P D : Nat) (body : List Nat) (n : Nat)
    (lower : PriceLower P D body) :
    PriceLower P D (body ++ List.replicate n 1) := by
  have hβ := (onesWeight n).2
  unfold PriceLower at *
  rw [betaAppend, hβ, List.length_append, List.length_replicate, Nat.pow_add, Nat.pow_add]
  calc
    _ = (D * 2 ^ betaW body) * 2 ^ n := by ac_rfl
    _ ≤ (P * 3 ^ body.length) * 2 ^ n := Nat.mul_le_mul_right _ lower
    _ ≤ (P * 3 ^ body.length) * 3 ^ n :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by ac_rfl

theorem AllOnesObstructsBoundedVisitor (C : Cylinder) (P D M : Nat)
    (lower : ∀ u, u <+: C.word → PriceLower P D u)
    (next : PriceLower P D (C.word ++ [C.r])) :
    ∃ t z, OddN (C.host t) ∧ 0 < C.host t ∧
      Run (C.visitor t) (C.word ++ C.r :: List.replicate M 1) z ∧
      ∀ u, u <+: C.word ++ C.r :: List.replicate M 1 → PriceLower P D u := by
  obtain ⟨t, z, odd, pos, run⟩ := AllOnesVariableGapObstruction C M
  refine ⟨t, z, odd, pos, run, ?_⟩
  intro u hu
  let body := C.word ++ [C.r]
  change PriceLower P D body at next
  have eq : body ++ List.replicate M 1 = C.word ++ C.r :: List.replicate M 1 := by
    simp [body, List.append_assoc]
  rw [← eq] at hu
  rcases List.prefix_or_prefix_of_prefix hu (List.prefix_append body (List.replicate M 1)) with
      short | long
  · rcases List.prefix_or_prefix_of_prefix short (List.prefix_append C.word [C.r]) with
        before | after
    · exact lower _ before
    · obtain ⟨tail, rfl⟩ := List.prefix_iff_exists_append_eq.mp after
      have ht : tail <+: [C.r] := (List.prefix_append_right_inj C.word).mp short
      rcases List.prefix_cons_iff.mp ht with empty | ⟨rest, rfl, hrest⟩
      · simpa [empty] using lower C.word (List.prefix_refl C.word)
      · obtain rfl := List.prefix_nil.mp hrest
        exact next
  · obtain ⟨tail, rfl⟩ := List.prefix_iff_exists_append_eq.mp long
    have ht := (List.prefix_append_right_inj body).mp hu
    rw [(List.prefix_replicate_iff.mp ht).2]
    exact priceOnes P D body tail.length next

private theorem oddFactor (n : Nat) (pos : 0 < n) :
    ∃ e y : Nat, OddN y ∧ 2 ^ e * y = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : OddN n
    · exact ⟨0, n, h, by simp⟩
    · unfold OddN at h
      have h₁ : 0 < n / 2 := by omega
      have h₂ : n / 2 < n := by omega
      obtain ⟨e, y, hy, eq⟩ := ih (n / 2) h₂ h₁
      refine ⟨e+1, y, hy, ?_⟩
      rw [Nat.pow_succ, Nat.mul_right_comm, eq]
      omega

private theorem leadHost (t : Nat) :
    Run (5859 + 32768*t) [1,8,1] (155 + 864*t) ∧
    Run (155 + 864*t) [1,2,1] (263 + 1458*t) := by
  constructor
  · apply realize (by unfold OddN; omega)
    · simp
    · change 27 * (5859 + 32768*t) + 527 = 1024 * (155 + 864*t)
      omega
  · apply realize (by unfold OddN; omega)
    · simp
    · change 27 * (155 + 864*t) + 23 = 16 * (263 + 1458*t)
      omega

/-- Both incoming locks on the entire H8/L cylinder, sharing the final gap. -/
theorem VariableGapHighToLowEscape (t : Nat) :
    let x := 5859 + 32768*t
    let X := 155 + 864*t
    let y₁ := 2289 + 12800*t
    let y₂ := 1717 + 9600*t
    Run x [1,8,1] X ∧ Run X [1,2,1] (263 + 1458*t) ∧
    0 < y₁ ∧ y₁ < x ∧ 0 < y₂ ∧ y₂ < x ∧
    64*y₁ = 25*x + 21 ∧ 256*y₂ = 75*x + 127 ∧
    ∃ e Y : Nat, 2 ≤ e ∧ 0 < Y ∧ Y < X ∧
      Run y₁ [2,5,e] Y ∧ Run y₂ [5,e] Y ∧
      2^(e+3)*Y + 3 = 25*X ∧ 25 < 2^(e+3) := by
  dsimp
  obtain ⟨h₁, h₂⟩ := leadHost t
  obtain ⟨k, Y, odd, factor⟩ := oddFactor (121 + 675*t) (by omega)
  have zOdd : OddN (161 + 900*t) := by unfold OddN; omega
  have eEq : 3 * (161 + 900*t) + 1 = 2 ^ (k+2) * Y := by
    rw [Nat.pow_add, Nat.mul_right_comm, factor]
    omega
  have last : Run (161 + 900*t) [k+2] Y :=
    ⟨Y, ⟨zOdd, by omega, odd, eEq⟩, rfl, odd⟩
  have v₁ : Run (2289 + 12800*t) [2,5] (161 + 900*t) := by
    apply realize zOdd
    · simp
    · change 9 * (2289 + 12800*t) + 7 = 128 * (161 + 900*t)
      omega
  have v₂ : Run (1717 + 9600*t) [5] (161 + 900*t) := by
    apply realize zOdd
    · simp
    · change 3 * (1717 + 9600*t) + 1 = 32 * (161 + 900*t)
      omega
  have link : 2^(k+2+3)*Y + 3 = 25*(155 + 864*t) := by
    rw [Nat.pow_add 2 (k+2), Nat.mul_right_comm, ← eEq]
    omega
  have le : 32 ≤ 2^(k+2+3) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ k+2+3 by omega)
  have Ypos : 0 < Y := by unfold OddN at odd; omega
  have Ylt : Y < 155 + 864*t := by
    have mul := Nat.mul_le_mul_right Y le
    omega
  exact ⟨h₁, h₂, by omega, by omega, by omega, by omega, by omega, by omega,
    k+2, Y, by omega, Ypos, Ylt, runJoin v₁ last, runJoin v₂ last, link, by omega⟩

/-- Any next symbol starts in 3 mod 4, forcing m=5 at the first low cut. -/
theorem SmallExponentBoundary {X U Y m : Nat} (h : Run X [1,2,1] U)
    (next : U % 4 = 3) (base : 5 ≤ m) (lock : 2^m*Y + 3 = 25*X) : m = 5 := by
  have h₁ := wordEq h
  change 27*X + 23 = 16*U at h₁
  have h₂ : X % 64 = 27 := by omega
  apply Nat.le_antisymm _ base
  apply Nat.le_of_not_gt
  intro hm
  have div : 2^6 ∣ 2^m*Y :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 hm) (Nat.dvd_mul_right _ _)
  have rem := Nat.dvd_iff_mod_eq_zero.mp div
  change (2^m*Y) % 64 = 0 at rem
  omega


private theorem tilingTwoFinish {v : List Nat} {X y z q : Nat}
    (run : Run y v z)
    (gapEq : 3*z + 1 = 16*q)
    (qPos : 0 < q)
    (transport : 512*(3*z+1) = 1539*X + 239) :
    ∃ e Y : Nat, 4 ≤ e ∧ 0 < Y ∧ Y < X ∧ Run y (v ++ [e]) Y ∧
      2^(e+9)*Y = 1539*X + 239 ∧ 1539 < 2^(e+9) := by
  obtain ⟨k, Y, odd, eq⟩ := oddFactor q qPos
  have gap : 3*z + 1 = 2^(k+4)*Y := by
    rw [Nat.pow_add, Nat.mul_right_comm, eq, gapEq]
    exact Nat.mul_comm 16 q
  have link : 2^(k+4+9)*Y = 1539*X + 239 := by
    rw [Nat.pow_add 2 (k+4), Nat.mul_right_comm, ← gap, Nat.mul_comm (3*z+1)]
    exact transport
  have le : 8192 ≤ 2^(k+4+9) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 13 ≤ k+4+9 by omega)
  have mul := Nat.mul_le_mul_right Y le
  have pos : 0 < Y := by unfold OddN at odd; omega
  have last : Run z [k+4] Y := ⟨Y, ⟨(oddEnds run).2, by omega, odd, gap⟩, rfl, odd⟩
  exact ⟨k+4, Y, by omega, pos, by omega, runJoin run last, link, by omega⟩

/-- Tiling 2 on both full high / low / low / low cylinders. -/
theorem TilingTwoVariableGapEscape (b : Bool) (t : Nat) :
    let x := if b then 2880739 + 16777216*t else 6100707 + 8388608*t
    let X := if b then 37979 + 221184*t else 160859 + 221184*t
    let y := if b then 1282829 + 7471104*t else 2716721 + 3735552*t
    let v := if b then [3,4,1,1,4] else [2,4,1,1,4]
    let Z := if b then 182513 + 1062882*t else 773003 + 1062882*t
    Run x (if b then [1,9,1] else [1,8,1]) X ∧
    Run X [1,2,1,1,2,1,1,2,1] Z ∧
    0 < y ∧ y < x ∧ 128*y + 11 = 57*x ∧
    ∃ e Y : Nat, 4 ≤ e ∧ 0 < Y ∧ Y < X ∧ Run y (v ++ [e]) Y ∧
      2^(e+9)*Y = 1539*X + 239 ∧ 1539 < 2^(e+9) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · refine ⟨?_, ?_, by omega, by omega, by omega, ?_⟩
    · apply realize (by unfold OddN; omega)
      · simp
      · change 27*(6100707 + 8388608*t) + 527 = 1024*(160859 + 221184*t)
        omega
    · apply realize (by unfold OddN; omega)
      · simp
      · change 19683*(160859 + 221184*t) + 32591 = 4096*(773003 + 1062882*t)
        omega
    · have run : Run (2716721 + 3735552*t) [2,4,1,1,4] (161173 + 221616*t) := by
        apply realize (by unfold OddN; omega)
        · simp
        · change 243*(2716721 + 3735552*t) + 1405 = 4096*(161173 + 221616*t)
          omega
      exact tilingTwoFinish run (q := 30220 + 41553*t) (by omega) (by omega) (by omega)
  · refine ⟨?_, ?_, by omega, by omega, by omega, ?_⟩
    · apply realize (by unfold OddN; omega)
      · simp
      · change 27*(2880739 + 16777216*t) + 1039 = 2048*(37979 + 221184*t)
        omega
    · apply realize (by unfold OddN; omega)
      · simp
      · change 19683*(37979 + 221184*t) + 32591 = 4096*(182513 + 1062882*t)
        omega
    · have run : Run (1282829 + 7471104*t) [3,4,1,1,4] (38053 + 221616*t) := by
        apply realize (by unfold OddN; omega)
        · simp
        · change 243*(1282829 + 7471104*t) + 2729 = 8192*(38053 + 221616*t)
          omega
      exact tilingTwoFinish run (q := 7135 + 41553*t) (by omega) (by omega) (by omega)


private def nineCylinder : Cylinder where
  x0 := 464347
  y0 := 362771
  z0 := 1307461
  p := 25
  k := 5
  r := 1
  word := [1,3,1,2,1,1,1,1,1,2]
  hostOdd := by unfold OddN; decide
  pOdd := by unfold OddN; decide
  rPos := by decide
  baseRun := by
    apply realize (by unfold OddN; decide)
    · simp
    · rfl
  singular := by decide

/-- Every prescribed all-ones tail occurs on a positive L/H9/L lift. -/
theorem NineBlockObstructionWitness (M : Nat) :
    ∃ X y Z Y : Nat, 0 < y ∧ y < X ∧ 32*y + 3 = 25*X ∧
      Run X [1,2,1,1,9,1,1,2,1] Z ∧
      Run y ([1,3,1,2,1,1,1,1,1,2,1] ++ List.replicate M 1) Y := by
  obtain ⟨t, Y, _, _, visitor⟩ := AllOnesVariableGapObstruction nineCylinder M
  have host : Run (464347 + 1048576*t) [1,2,1,1,9,1,1,2,1] (17435 + 39366*t) := by
    apply realize (by unfold OddN; omega)
    · simp
    · change 19683*(464347 + 1048576*t) + 1219279 = 524288*(17435 + 39366*t)
      omega
  change Run (362771 + 32768*(25*t)) ([1,3,1,2,1,1,1,1,1,2,1] ++ List.replicate M 1) Y
    at visitor
  rw [← Nat.mul_assoc] at visitor
  exact ⟨_, _, _, Y, by omega, by omega, by omega, host, visitor⟩


theorem cylinderLock (C : Cylinder) (s : Int)
    (base : (2 : Int) ^ C.k * (C.y0 : Int) = (C.p : Int) * (C.x0 : Int) + s)
    (t : Nat) :
    (2 : Int) ^ C.k * (C.visitor t : Int) = (C.p : Int) * (C.host t : Int) + s :=
  Cylinder.lock C s base t

end GrowingTrainsV2.Round5

namespace GtCap
open GrowingTrainsV2 GrowingTrainsV2.Round5

inductive Block where
  | low | high8 | high9
  deriving DecidableEq

def Block.word : Block → List Nat
  | .low => [1, 2, 1]
  | .high8 => [1, 8, 1]
  | .high9 => [1, 9, 1]

def hostWord (bs : List Block) : List Nat := bs.flatMap Block.word

theorem ZeroLookaheadKLeTwo {k : Nat} {p s xL xH yL yH : Int}
    (hp : p % 2 = 1) (hL : xL % 16 = 11) (hH : xH % 16 = 3)
    (oL : yL % 2 = 1) (oH : yH % 2 = 1)
    (eL : 2 ^ k * yL = p * xL + s) (eH : 2 ^ k * yH = p * xH + s) :
    k ≤ 2 := by
  apply Nat.le_of_not_gt
  intro hk
  have eq : (2 ^ k * yL : Int) % 16 = (2 ^ k * yH) % 16 := by
    by_cases he : k = 3
    · subst k
      change (8 * yL) % 16 = (8 * yH) % 16
      omega
    · have he' : k = 4 + (k - 4) := by omega
      have dz (y : Int) : (2 ^ k * y) % 16 = 0 := by
        apply Int.emod_eq_zero_of_dvd
        refine ⟨2 ^ (k - 4) * y, ?_⟩
        conv => lhs; rw [he', Int.pow_add]
        ac_rfl
      rw [dz, dz]
  rw [eL, eH, Int.add_emod, Int.add_emod (p * xH), Int.mul_emod, Int.mul_emod p xH,
    hL, hH] at eq
  omega

theorem BlockMod57Invariant {a x X : Nat} (h : Run x [1,a,1] X) :
    2 ^ (a+2) * (2*X-1) = 27 * (2*x-1) + 57 ∧
    3 ∣ (2*X-1) ∧ (19 ∣ (2*x-1) ↔ 19 ∣ (2*X-1)) := by
  have hodd := oddEnds h
  unfold OddN at hodd
  have xx : 1 ≤ x := by omega
  have XX : 1 ≤ X := by omega
  have eq := wordEq h
  have offset : rW [1,a,1] = 15 + 2*2^a := by
    change 9 + 2*(3 + 2^a*(1+2*0)) = _
    simp
    omega
  have exponent : betaW [1,a,1] = a+2 := by change 1 + (a + (1 + 0)) = _; omega
  rw [offset, exponent] at eq
  change 27*x + (15 + 2*2^a) = 2^(a+2)*X at eq
  have pow : 2^(a+2) = 4 * 2^a := by rw [Nat.pow_add]; omega
  have H : 2^(a+2) * (2*X-1) = 27*(2*x-1)+57 := by
    rw [Nat.mul_sub, show 2^(a+2)*(2*X) = 2*(2^(a+2)*X) by ac_rfl, ← eq]
    omega
  have h3 : Nat.Coprime 3 (2^(a+2)) := (by decide : Nat.Coprime 3 2).pow_right _
  have h19 : Nat.Coprime 19 (2^(a+2)) := (by decide : Nat.Coprime 19 2).pow_right _
  refine ⟨H, h3.dvd_of_dvd_mul_left ?_, ?_⟩
  · rw [H]
    exact ⟨9*(2*x-1)+19, by rw [Nat.mul_add]; omega⟩
  · have h27 : Nat.Coprime 19 27 := by decide
    have h57 : 19 ∣ (57 : Nat) := by decide
    constructor
    · intro hd
      apply h19.dvd_of_dvd_mul_left
      rw [H]
      exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd hd _) h57
    · intro hd
      apply h27.dvd_of_dvd_mul_left
      apply (Nat.dvd_add_iff_left h57).mpr
      rw [← H]
      exact Nat.dvd_mul_left_of_dvd hd _

/-- The slope has a dyadic denominator iff the host's power of three cancels. -/
def DyadicSlope (p : Nat) (h v : List Nat) : Prop :=
  3 ^ h.length ∣ p * 3 ^ v.length

private theorem betaPrefix {u v : List Nat} (h : u <+: v) : betaW u ≤ betaW v := by
  obtain ⟨w, rfl⟩ := List.prefix_iff_exists_append_eq.mp h
  rw [betaAppend]
  omega

private theorem threeFree {p : Nat} (pos : 0 < p) :
    ∃ a t : Nat, p = 3^a*t ∧ 0 < t ∧ t % 3 ≠ 0 := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases hd : p % 3 = 0
    · obtain ⟨a,t,hh,ht,h3⟩ := ih (p/3) (by omega) (by omega)
      refine ⟨a+1,t,?_,ht,h3⟩
      rw [Nat.pow_succ, Nat.mul_right_comm, ← hh]
      omega
    · exact ⟨0,p,by simp,pos,hd⟩

private theorem dyadicNumerator {p : Nat} (odd : OddN p) (np : ¬ ∃ a : Nat, p = 3^a)
    {h v : List Nat} (dy : DyadicSlope p h v) :
    5 * 3^h.length ≤ p * 3^v.length := by
  have oddp : p % 2 = 1 := odd
  obtain ⟨a,t,eq,tp,t3⟩ := threeFree (p := p) (by omega)
  have to : t % 2 = 1 := by
    have h3 : 3^a % 2 = 1 := by rw [Nat.pow_mod]; simp
    calc
      _ = p % 2 := by rw [eq, Nat.mul_mod, h3]; omega
      _ = _ := oddp
  have t5 : 5 ≤ t := by
    have t1 : t ≠ 1 := by intro ht; apply np; exact ⟨a, by simpa [ht] using eq⟩
    omega
  have co : Nat.Coprime t 3 := by
    unfold Nat.Coprime
    rw [Nat.gcd_comm, Nat.gcd_rec]
    have hh : t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hh with hh | hh <;> rw [hh] <;> decide
  obtain ⟨q,hq⟩ := dy
  have ht : t ∣ q := (co.pow_right _).dvd_of_dvd_mul_left (by
    rw [← hq, eq]
    exact ⟨3^a*3^v.length, by ac_rfl⟩)
  have qpos : 0 < q := by
    apply Nat.pos_of_ne_zero
    intro hzero
    have pp : 0 < p*3^v.length := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
    simp [hzero] at hq
    omega
  rw [hq, Nat.mul_comm 5]
  exact Nat.mul_le_mul_left _ (Nat.le_trans t5 (Nat.le_of_dvd qpos ht))

private theorem priceBefore {C : Cylinder} {h u : List Nat}
    (width : C.width = betaW h + 1) (hu : u <+: C.word)
    (bound : 5 * 3^h.length ≤ C.p * 3^u.length) :
    PriceLower (2*C.p*2^betaW h) (5*3^h.length*2^C.k) u := by
  have hβ := betaPrefix hu
  have hr := C.rPos
  unfold Cylinder.width at width
  have he : C.k + betaW u ≤ betaW h + 1 := by omega
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) he
  unfold PriceLower
  calc
    _ = (5*3^h.length) * 2^(C.k + betaW u) := by rw [Nat.pow_add]; ac_rfl
    _ ≤ (5*3^h.length) * 2^(betaW h + 1) := Nat.mul_le_mul_left _ le
    _ ≤ _ := by
      rw [Nat.pow_succ]
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        Nat.mul_le_mul_right (2^betaW h * 2) bound

/-- The minimum gap has to cancel the host power of three already. -/
theorem SingleCylinderNonThreePowerObstruction (C : Cylinder) (h : List Nat) (M : Nat)
    (width : C.width = betaW h + 1) (np : ¬ ∃ a : Nat, C.p = 3^a)
    (body : DyadicSlope C.p h (C.word ++ [C.r])) :
    ∃ t z, OddN (C.host t) ∧ 0 < C.host t ∧
      Run (C.visitor t) (C.word ++ C.r :: List.replicate M 1) z ∧
      ∀ u, u <+: C.word ++ C.r :: List.replicate M 1 → DyadicSlope C.p h u →
        PriceLower (2*C.p*2^betaW h) (5*3^h.length*2^C.k) u := by
  obtain ⟨t,z,odd,pos,run⟩ := AllOnesVariableGapObstruction C M
  refine ⟨t,z,odd,pos,run,?_⟩
  intro u hu dy
  let v := C.word ++ [C.r]
  by_cases short : u <+: C.word
  · exact priceBefore width short (dyadicNumerator C.pOdd np dy)
  · have whole : v ++ List.replicate M 1 = C.word ++ C.r :: List.replicate M 1 := by
      simp [v, List.append_assoc]
    have hv : v <+: u := by
      have hpre : v <+: C.word ++ C.r :: List.replicate M 1 := by
        rw [← whole]; exact List.prefix_append _ _
      rcases List.prefix_or_prefix_of_prefix hu hpre with below | above
      · have cl : C.word <+: v := List.prefix_append _ _
        rcases List.prefix_or_prefix_of_prefix below cl with bad | longer
        · exact (short bad).elim
        · obtain ⟨tail, rfl⟩ := List.prefix_iff_exists_append_eq.mp longer
          have ht : tail <+: [C.r] := (List.prefix_append_right_inj C.word).mp below
          rcases List.prefix_cons_iff.mp ht with empty | ⟨rest, rfl, hrest⟩
          · exact (short (by simp [empty])).elim
          · obtain rfl := List.prefix_nil.mp hrest
            exact List.prefix_refl _
      · exact above
    obtain ⟨tail, rfl⟩ := List.prefix_iff_exists_append_eq.mp hv
    rw [← whole] at hu
    have ht := (List.prefix_append_right_inj v).mp hu
    rw [(List.prefix_replicate_iff.mp ht).2]
    apply priceOnes
    have bound := dyadicNumerator C.pOdd np body
    have he : C.k + betaW v = betaW h + 1 := by
      unfold Cylinder.width at width
      simpa [v, betaAppend, betaW, Nat.add_assoc] using width
    unfold PriceLower
    calc
      _ = (5*3^h.length)*2^(C.k+betaW v) := by rw [Nat.pow_add]; ac_rfl
      _ = (5*3^h.length)*2^(betaW h+1) := by rw [he]
      _ ≤ _ := by
        rw [Nat.pow_succ]
        simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
          Nat.mul_le_mul_right (2^betaW h*2) bound

def counterCylinder : Cylinder where
  x0 := 91
  y0 := 41
  z0 := 41
  p := 5
  k := 3
  r := 2
  word := []
  hostOdd := by unfold OddN; decide
  pOdd := by unfold OddN; decide
  rPos := by decide
  baseRun := ⟨rfl, by unfold OddN; decide⟩
  singular := by decide

theorem NonThreePowerTailCounterexample :
    counterCylinder.width = betaW Block.low.word + 1 ∧
    (¬ ∃ a : Nat, counterCylinder.p = 3^a) ∧
    Run 91 Block.low.word 155 ∧ 0 < 41 ∧ 41 < 91 ∧
    (8 : Int)*41 = 5*91 - 127 ∧
    Run 41 [2,1,1] 71 ∧ (8 : Int)*71 = 5*155 - 207 ∧
    DyadicSlope counterCylinder.p Block.low.word [2,1,1] ∧
    ¬ PriceLower (2*counterCylinder.p*2^betaW Block.low.word)
      (5*3^Block.low.word.length*2^counterCylinder.k) [2,1,1] := by
  refine ⟨by decide, ?_, ?_, by decide, by decide, by decide, ?_, by decide, by unfold DyadicSlope; decide, by unfold PriceLower; decide⟩
  · rintro ⟨a,ha⟩
    change 5 = 3^a at ha
    cases a with
    | zero => simp at ha
    | succ a => rw [Nat.pow_succ] at ha; omega
  · exact realize (by unfold OddN; decide) (by simp [Block.word]) (by decide)
  · exact realize (by unfold OddN; decide) (by simp) (by decide)


/-- Equal-clock affine self-reset on a three-step host block. -/
def Reset (c p s : Int) (h v : List Nat) : Prop :=
  v.length = h.length ∧ betaW v = betaW h ∧ (∀ e ∈ v, 0 < e) ∧
  ((2 : Int)^betaW h - 27)*s = c*(rW v : Int) - p*(rW h : Int)

def Primitive (c p s : Int) : Prop := Int.gcd c (Int.gcd p s : Int) = 1

def Five (c p s : Int) : Prop :=
  (c,p,s) = (3,2,-1) ∨ (c,p,s) = (38,29,-5) ∨ (c,p,s) = (76,69,13) ∨
  (c,p,s) = (57,46,-23) ∨ (c,p,s) = (76,65,-23)

private def offsets (e : Nat) : List Nat :=
  (List.range e).flatMap fun i =>
    (List.range (e-i)).filterMap fun j =>
      if 0 < i ∧ 0 < j then some (rW [i,j,e-i-j]) else none

private theorem memOffsets {v : List Nat} {e : Nat} (len : v.length = 3)
    (sum : betaW v = e) (pos : ∀ q ∈ v, 0 < q) : rW v ∈ offsets e := by
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c, v = [a,b,c] := by
    cases v with
    | nil => simp at len
    | cons a l => cases l with
      | nil => simp at len
      | cons b l => cases l with
        | nil => simp at len
        | cons c l =>
          have eq : l.length = 0 := by simp only [List.length_cons] at len; omega
          rw [List.length_eq_zero_iff.mp eq]
          exact ⟨a,b,c,rfl⟩
  have ha := pos a (by simp)
  have hb := pos b (by simp)
  have hc := pos c (by simp)
  change a + (b + (c + 0)) = e at sum
  have eq : e-a-b = c := by omega
  unfold offsets
  apply List.mem_flatMap.mpr
  refine ⟨a, List.mem_range.mpr (by omega), List.mem_filterMap.mpr ?_⟩
  exact ⟨b, List.mem_range.mpr (by omega), by simp [ha,hb,eq]⟩

private def candidates : List (Nat × Nat × Nat) :=
  (offsets 4).flatMap fun a =>
    (List.range 21).filterMap fun t =>
      let b := a + 63*t
      let c := a + 127*t
      if b ∈ offsets 10 ∧ c ∈ offsets 11 ∧ 16*a+11*t < 456
      then some (a,b,c) else none

private theorem primitiveScale {c p s q : Int} (h : Primitive c p s)
    (hq : 0 ≤ q) (hc : q ∣ c) (hp : q ∣ p) (hs : q ∣ s) : q = 1 := by
  apply Int.eq_one_of_dvd_one hq
  have hd := Int.dvd_coe_gcd hc (Int.dvd_coe_gcd hp hs)
  unfold Primitive at h
  simpa [h] using hd

set_option maxHeartbeats 1000000 in
theorem ExactFiveOneStateLocks {c p s : Int} :
    (0 < p ∧ p < c ∧ Primitive c p s ∧
      (∀ b : Block, ∃ v, Reset c p s b.word v)) ↔ Five c p s := by
  constructor
  · rintro ⟨hp,hpc,hprim,reset⟩
    obtain ⟨u,lu,eu,pu,eqU⟩ := reset .low
    obtain ⟨v,lv,ev,pv,eqV⟩ := reset .high8
    obtain ⟨w,lw,ew,pw,eqW⟩ := reset .high9
    have mu := memOffsets (e := 4) lu eu pu
    have mv := memOffsets (e := 10) lv ev pv
    have mw := memOffsets (e := 11) lw ew pw
    change -11*s = c*(rW u : Int)-p*23 at eqU
    change 997*s = c*(rW v : Int)-p*527 at eqV
    change 2021*s = c*(rW w : Int)-p*1039 at eqW
    have hc : c ≠ 0 := by omega
    have col : (63 : Int)*((rW w : Int)-(rW u : Int)) =
        127*((rW v : Int)-(rW u : Int)) := by
      suffices mul : c * ((63 : Int)*((rW w : Int)-(rW u : Int))) =
          c * (127*((rW v : Int)-(rW u : Int))) by
        have eq := congrArg (fun z : Int => z / c) mul
        simpa only [Int.mul_ediv_cancel_left _ hc] using eq
      rw [Int.mul_left_comm c, Int.mul_left_comm c]
      simp only [Int.mul_sub]
      have ueq : c*(rW u : Int) = 23*p - 11*s := by omega
      have veq : c*(rW v : Int) = 527*p + 997*s := by omega
      have weq : c*(rW w : Int) = 1039*p + 2021*s := by omega
      rw [ueq,veq,weq]
      omega
    have ua : rW u = 19 ∨ rW u = 23 ∨ rW u = 29 := by
      have tab : offsets 4 = [19,23,29] := by decide
      simpa [tab] using mu
    have vb : rW v ≤ 1289 := by
      have tab : (offsets 10).all (· ≤ 1289) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp tab _ mv)
    let t := (rW v - rW u) / 63
    have vge : rW u ≤ rW v := by
      have tab : (offsets 10).all (19 ≤ ·) = true := by decide
      have hmin := of_decide_eq_true (List.all_eq_true.mp tab _ mv)
      -- Negative t would put v below the minimum (the low offsets span ten).
      omega
    have vform : rW v = rW u + 63*t := by
      unfold t
      omega
    have wform : rW w = rW u + 127*t := by omega
    have ht : t < 21 := by omega
    have hratio : (456 : Int)*p = (16*(rW u : Int)+11*(t : Int))*c := by
      rw [vform] at eqV
      simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int] at eqV
      grind
    have cheap : 16*rW u + 11*t < 456 := by
      have hcpos : 0 < c := by omega
      have lower : (16*(rW u : Int)+11*(t : Int))*c < 456*c := by
        rw [← hratio]
        exact Int.mul_lt_mul_of_pos_left hpc (by decide)
      have := Int.lt_of_mul_lt_mul_right lower (by omega : 0 ≤ c)
      omega
    have mem : (rW u,rW v,rW w) ∈ candidates := by
      unfold candidates
      refine List.mem_flatMap.mpr ⟨_,mu,List.mem_filterMap.mpr ⟨t,List.mem_range.mpr ht,?_⟩⟩
      simp [← vform, ← wform, mv, mw, cheap]
    have tab : candidates = [(19,19,19),(19,271,527),(19,649,1289),
      (23,23,23),(23,149,277)] := by decide
    rw [tab] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
    unfold Five
    simp only [Prod.mk.injEq]
    rcases mem with m | m | m | m | m
    all_goals
      obtain ⟨mU,mV,mW⟩ := m
      rw [mU] at eqU
      rw [mV] at eqV
      simp only [Int.cast_ofNat_Int] at eqU eqV
    · have hq := primitiveScale hprim (q := c/3) (by omega)
          ⟨3, by omega⟩ ⟨2, by omega⟩ ⟨-1, by omega⟩
      exact Or.inl ⟨by omega, by omega, by omega⟩
    · have hq := primitiveScale hprim (q := c/38) (by omega)
          ⟨38, by omega⟩ ⟨29, by omega⟩ ⟨-5, by omega⟩
      exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
    · have hq := primitiveScale hprim (q := c/76) (by omega)
          ⟨76, by omega⟩ ⟨69, by omega⟩ ⟨13, by omega⟩
      exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
    · have hq := primitiveScale hprim (q := c/57) (by omega)
          ⟨57, by omega⟩ ⟨46, by omega⟩ ⟨-23, by omega⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
    · have hq := primitiveScale hprim (q := c/76) (by omega)
          ⟨76, by omega⟩ ⟨65, by omega⟩ ⟨-23, by omega⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)))
  · intro known
    simp only [Five, Prod.mk.injEq] at known
    rcases known with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    all_goals refine ⟨by decide, by decide, by unfold Primitive; decide, ?_⟩; intro b
    · cases b
      · exact ⟨[1,1,2], by simp [Reset,Block.word,betaW,rW] <;> decide⟩
      · exact ⟨[1,1,8], by simp [Reset,Block.word,betaW,rW] <;> decide⟩
      · exact ⟨[1,1,9], by simp [Reset,Block.word,betaW,rW] <;> decide⟩
    · cases b
      · exact ⟨[1,1,2], by simp [Reset,Block.word,betaW,rW] <;> decide⟩
      · exact ⟨[1,7,2], by simp [Reset,Block.word,betaW,rW] <;> decide⟩
      · exact ⟨[1,8,2], by simp [Reset,Block.word,betaW,rW] <;> decide⟩
    · cases b
      · exact ⟨[1,1,2], by simp [Reset,Block.word,betaW,rW] <;> decide⟩
      · exact ⟨[7,1,2], by simp [Reset,Block.word,betaW,rW] <;> decide⟩
      · exact ⟨[8,1,2], by simp [Reset,Block.word,betaW,rW] <;> decide⟩
    · cases b
      · exact ⟨[1,2,1], by simp [Reset,Block.word,betaW,rW] <;> decide⟩
      · exact ⟨[1,2,7], by simp [Reset,Block.word,betaW,rW] <;> decide⟩
      · exact ⟨[1,2,8], by simp [Reset,Block.word,betaW,rW] <;> decide⟩
    · cases b
      · exact ⟨[1,2,1], by simp [Reset,Block.word,betaW,rW] <;> decide⟩
      · exact ⟨[2,5,3], by simp [Reset,Block.word,betaW,rW] <;> decide⟩
      · exact ⟨[2,6,3], by simp [Reset,Block.word,betaW,rW] <;> decide⟩

theorem PredecessorMerge {x y : Nat} (hx : OddN x) (hy : OddN y)
    (h : (3 : Int)*y = 2*x-1) : syrStep y 1 x :=
  ⟨hy, by decide, hx, by change 3*y+1=2*x; omega⟩


theorem EqualSlopeClock {h v : List Nat}
    (slope : 3^v.length * 2^betaW h = 3^h.length * 2^betaW v) :
    v.length = h.length ∧ betaW v = betaW h := by
  have order {a b i j : Nat} (eq : 3^a * 2^i = 3^b * 2^j) : a ≤ b := by
    apply (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp
    apply ((by decide : Nat.Coprime 3 2).pow_left a |>.pow_right j).dvd_of_dvd_mul_right
    rw [← eq]
    exact Nat.dvd_mul_right _ _
  have len := Nat.le_antisymm (order slope) (order slope.symm)
  refine ⟨len, ?_⟩
  rw [len] at slope
  have eq := Nat.mul_left_cancel (Nat.pow_pos (by decide)) slope.symm
  exact Nat.le_antisymm
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq eq))
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq eq.symm))

/-- The finite prefix test is separated from the unbounded all-ones extension. -/
private theorem certifiedPrefixes (p P D : Nat) (h v : List Nat)
    (check : (List.range (v.length+1)).all
      (fun i => decide (3^h.length ∣ p*3^(v.take i).length →
        D*2^betaW (v.take i) ≤ P*3^(v.take i).length)) = true)
    {u : List Nat} (hu : u <+: v) (dy : DyadicSlope p h u) : PriceLower P D u := by
  have len := List.IsPrefix.length_le hu
  have mem : u.length ∈ List.range (v.length+1) := List.mem_range.mpr (by omega)
  have good := of_decide_eq_true (List.all_eq_true.mp check _ mem)
  have eq := List.prefix_iff_eq_take.mp hu
  rw [← eq] at good
  exact good dy

private theorem priceTail {p P D : Nat} {h v : List Nat} {M : Nat}
    (pre : ∀ u, u <+: v → DyadicSlope p h u → PriceLower P D u)
    (body : PriceLower P D v) {u : List Nat} (hu : u <+: v ++ List.replicate M 1)
    (dy : DyadicSlope p h u) : PriceLower P D u := by
  rcases List.prefix_or_prefix_of_prefix hu (List.prefix_append v (List.replicate M 1)) with hpre | hv
  · exact pre u hpre dy
  · obtain ⟨tail, rfl⟩ := List.prefix_iff_exists_append_eq.mp hv
    have ht := (List.prefix_append_right_inj v).mp hu
    rw [(List.prefix_replicate_iff.mp ht).2]
    exact priceOnes P D v tail.length body

def tilingCut : List Nat := hostWord [.low,.low,.low,.high9]
def tilingHost (b : Block) : List Nat := tilingCut ++ b.word

def priceNumerator : Block → Nat
  | .low => 57
  | .high8 => 171
  | .high9 => 4617

def priceDenominator : Block → Nat
  | .low => 32
  | .high8 => 128
  | .high9 => 4096

def tilingC : Block → Cylinder
  | .low => {
      x0 := 9368667, y0 := 220007, z0 := 2819285, p := 1539, k := 16, r := 3, word := [1, 1, 2, 1, 1, 1, 1, 1]
      hostOdd := by unfold OddN; decide
      pOdd := by unfold OddN; decide
      rPos := by decide
      baseRun := realize (by unfold OddN; decide) (by simp) (by decide)
      singular := by decide }
  | .high8 => {
      x0 := 14840427611, y0 := 348501863, z0 := 2826052541, p := 1539, k := 16, r := 2, word := [1, 1, 2, 1, 1, 1, 1, 1, 1, 4, 1, 1]
      hostOdd := by unfold OddN; decide
      pOdd := by unfold OddN; decide
      rPos := by decide
      baseRun := realize (by unfold OddN; decide) (by simp) (by decide)
      singular := by decide }
  | .high9 => {
      x0 := 10545460315, y0 := 247641959, z0 := 1004082421, p := 1539, k := 16, r := 2, word := [1, 1, 2, 1, 1, 1, 1, 1, 1, 4, 1, 2]
      hostOdd := by unfold OddN; decide
      pOdd := by unfold OddN; decide
      rPos := by decide
      baseRun := realize (by unfold OddN; decide) (by simp) (by decide)
      singular := by decide }

private theorem tilingHostLift (b : Block) (t : Nat) :
    ∃ Z, Run ((tilingC b).host t) (tilingHost b) Z := by
  cases b
  · refine ⟨1001585+28697814*t, realize (by unfold OddN; omega) ?_ ?_⟩
    · simp [tilingHost, tilingCut, hostWord, Block.word]
    · change 14348907*(9368667+268435456*t)+331601911 = 134217728*(1001585+28697814*t)
      omega
  · refine ⟨24789935+28697814*t, realize (by unfold OddN; omega) ?_ ?_⟩
    · simp [tilingHost, tilingCut, hostWord, Block.word]
    · change 14348907*(14840427611+17179869184*t)+4559460343 = 8589934592*(24789935+28697814*t)
      omega
  · refine ⟨8807741+28697814*t, realize (by unfold OddN; omega) ?_ ?_⟩
    · simp [tilingHost, tilingCut, hostWord, Block.word]
    · change 14348907*(10545460315+34359738368*t)+8854427639 = 17179869184*(8807741+28697814*t)
      omega

def tilingBody (b : Block) : List Nat := (tilingC b).word ++ [(tilingC b).r]
def tilingP (b : Block) : Nat := priceDenominator b * 1539 * 2^betaW tilingCut
def tilingD (b : Block) : Nat := priceNumerator b * 3^tilingCut.length * 2^16

private theorem tilingK (b : Block) : (tilingC b).k = 16 := by cases b <;> rfl
private theorem tilingMultiplier (b : Block) : (tilingC b).p = 1539 := by cases b <;> rfl

private theorem tilingAffine (b : Block) (t : Nat) :
    (65536 : Int)*(tilingC b).visitor t = 1539*(tilingC b).host t+239 := by
  have eq := cylinderLock (tilingC b) 239 (by cases b <;> decide) t
  rw [tilingK, tilingMultiplier] at eq
  exact eq

private theorem tilingBefore (b : Block) {u : List Nat}
    (pre : u <+: tilingBody b) (dy : DyadicSlope 1539 tilingCut u) :
    PriceLower (tilingP b) (tilingD b) u :=
  certifiedPrefixes _ _ _ _ _ (by cases b <;> decide) pre dy

private theorem tilingMinimum (b : Block) :
    PriceLower (tilingP b) (tilingD b) (tilingBody b) ∧
    (∃ u, u <+: tilingBody b ∧ DyadicSlope 1539 tilingCut u ∧
      tilingD b * 2^betaW u = tilingP b * 3^u.length) := by
  cases b
  · exact ⟨by unfold PriceLower; decide,
      [1, 1, 2, 1, 1, 1, 1, 1, 3], List.prefix_iff_eq_take.mpr (by decide),
      by unfold DyadicSlope; decide, by decide⟩
  · exact ⟨by unfold PriceLower; decide,
      [1, 1, 2, 1, 1, 1, 1, 1, 1, 4], List.prefix_iff_eq_take.mpr (by decide),
      by unfold DyadicSlope; decide, by decide⟩
  · exact ⟨by unfold PriceLower; decide,
      [1, 1, 2, 1, 1, 1, 1, 1, 1, 4, 1, 2, 2], List.prefix_iff_eq_take.mpr (by decide),
      by unfold DyadicSlope; decide, by decide⟩

theorem TilingTwoNineBlockObstruction (b : Block) (M : Nat) :
    ∃ x y X Y : Nat, Run x (tilingHost b) X ∧ 0 < y ∧ y < x ∧
      (65536 : Int)*y = 1539*x+239 ∧
      Run y (tilingBody b ++ List.replicate M 1) Y ∧
      (∀ u, u <+: tilingBody b ++ List.replicate M 1 → DyadicSlope 1539 tilingCut u →
        PriceLower (tilingP b) (tilingD b) u) ∧
      (∃ u, u <+: tilingBody b ∧ DyadicSlope 1539 tilingCut u ∧
        tilingD b*2^betaW u = tilingP b*3^u.length) := by
  obtain ⟨t,Y,_,xpos,run⟩ := AllOnesVariableGapObstruction (tilingC b) M
  obtain ⟨Z,host⟩ := tilingHostLift b t
  have run' : Run ((tilingC b).visitor t) (tilingBody b ++ List.replicate M 1) Y := by
    simpa only [tilingBody, List.append_assoc, List.singleton_append] using run
  have yo := (oddEnds run').1
  have eq := tilingAffine b t
  have yp : 0 < (tilingC b).visitor t := by unfold OddN at yo; omega
  have lt : (tilingC b).visitor t < (tilingC b).host t := by omega
  obtain ⟨minimum,attained⟩ := tilingMinimum b
  refine ⟨_,_,Z,Y,host,yp,lt,eq,run',?_,attained⟩
  intro u hu dy
  exact priceTail (fun _ pre hd => tilingBefore b pre hd) minimum hu dy

private def concreteC : Cylinder where
  x0 := 1763
  y0 := 15
  z0 := 53
  p := 5
  k := 3
  r := 5
  word := [1,1,1]
  hostOdd := by unfold OddN; decide
  pOdd := by unfold OddN; decide
  rPos := by decide
  baseRun := realize (by unfold OddN; decide) (by simp) (by decide)
  singular := by decide

theorem NonThreePowerObstructionWitness (M : Nat) :
    ∃ x y X Y : Nat, 0 < y ∧ y < x ∧ (8 : Int)*y = 5*x-8695 ∧
      Run x Block.high8.word X ∧ Run y ([1,1,1,5] ++ List.replicate M 1) Y ∧
      ∀ u, u <+: [1,1,1,5] ++ List.replicate M 1 → DyadicSlope 5 Block.high8.word u →
        PriceLower 10240 1080 u := by
  have np : ¬ ∃ a : Nat, concreteC.p = 3^a := NonThreePowerTailCounterexample.2.1
  obtain ⟨t,Y,_,_,run,price⟩ := SingleCylinderNonThreePowerObstruction concreteC
    Block.high8.word M (by decide) np (by unfold DyadicSlope; decide)
  have lock := cylinderLock concreteC (-8695) (by decide) t
  have host : Run (concreteC.host t) Block.high8.word (47+54*t) := by
    apply realize (by unfold OddN; omega)
    · simp [Block.word]
    · change 27*(1763+2048*t)+527 = 1024*(47+54*t)
      omega
  refine ⟨_,_,_,Y,?_,?_,lock,host,run,price⟩
  · change 0 < 15+256*(5*t); omega
  · change 15+256*(5*t) < 1763+2048*t; omega

inductive NewLock where
  | first | second | third

def NewLock.c : NewLock → Nat
  | .first => 76
  | .second => 57
  | .third => 76

def NewLock.p : NewLock → Nat
  | .first => 69
  | .second => 46
  | .third => 65

def NewLock.s : NewLock → Int
  | .first => 13
  | .second => -23
  | .third => -23

def NewLock.word : NewLock → Block → List Nat
  | .first, .low => [1,1,2]
  | .first, .high8 => [7,1,2]
  | .first, .high9 => [8,1,2]
  | .second, .low => [1,2,1]
  | .second, .high8 => [1,2,7]
  | .second, .high9 => [1,2,8]
  | .third, .low => [1,2,1]
  | .third, .high8 => [2,5,3]
  | .third, .high9 => [2,6,3]

def Locked (q : NewLock) (x y : Nat) : Prop :=
  (q.c : Int)*y = (q.p : Int)*x + q.s

private theorem blockResidue {b : Block} {x X : Nat} (h : Run x b.word X) :
    x % 8 = 3 ∧ X % 3 = 2 ∧ (19 ∣ (2*x-1) ↔ 19 ∣ (2*X-1)) := by
  have eq := wordEq h
  cases b
  · change 27*x+23 = 16*X at eq
    exact ⟨by omega, by omega, (BlockMod57Invariant h).2.2⟩
  · change 27*x+527 = 1024*X at eq
    exact ⟨by omega, by omega, (BlockMod57Invariant h).2.2⟩
  · change 27*x+1039 = 2048*X at eq
    exact ⟨by omega, by omega, (BlockMod57Invariant h).2.2⟩

private theorem newEntry (q : NewLock) {x : Nat}
    (h8 : x % 8 = 3) (h3 : x % 3 = 2) (h19 : 19 ∣ (2*x-1)) :
    ∃ y, OddN y ∧ 0 < y ∧ y < x ∧ Locked q x y ∧ ¬ syrStep y 1 x := by
  have h19' := Nat.dvd_iff_mod_eq_zero.mp h19
  have residue : x % 456 = 371 := by omega
  let t := x / 456
  have eq : x = 371+456*t := by omega
  cases q
  · refine ⟨337+414*t, ?_, by omega, by omega, ?_, ?_⟩
    · unfold OddN; omega
    · change (76 : Int)*((337+414*t : Nat) : Int) = 69*x+(13); omega
    · rintro ⟨_,_,_,hs⟩
      change 3*(337+414*t)+1 = 2*x at hs
      omega
  · refine ⟨299+368*t, ?_, by omega, by omega, ?_, ?_⟩
    · unfold OddN; omega
    · change (57 : Int)*((299+368*t : Nat) : Int) = 46*x+(-23); omega
    · rintro ⟨_,_,_,hs⟩
      change 3*(299+368*t)+1 = 2*x at hs
      omega
  · refine ⟨317+390*t, ?_, by omega, by omega, ?_, ?_⟩
    · unfold OddN; omega
    · change (76 : Int)*((317+390*t : Nat) : Int) = 65*x+(-23); omega
    · rintro ⟨_,_,_,hs⟩
      change 3*(317+390*t)+1 = 2*x at hs
      omega

set_option maxHeartbeats 1500000 in
private theorem newRun {q : NewLock} {b : Block} {x y X Y : Nat} (h : Run x b.word X)
    (start : Locked q x y) (finish : Locked q X Y) (odd : OddN Y) : Run y (q.word b) Y := by
  have eq := wordEq h
  apply realize odd
  · cases q <;> cases b <;> simp [NewLock.word]
  · cases q
    · cases b
      · change (76 : Int)*y = 69*x+(13) at start
        change (76 : Int)*Y = 69*X+(13) at finish
        change 27*x+23 = 16*X at eq
        change 27*y+19 = 16*Y
        omega
      · change (76 : Int)*y = 69*x+(13) at start
        change (76 : Int)*Y = 69*X+(13) at finish
        change 27*x+527 = 1024*X at eq
        change 27*y+649 = 1024*Y
        omega
      · change (76 : Int)*y = 69*x+(13) at start
        change (76 : Int)*Y = 69*X+(13) at finish
        change 27*x+1039 = 2048*X at eq
        change 27*y+1289 = 2048*Y
        omega
    · cases b
      · change (57 : Int)*y = 46*x+(-23) at start
        change (57 : Int)*Y = 46*X+(-23) at finish
        change 27*x+23 = 16*X at eq
        change 27*y+23 = 16*Y
        omega
      · change (57 : Int)*y = 46*x+(-23) at start
        change (57 : Int)*Y = 46*X+(-23) at finish
        change 27*x+527 = 1024*X at eq
        change 27*y+23 = 1024*Y
        omega
      · change (57 : Int)*y = 46*x+(-23) at start
        change (57 : Int)*Y = 46*X+(-23) at finish
        change 27*x+1039 = 2048*X at eq
        change 27*y+23 = 2048*Y
        omega
    · cases b
      · change (76 : Int)*y = 65*x+(-23) at start
        change (76 : Int)*Y = 65*X+(-23) at finish
        change 27*x+23 = 16*X at eq
        change 27*y+23 = 16*Y
        omega
      · change (76 : Int)*y = 65*x+(-23) at start
        change (76 : Int)*Y = 65*X+(-23) at finish
        change 27*x+527 = 1024*X at eq
        change 27*y+149 = 1024*Y
        omega
      · change (76 : Int)*y = 65*x+(-23) at start
        change (76 : Int)*Y = 65*X+(-23) at finish
        change 27*x+1039 = 2048*X at eq
        change 27*y+277 = 2048*Y
        omega

private theorem finiteVisit (q : NewLock) (bs : List Block) {x X Z : Nat}
    (host : Run x (hostWord bs) X) (after : Run X Block.low.word Z)
    (h3 : x % 3 = 2) (h19 : 19 ∣ (2*x-1)) :
    ∃ y Y, 0 < y ∧ y < x ∧ 0 < Y ∧ Y < X ∧ Locked q x y ∧ Locked q X Y ∧
      Run y (bs.flatMap q.word) Y ∧ ¬ syrStep y 1 x ∧ ¬ syrStep Y 1 X := by
  induction bs generalizing x with
  | nil =>
    obtain ⟨rfl,_⟩ := host
    have entry := (blockResidue after).1
    obtain ⟨y,odd,pos,lt,link,sep⟩ := newEntry q entry h3 h19
    exact ⟨y,y,pos,lt,pos,lt,link,link,⟨rfl,odd⟩,sep,sep⟩
  | cons b bs ih =>
    change Run x (b.word ++ hostWord bs) X at host
    obtain ⟨U,first,rest⟩ := splitRun host
    obtain ⟨res,r3,r19⟩ := blockResidue first
    obtain ⟨u,Y,_,_,Ypos,Ylt,ulink,Ylink,ur,_,Ysep⟩ := ih rest r3 (r19.mp h19)
    obtain ⟨y,_,ypos,ylt,ylink,ysep⟩ := newEntry q res h3 h19
    exact ⟨y,Y,ypos,ylt,Ypos,Ylt,ylink,Ylink,
      runJoin (newRun first ylink ulink (oddEnds ur).1) ur,ysep,Ysep⟩

/-- Construct a host run in the CRT class x = 29 mod 57, of any prescribed length. -/
private theorem hostCRT (w : List Nat) (pos : ∀ e ∈ w, 0 < e) :
    ∃ x Z, x % 3 = 2 ∧ 19 ∣ (2*x-1) ∧ Run x w Z := by
  let A := 3^w.length
  let D := 2^betaW w
  have odd : OddN (A*57) := by
    have o : A % 2 = 1 := by unfold A; rw [Nat.pow_mod]; simp
    unfold OddN
    rw [Nat.mul_mod, o]
  obtain ⟨t,Q,eq⟩ := liftDvd (A*29+rW w+D) (A*57) odd (betaW w+1)
  let x := 29+57*(t+2^ (betaW w+1))
  let U := Q+A*57
  have up : 0 < U := by
    have hA : 0 < A := Nat.pow_pos (by decide)
    unfold U; omega
  have ee : A*x+rW w+D = 2^(betaW w+1)*U := by
    unfold x U
    rw [Nat.mul_add A, ← Nat.mul_assoc A, Nat.mul_add (A*57)]
    have expand : A*29+((A*57)*t+(A*57)*2^(betaW w+1))+rW w+D =
        (A*29+rW w+D+(A*57)*t) + 2^(betaW w+1)*(A*57) := by ac_rfl
    rw [expand,eq, Nat.mul_add]
  refine ⟨x,2*U-1,?_,?_,realize (by unfold OddN; omega) pos ?_⟩
  · unfold x; omega
  · apply Nat.dvd_iff_mod_eq_zero.mpr
    unfold x; omega
  · change A*x+rW w = D*(2*U-1)
    have nn : D ≤ D*(2*U) := Nat.le_mul_of_pos_right _ (by omega)
    change A*x+rW w+D = 2^(betaW w+1)*U at ee
    rw [Nat.pow_succ, Nat.mul_assoc] at ee
    change A*x+rW w+D = D*(2*U) at ee
    rw [Nat.mul_sub, Nat.mul_one]
    omega

theorem ThreeNewMod19Finite (q : NewLock) (bs : List Block) :
    ∃ x y X Y, 0 < y ∧ y < x ∧ 0 < Y ∧ Y < X ∧
      Run x (hostWord bs) X ∧ Run y (bs.flatMap q.word) Y ∧
      Locked q x y ∧ Locked q X Y ∧ y ≠ x ∧ Y ≠ X ∧
      ¬ syrStep y 1 x ∧ ¬ syrStep Y 1 X := by
  obtain ⟨x,Z,h3,h19,run⟩ := hostCRT (hostWord bs ++ Block.low.word) (by
    simp only [List.mem_append, hostWord, List.mem_flatMap]
    rintro e (⟨b,_,he⟩ | he)
    · cases b <;> simp [Block.word] at he <;> omega
    · simp [Block.word] at he; omega)
  obtain ⟨X,hr,after⟩ := splitRun run
  obtain ⟨y,Y,py,ly,pY,lY,lock,lock',vr,sep,sep'⟩ := finiteVisit q bs hr after h3 h19
  exact ⟨x,y,X,Y,py,ly,pY,lY,hr,vr,lock,lock',by omega,by omega,sep,sep'⟩


theorem ZeroLookaheadOnBlocks {k xL xH yL yH : Nat} {XL XH : Nat} {p s : Int}
    (hL : Run xL Block.low.word XL) (hH : Run xH Block.high8.word XH)
    (hp : p % 2 = 1) (oL : OddN yL) (oH : OddN yH)
    (eL : (2 : Int)^k*yL = p*xL+s) (eH : (2 : Int)^k*yH = p*xH+s) :
    k ≤ 2 := by
  have l := wordEq hL
  have h := wordEq hH
  change 27*xL+23 = 16*XL at l
  change 27*xH+527 = 1024*XH at h
  unfold OddN at oL oH
  exact ZeroLookaheadKLeTwo hp (by omega) (by omega) (by omega) (by omega) eL eH

set_option maxHeartbeats 2500000 in
/-- A cheap transition on each window need not give a closed reset graph. -/
theorem CheapDyadicTransitionsCounterexample (b next : Block) :
    ∃ (base modulus : Nat) (v : List Nat) (k' p' : Nat) (s' : Int),
      0 < modulus ∧ 0 < p' ∧ p' < 2^k' ∧ k' ≤ 10 ∧
      ∀ t : Nat, ∃ y X Z Y : Nat,
        let x := base+modulus*t
        0 < y ∧ y < x ∧ 0 < Y ∧ Y < X ∧
        (2 : Int)*y = x+199 ∧ Run x b.word X ∧ Run X next.word Z ∧ Run y v Y ∧
        (2 : Int)^k'*Y = p'*X+s' ∧ ¬ syrStep y 1 x := by
  cases b
  · cases next
    · refine ⟨603,512,[2, 3, 2],4,1,341,
        by decide, by decide, by decide, by decide, ?_⟩
      intro t
      refine ⟨401+256*t,1019+864*t,1721+1458*t,85+54*t,
        by omega,by omega,by omega,by omega,by omega,?_,?_,?_,by omega,?_⟩
      · apply realize (by unfold OddN; omega) (by simp [Block.word])
        change 27*(603+512*t)+23 = 16*(1019+864*t)
        omega
      · apply realize (by unfold OddN; omega) (by simp [Block.word])
        change 27*(1019+864*t)+23 = 16*(1721+1458*t)
        omega
      · apply realize (by unfold OddN; omega) (by simp)
        change 27*(401+256*t)+53 = 128*(85+54*t)
        omega
      · rintro ⟨_,_,_,eq⟩
        change 3*(401+256*t)+1 = 2*(603+512*t) at eq
        omega
    · refine ⟨30171,32768,[2, 3, 1],3,1,341,
        by decide, by decide, by decide, by decide, ?_⟩
      intro t
      refine ⟨15185+16384*t,50915+55296*t,1343+1458*t,6407+6912*t,
        by omega,by omega,by omega,by omega,by omega,?_,?_,?_,by omega,?_⟩
      · apply realize (by unfold OddN; omega) (by simp [Block.word])
        change 27*(30171+32768*t)+23 = 16*(50915+55296*t)
        omega
      · apply realize (by unfold OddN; omega) (by simp [Block.word])
        change 27*(50915+55296*t)+527 = 1024*(1343+1458*t)
        omega
      · apply realize (by unfold OddN; omega) (by simp)
        change 27*(15185+16384*t)+53 = 64*(6407+6912*t)
        omega
      · rintro ⟨_,_,_,eq⟩
        change 3*(15185+16384*t)+1 = 2*(30171+32768*t) at eq
        omega
    · refine ⟨5595,65536,[2, 3, 1],3,1,341,
        by decide, by decide, by decide, by decide, ?_⟩
      intro t
      refine ⟨2897+32768*t,9443+110592*t,125+1458*t,1223+13824*t,
        by omega,by omega,by omega,by omega,by omega,?_,?_,?_,by omega,?_⟩
      · apply realize (by unfold OddN; omega) (by simp [Block.word])
        change 27*(5595+65536*t)+23 = 16*(9443+110592*t)
        omega
      · apply realize (by unfold OddN; omega) (by simp [Block.word])
        change 27*(9443+110592*t)+1039 = 2048*(125+1458*t)
        omega
      · apply realize (by unfold OddN; omega) (by simp)
        change 27*(2897+32768*t)+53 = 64*(1223+13824*t)
        omega
      · rintro ⟨_,_,_,eq⟩
        change 3*(2897+32768*t)+1 = 2*(5595+65536*t) at eq
        omega
  · cases next
    · refine ⟨5859,32768,[7, 1, 1, 2],2,3,19,
        by decide, by decide, by decide, by decide, ?_⟩
      intro t
      refine ⟨3029+16384*t,155+864*t,263+1458*t,121+648*t,
        by omega,by omega,by omega,by omega,by omega,?_,?_,?_,by omega,?_⟩
      · apply realize (by unfold OddN; omega) (by simp [Block.word])
        change 27*(5859+32768*t)+527 = 1024*(155+864*t)
        omega
      · apply realize (by unfold OddN; omega) (by simp [Block.word])
        change 27*(155+864*t)+23 = 16*(263+1458*t)
        omega
      · apply realize (by unfold OddN; omega) (by simp)
        change 81*(3029+16384*t)+2459 = 2048*(121+648*t)
        omega
      · rintro ⟨_,_,_,eq⟩
        change 3*(3029+16384*t)+1 = 2*(5859+32768*t) at eq
        omega
    · refine ⟨1930979,2097152,[7, 1, 1, 2],2,3,19,
        by decide, by decide, by decide, by decide, ?_⟩
      intro t
      refine ⟨965589+1048576*t,50915+55296*t,1343+1458*t,38191+41472*t,
        by omega,by omega,by omega,by omega,by omega,?_,?_,?_,by omega,?_⟩
      · apply realize (by unfold OddN; omega) (by simp [Block.word])
        change 27*(1930979+2097152*t)+527 = 1024*(50915+55296*t)
        omega
      · apply realize (by unfold OddN; omega) (by simp [Block.word])
        change 27*(50915+55296*t)+527 = 1024*(1343+1458*t)
        omega
      · apply realize (by unfold OddN; omega) (by simp)
        change 81*(965589+1048576*t)+2459 = 2048*(38191+41472*t)
        omega
      · rintro ⟨_,_,_,eq⟩
        change 3*(965589+1048576*t)+1 = 2*(1930979+2097152*t) at eq
        omega
    · refine ⟨358115,4194304,[7, 1, 1, 2],2,3,19,
        by decide, by decide, by decide, by decide, ?_⟩
      intro t
      refine ⟨179157+2097152*t,9443+110592*t,125+1458*t,7087+82944*t,
        by omega,by omega,by omega,by omega,by omega,?_,?_,?_,by omega,?_⟩
      · apply realize (by unfold OddN; omega) (by simp [Block.word])
        change 27*(358115+4194304*t)+527 = 1024*(9443+110592*t)
        omega
      · apply realize (by unfold OddN; omega) (by simp [Block.word])
        change 27*(9443+110592*t)+1039 = 2048*(125+1458*t)
        omega
      · apply realize (by unfold OddN; omega) (by simp)
        change 81*(179157+2097152*t)+2459 = 2048*(7087+82944*t)
        omega
      · rintro ⟨_,_,_,eq⟩
        change 3*(179157+2097152*t)+1 = 2*(358115+4194304*t) at eq
        omega
  · cases next
    · refine ⟨62691,65536,[7, 2, 2],1,1,3,
        by decide, by decide, by decide, by decide, ?_⟩
      intro t
      refine ⟨31445+32768*t,827+864*t,1397+1458*t,415+432*t,
        by omega,by omega,by omega,by omega,by omega,?_,?_,?_,by omega,?_⟩
      · apply realize (by unfold OddN; omega) (by simp [Block.word])
        change 27*(62691+65536*t)+1039 = 2048*(827+864*t)
        omega
      · apply realize (by unfold OddN; omega) (by simp [Block.word])
        change 27*(827+864*t)+23 = 16*(1397+1458*t)
        omega
      · apply realize (by unfold OddN; omega) (by simp)
        change 27*(31445+32768*t)+905 = 2048*(415+432*t)
        omega
      · rintro ⟨_,_,_,eq⟩
        change 3*(31445+32768*t)+1 = 2*(62691+65536*t) at eq
        omega
    · refine ⟨2929891,4194304,[7, 2, 2],1,1,3,
        by decide, by decide, by decide, by decide, ?_⟩
      intro t
      refine ⟨1465045+2097152*t,38627+55296*t,1019+1458*t,19315+27648*t,
        by omega,by omega,by omega,by omega,by omega,?_,?_,?_,by omega,?_⟩
      · apply realize (by unfold OddN; omega) (by simp [Block.word])
        change 27*(2929891+4194304*t)+1039 = 2048*(38627+55296*t)
        omega
      · apply realize (by unfold OddN; omega) (by simp [Block.word])
        change 27*(38627+55296*t)+527 = 1024*(1019+1458*t)
        omega
      · apply realize (by unfold OddN; omega) (by simp)
        change 27*(1465045+2097152*t)+905 = 2048*(19315+27648*t)
        omega
      · rintro ⟨_,_,_,eq⟩
        change 3*(1465045+2097152*t)+1 = 2*(2929891+4194304*t) at eq
        omega
    · refine ⟨8172771,8388608,[7, 2, 2],1,1,3,
        by decide, by decide, by decide, by decide, ?_⟩
      intro t
      refine ⟨4086485+4194304*t,107747+110592*t,1421+1458*t,53875+55296*t,
        by omega,by omega,by omega,by omega,by omega,?_,?_,?_,by omega,?_⟩
      · apply realize (by unfold OddN; omega) (by simp [Block.word])
        change 27*(8172771+8388608*t)+1039 = 2048*(107747+110592*t)
        omega
      · apply realize (by unfold OddN; omega) (by simp [Block.word])
        change 27*(107747+110592*t)+1039 = 2048*(1421+1458*t)
        omega
      · apply realize (by unfold OddN; omega) (by simp)
        change 27*(4086485+4194304*t)+905 = 2048*(53875+55296*t)
        omega
      · rintro ⟨_,_,_,eq⟩
        change 3*(4086485+4194304*t)+1 = 2*(8172771+8388608*t) at eq
        omega

theorem NonMergeLockRequires19 {c p s : Int} {x y : Nat}
    (known : Five c p s) (hn : c ≠ 3) (entry : c*y = p*x+s) :
    19 ∣ (2*x-1) := by
  simp only [Five, Prod.mk.injEq] at known
  apply Nat.dvd_iff_mod_eq_zero.mpr
  rcases known with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> omega

theorem NoDyadicSelfReset {p s : Int} (k : Nat) (known : Five (2^k) p s) : False := by
  have co : Nat.Coprime (2^k) 57 := (by decide : Nat.Coprime 2 57).pow_left _
  simp only [Five, Prod.mk.injEq] at known
  rcases known with ⟨e,_,_⟩ | ⟨e,_,_⟩ | ⟨e,_,_⟩ | ⟨e,_,_⟩ | ⟨e,_,_⟩
  · have n : 2^k = (3 : Nat) := by exact_mod_cast e
    rw [n] at co
    exact (by decide : ¬ Nat.Coprime 3 57) co
  · have n : 2^k = (38 : Nat) := by exact_mod_cast e
    rw [n] at co
    exact (by decide : ¬ Nat.Coprime 38 57) co
  · have n : 2^k = (76 : Nat) := by exact_mod_cast e
    rw [n] at co
    exact (by decide : ¬ Nat.Coprime 76 57) co
  · have n : 2^k = (57 : Nat) := by exact_mod_cast e
    rw [n] at co
    exact (by decide : ¬ Nat.Coprime 57 57) co
  · have n : 2^k = (76 : Nat) := by exact_mod_cast e
    rw [n] at co
    exact (by decide : ¬ Nat.Coprime 76 57) co

theorem TilingTwoInputValuation (b : Block) (t m y : Nat)
    (odd : OddN y) (eq : 2^m*y = 1539*(tilingC b).host t+239) : m = 16 := by
  have vOdd := (oddEnds (liftRun (tilingC b) t)).1
  have link := tilingAffine b t
  have en : (65536 : Nat)*(tilingC b).visitor t = 1539*(tilingC b).host t+239 := by omega
  have same : 2^m*y = 2^16*(tilingC b).visitor t := eq.trans en.symm
  exact Nat.le_antisymm (gapOrder vOdd same.symm) (gapOrder odd same)

theorem NoDiscountOnForcedPrefix (C : Cylinder) (h u : List Nat)
    (width : C.width = betaW h+1) (pre : u <+: C.word) (pure : DyadicSlope C.p h u) :
    PriceLower (C.p*2^betaW h) (3^h.length*2^C.k) u := by
  have odd : C.p % 2 = 1 := C.pOdd
  have pos : 0 < C.p*3^u.length := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  have num := Nat.le_of_dvd pos pure
  have hb := betaPrefix pre
  have hr := C.rPos
  unfold Cylinder.width at width
  have bits : C.k+betaW u ≤ betaW h := by omega
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) bits
  unfold PriceLower
  calc
    _ = 3^h.length * 2^(C.k+betaW u) := by rw [Nat.pow_add, Nat.mul_assoc]
    _ ≤ (C.p*3^u.length)*2^betaW h := Nat.mul_le_mul num pow
    _ = _ := by ac_rfl

/-- Lift an actual host run on the same progression as the visitor witness. -/
theorem HostCylinderLift (C : Cylinder) {h : List Nat} {X : Nat}
    (width : C.width = betaW h+1) (base : Run C.x0 h X) (t : Nat) :
    Run (C.host t) h (X + 2*(3^h.length*t)) := by
  have hx := (oddEnds base).2
  unfold OddN at hx
  apply realize (by unfold OddN; omega) (gapsPositive base)
  unfold Cylinder.host
  rw [width, Nat.pow_succ, Nat.mul_add, Nat.add_right_comm,
    wordEq base, Nat.mul_add]
  ac_rfl

theorem SingleCylinderHostObstruction (C : Cylinder) (h : List Nat) (X M : Nat) (s : Int)
    (width : C.width = betaW h+1) (host : Run C.x0 h X)
    (lock : (2 : Int)^C.k*C.y0 = (C.p : Int)*C.x0+s)
    (np : ¬ ∃ a : Nat, C.p = 3^a) (body : DyadicSlope C.p h (C.word ++ [C.r])) :
    ∃ x y Z Y : Nat, 0 < x ∧ 0 < y ∧ Run x h Z ∧
      (2 : Int)^C.k*y = (C.p : Int)*x+s ∧ Run y (C.word ++ C.r :: List.replicate M 1) Y ∧
      ∀ u, u <+: C.word ++ C.r :: List.replicate M 1 → DyadicSlope C.p h u →
        PriceLower (2*C.p*2^betaW h) (5*3^h.length*2^C.k) u := by
  obtain ⟨t,Y,_,xp,visit,price⟩ := SingleCylinderNonThreePowerObstruction C h M width np body
  have yo := (oddEnds visit).1
  unfold OddN at yo
  exact ⟨_,_,_,Y,xp,by omega,HostCylinderLift C width host t,cylinderLock C s lock t,visit,price⟩

theorem MergeAfterFiniteLock :
    (76 : Int)*199 = 69*219+13 ∧ ¬ syrStep 199 1 219 ∧
    Run 219 [1,2,1,1,3,2,3,1,2,1,4,1,3,1,2,3] 5 ∧
    Run 199 [1,1,2,2,3,1,1,1,1,4,1,2,1,1,2,1,1,1,2,3,1,1,2,1,2,1,1,1,1,1,
      3,1,1,1,4,2,2,4,3,1,1,5] 5 := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · rintro ⟨_,_,_,bad⟩
    change 598 = 438 at bad
    exact (by decide : (598 : Nat) ≠ 438) bad
  · exact realize (by unfold OddN; decide) (by simp) (by decide)
  · exact realize (by unfold OddN; decide) (by simp) (by decide)

end GtCap
