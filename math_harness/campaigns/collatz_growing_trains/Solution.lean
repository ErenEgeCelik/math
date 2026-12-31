import Std

namespace GrowingTrains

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

theorem wordEq {x z : Nat} {w : List Nat} (h : Run x w z) :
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

theorem onesEq {x z m : Nat} (h : Run x (List.replicate m 1) z) :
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

theorem onesDiv {x z m : Nat} (h : Run x (List.replicate m 1) z) :
    2 ^ (m + 1) ∣ x + 1 := by
  have hz : OddN z := by
    induction m generalizing x with
    | zero => obtain ⟨rfl, ho⟩ := h; exact ho
    | succ m ih =>
      rw [List.replicate_succ] at h
      obtain ⟨_, _, hw⟩ := h
      exact ih hw
  have hc : Nat.Coprime 2 3 := by decide
  apply ((hc.pow_left (m + 1)).pow_right m).dvd_of_dvd_mul_left
  rw [onesEq h, Nat.pow_succ]
  exact Nat.mul_dvd_mul_left _ (show 2 ∣ z + 1 by unfold OddN at hz; omega)

def A (a : Nat) := 2 ^ (a - 1) - 1
def E (a ap p d k n : Nat) (w : List Nat) :=
  3 ^ n * (p * A a + d * 3 ^ k) = d * 2 ^ (ap - 1) * (2 ^ betaW w + rW w)

theorem weightBound {w : List Nat} (hw : ∀ e ∈ w, 0 < e) :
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

theorem sizeBound {a ap p d k n : Nat} {w : List Nat}
    (hap : 2 ≤ ap) (hw : ∀ e ∈ w, 0 < e) (hlen : w.length = k + n)
    (he : E a ap p d k n w) : d * 3 ^ k ≤ p * A a := by
  have hb : 2 ≤ 2 ^ (ap - 1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ ap - 1 by omega)
  have h := Nat.mul_le_mul (Nat.mul_le_mul_left d hb) (weightBound hw)
  unfold E at he
  rw [← he, hlen, Nat.pow_add] at h
  have h' : 3 ^ n * (d * 3 ^ k * 2) ≤ 3 ^ n * (p * A a + d * 3 ^ k) := by
    calc
      _ = d * 2 * (3 ^ k * 3 ^ n) := by ac_rfl
      _ ≤ _ := h
  have := Nat.le_of_mul_le_mul_left h' (Nat.pow_pos (by decide))
  omega

theorem exitTwo {ap p d k n : Nat} {w : List Nat}
    (hap : 2 ≤ ap) (hw : ∀ e ∈ w, 0 < e) (hlen : w.length = k + n)
    (he : E 2 ap p d k n w) : d * 2 ^ k ≤ p := by
  have h := sizeBound hap hw hlen he
  have : A 2 = 1 := rfl
  rw [this, Nat.mul_one] at h
  exact Nat.le_trans (Nat.mul_le_mul_left d (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k)) h

private theorem twicePow {a : Nat} (ha : 1 ≤ a) : 2 ^ a = 2 * 2 ^ (a - 1) := by
  conv => lhs; rw [show a = (a - 1) + 1 by omega, Nat.pow_succ']

private theorem hostEq {a p d k x y u X : Nat} (ha : 2 ≤ a)
    (ride : Lock p (d * 2 ^ k) x y) (h : Run x (List.replicate k 1) u)
    (step : syrStep u a X) :
    d * 3 ^ k * 3 * (y + 1) + 2 * p * A a = p * 2 ^ a * (X + 1) := by
  have hp := twicePow (show 1 ≤ a by omega)
  have hA : 2 * A a + 2 = 2 ^ a := by
    unfold A
    have := Nat.one_le_pow (a - 1) 2 (by decide)
    omega
  have hs := step.2.2.2
  have hu : 3 * (u + 1) + 2 * A a = 2 ^ a * (X + 1) := by rw [Nat.mul_add (2 ^ a), Nat.mul_one]; omega
  unfold Lock at ride
  apply Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 2) (n := k))
  calc
    _ = 3 * 3 ^ k * (d * 2 ^ k * (y + 1)) + 2 ^ k * (2 * p * A a) := by grind
    _ = 3 * p * (3 ^ k * (x + 1)) + 2 ^ k * (2 * p * A a) := by rw [ride]; ac_rfl
    _ = 2 ^ k * p * (3 * (u + 1) + 2 * A a) := by rw [onesEq h]; grind
    _ = _ := by rw [hu]; ac_rfl

theorem theoremE {a ap p d k n j x y u X Z v z : Nat} {w : List Nat}
    (ha : 2 ≤ a) (hap : 2 ≤ ap) (hlen : w.length = k + n)
    (lag : ap + betaW w = a + n + j)
    (ride : Lock p (d * 2 ^ k) x y) (h : Run x (List.replicate k 1) u)
    (step : syrStep u a X) (next : Run X (List.replicate n 1) Z)
    (leave : syrStep y ap v) (tail : Run v w z) :
    Lock p (d * 2 ^ j) Z z ↔ E a ap p d k n w := by
  have hh := hostEq ha ride h step
  have hv := wordEq tail
  have hy := leave.2.2.2
  rw [hlen, Nat.pow_add] at hv
  have hp := twicePow (show 1 ≤ ap by omega)
  have hlag : 2 ^ ap * 2 ^ betaW w = 2 ^ a * 2 ^ n * 2 ^ j := by
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, lag]
  have balance :
      2 ^ (a + n) * (d * 2 ^ j * (z + 1)) + 2 * (3 ^ n * (p * A a + d * 3 ^ k)) =
      2 ^ (a + n) * (p * (Z + 1)) + 2 * (d * 2 ^ (ap - 1) * (2 ^ betaW w + rW w)) := by
    rw [Nat.pow_add 2 a n]
    have hv' : 2 ^ ap * 2 ^ betaW w * (z + 1) + 2 * (3 ^ k * 3 ^ n) =
        3 ^ k * 3 ^ n * 3 * (y + 1) + 2 ^ ap * (2 ^ betaW w + rW w) := by
      calc
        _ = 2 ^ ap * (2 ^ betaW w * z) + 2 ^ ap * 2 ^ betaW w + 2 * (3 ^ k * 3 ^ n) := by grind
        _ = 3 ^ k * 3 ^ n * (2 ^ ap * v) + 2 ^ ap * (2 ^ betaW w + rW w) + 2 * (3 ^ k * 3 ^ n) := by
          rw [← hv]; grind
        _ = _ := by rw [← hy]; grind
    have hx : 2 ^ a * 2 ^ n * (p * (Z + 1)) = 3 ^ n * (d * 3 ^ k * 3 * (y + 1) + 2 * p * A a) := by
      rw [hh]
      calc
        _ = 2 ^ a * p * (2 ^ n * (Z + 1)) := by ac_rfl
        _ = _ := by rw [← onesEq next]; ac_rfl
    rw [hx]
    rw [hlag] at hv'
    calc
      _ = d * (2 ^ a * 2 ^ n * 2 ^ j * (z + 1) + 2 * (3 ^ k * 3 ^ n)) + 2 * 3 ^ n * p * A a := by grind
      _ = _ := by rw [hv', hp]; grind
  unfold Lock E
  constructor
  · intro he
    rw [he] at balance
    exact Nat.mul_left_cancel (by decide : 0 < 2) (Nat.add_left_cancel balance)
  · intro he
    rw [he] at balance
    exact Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 2)) (Nat.add_right_cancel balance)

theorem realize {x z : Nat} {w : List Nat} (hz : OddN z)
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
    have ho : OddN u := by
      cases w with
      | nil => exact rt.2
      | cons f t => obtain ⟨_, hs, _⟩ := rt; exact hs.1
    exact ⟨u, ⟨hx, he, ho, hu⟩, rt⟩

theorem realizeE {a ap p d k n j x y u X Z z : Nat} {w : List Nat}
    (ha : 2 ≤ a) (hap : 2 ≤ ap) (hd : 0 < d)
    (hw : ∀ e ∈ w, 0 < e) (hlen : w.length = k + n) (lag : ap + betaW w = a + n + j)
    (ride : Lock p (d * 2 ^ k) x y) (h : Run x (List.replicate k 1) u)
    (step : syrStep u a X) (next : Run X (List.replicate n 1) Z)
    (hz : OddN z) (relock : Lock p (d * 2 ^ j) Z z) (he : E a ap p d k n w) :
    Run y (ap :: w) z := by
  have hh := hostEq ha ride h step
  have hp := twicePow (show 1 ≤ ap by omega)
  have hlag : 2 ^ ap * 2 ^ betaW w = 2 ^ a * 2 ^ n * 2 ^ j := by
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, lag]
  unfold Lock at relock
  unfold E at he
  have hx : 2 ^ ap * 2 ^ betaW w * d * (z + 1) = 3 ^ n * (d * 3 ^ k * 3 * (y + 1) + 2 * p * A a) := by
    rw [hh, hlag]
    calc
      _ = 2 ^ a * 2 ^ n * (d * 2 ^ j * (z + 1)) := by ac_rfl
      _ = 2 ^ a * p * (2 ^ n * (Z + 1)) := by rw [relock]; ac_rfl
      _ = _ := by rw [← onesEq next]; ac_rfl
  apply realize hz (by intro e hmem; simp at hmem; rcases hmem with rfl | hm; omega; exact hw e hm)
  simp only [List.length_cons, hlen, Nat.pow_succ, Nat.pow_add, rW, betaW]
  apply Nat.mul_left_cancel hd
  apply Nat.add_right_cancel (m := 2 * 3 ^ n * p * A a + d * 2 ^ ap * 2 ^ betaW w)
  calc
    _ = 3 ^ n * (d * 3 ^ k * 3 * (y + 1) + 2 * p * A a) + 2 * (d * 2 ^ (ap - 1) * (2 ^ betaW w + rW w))
        - 2 * (d * 3 ^ k * 3 ^ n) := by
          rw [hp]
          apply Nat.eq_sub_of_add_eq
          grind
    _ = _ := by
      rw [← hx, ← he]
      symm
      apply Nat.eq_sub_of_add_eq
      grind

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

theorem common {m x t y v p c : Nat} (hc : 0 < c)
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

theorem start {p d k x : Nat} (hp : 0 < p) (hc : Nat.Coprime d 2)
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

structure Block (m k a x t u X Z R : Nat) : Prop where
  shared : Run x (List.replicate m 1) t
  last : Run t (List.replicate k 1) u
  exit : syrStep u a X
  first : syrStep X 1 Z
  more : Run Z (List.replicate k 1) R

def Rides (m p c x t Z : Nat) (word : List Nat) :=
  ∃ y v z, OddN y ∧ 0 < y ∧ Lock p c x y ∧
    Run y (List.replicate m 1) v ∧ Lock p c t v ∧ Run v word z ∧
    OddN z ∧ 0 < z ∧ Lock p c Z z

theorem recur {m p d k a ap x t u X Z R : Nat} {w : List Nat}
    (b : Block m k a x t u X Z R) (ha : 2 ≤ a) (hap : 2 ≤ ap)
    (hp : 0 < p) (hd : 0 < d) (hc : Nat.Coprime d 2)
    (dx : d ∣ x + 1) (dz : d ∣ Z + 1)
    (hw : ∀ e ∈ w, 0 < e) (hlen : w.length = k + 1)
    (lag : ap + betaW w = a + 1 + k) (he : E a ap p d k 1 w) :
    Rides m p (d * 2 ^ k) x t Z (ap :: w) := by
  have ht := onesDiv b.last
  have eq := onesEq b.shared
  have dt : d ∣ t + 1 := by
    apply (hc.pow_right m).dvd_of_dvd_mul_left
    rw [← eq]
    exact Nat.dvd_trans dx (Nat.dvd_mul_left _ _)
  have h2 : 2 ^ (k + 1) ∣ x + 1 := by
    have cop : Nat.Coprime 2 3 := by decide
    apply ((cop.pow_left (k + 1)).pow_right m).dvd_of_dvd_mul_left
    rw [eq]
    exact Nat.dvd_trans ht (Nat.dvd_mul_left _ _)
  obtain ⟨y, oy, py, ly⟩ := start hp hc dx h2
  obtain ⟨v, ov, _, lv⟩ := start hp hc dt ht
  obtain ⟨z, oz, pz, lz⟩ := start hp hc dz (onesDiv b.more)
  have one : Run X (List.replicate 1 1) Z := ⟨Z, b.first, rfl, b.first.2.2.1⟩
  exact ⟨y, v, z, oy, py, ly, common (Nat.mul_pos hd (Nat.pow_pos (by decide))) b.shared ly lv ov,
    lv, realizeE ha hap hd hw hlen lag lv b.last b.exit one oz lz he, oz, pz, lz⟩

theorem nextThree {X Z : Nat} (h : syrStep X 1 Z) : 3 ∣ Z + 1 := by
  have he := h.2.2.2
  omega

theorem nextNine {u X Z : Nat} (e : syrStep u 3 X) (h : syrStep X 1 Z) : 9 ∣ Z + 1 := by
  have he := h.2.2.2
  have hu := e.2.2.2
  omega

theorem ride7at8 {m x t u X Z R : Nat}
    (b : Block m 3 8 x t u X Z R) :
    Rides m 7 8 x t Z [3, 2, 2, 2, 3] := by
  exact recur (p := 7) (d := 1) (w := [2, 2, 2, 3]) (ap := 3) b
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Nat.one_dvd _) (Nat.one_dvd _)
    (by intro e h; simp at h; omega) rfl rfl (by unfold E; decide)

theorem ride31at8 {m x t u X Z R : Nat}
    (b : Block m 5 8 x t u X Z R) :
    Rides m 31 32 x t Z [3, 2, 1, 1, 1, 1, 5] := by
  exact recur (p := 31) (d := 1) (w := [2, 1, 1, 1, 1, 5]) (ap := 3) b
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Nat.one_dvd _) (Nat.one_dvd _)
    (by intro e h; simp at h; omega) rfl rfl (by unfold E; decide)

theorem ride25at9 {m x t u X Z R : Nat}
    (b : Block m 5 9 x t u X Z R) :
    Rides m 25 32 x t Z [2, 2, 2, 1, 1, 2, 5] := by
  exact recur (p := 25) (d := 1) (w := [2, 2, 1, 1, 2, 5]) (ap := 2) b
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Nat.one_dvd _) (Nat.one_dvd _)
    (by intro e h; simp at h; omega) rfl rfl (by unfold E; decide)

theorem ride19at8 {m x t u X Z R : Nat}
    (b : Block m 3 8 x t u X Z R) (dx : 3 ∣ x + 1) :
    Rides m 19 24 x t Z [2, 2, 3, 1, 4] := by
  exact recur (p := 19) (d := 3) (w := [2, 3, 1, 4]) (ap := 2) b
    (by decide) (by decide) (by decide) (by decide) (by decide)
    dx (nextThree b.first)
    (by intro e h; simp at h; omega) rfl rfl (by unfold E; decide)

theorem ride19at9 {m x t u X Z R : Nat}
    (b : Block m 3 9 x t u X Z R) (dx : 3 ∣ x + 1) :
    Rides m 19 24 x t Z [2, 2, 3, 3, 3] := by
  exact recur (p := 19) (d := 3) (w := [2, 3, 3, 3]) (ap := 2) b
    (by decide) (by decide) (by decide) (by decide) (by decide)
    dx (nextThree b.first)
    (by intro e h; simp at h; omega) rfl rfl (by unfold E; decide)

theorem ride7at3 {m x t u X Z R : Nat}
    (b : Block m 0 3 x t u X Z R) (dx : 9 ∣ x + 1) :
    Rides m 7 9 x t Z [2, 2] := by
  exact recur (p := 7) (d := 9) (w := [2]) (ap := 2) b
    (by decide) (by decide) (by decide) (by decide) (by decide)
    dx (nextNine b.exit b.first)
    (by intro e h; simp at h; omega) rfl rfl (by unfold E; decide)

theorem cheaper {p c x y : Nat} (h : Lock p c x y) (lt : p < c) : y < x := by
  have hlt := Nat.mul_lt_mul_of_pos_right lt (Nat.succ_pos x)
  unfold Lock at h
  rw [← h] at hlt
  exact Nat.lt_of_succ_lt_succ (Nat.lt_of_mul_lt_mul_left hlt)

theorem uniqueLock {p c x y z : Nat} (hc : 0 < c)
    (h : Lock p c x y) (g : Lock p c x z) : y = z := by
  unfold Lock at h g
  exact Nat.succ.inj (Nat.mul_left_cancel hc (h.trans g.symm))

theorem transitionIff {a ap p d k n j x y u X Z R : Nat} {w : List Nat}
    (ha : 2 ≤ a) (hap : 2 ≤ ap) (hp : 0 < p) (hd : 0 < d)
    (hc : Nat.Coprime d 2) (hw : ∀ e ∈ w, 0 < e)
    (hlen : w.length = k + n) (lag : ap + betaW w = a + n + j)
    (ride : Lock p (d * 2 ^ k) x y) (h : Run x (List.replicate k 1) u)
    (step : syrStep u a X) (next : Run X (List.replicate n 1) Z)
    (more : Run Z (List.replicate j 1) R) (reduced : Nat.Coprime d p) :
    E a ap p d k n w ↔
      ∃ z, OddN z ∧ 0 < z ∧ Lock p (d * 2 ^ j) Z z ∧ Run y (ap :: w) z := by
  constructor
  · intro he
    have dz : d ∣ Z + 1 := by
      have hh := hostEq ha ride h step
      have div : d ∣ 3 ^ n * (p * A a) := by
        apply (Nat.dvd_add_iff_left (show d ∣ 3 ^ n * (d * 3 ^ k) from
          Nat.dvd_trans (Nat.dvd_mul_right d _) (Nat.dvd_mul_left _ _))).mpr
        rw [← Nat.mul_add, show 3 ^ n * (p * A a + d * 3 ^ k) = _ from he, Nat.mul_assoc d]
        exact Nat.dvd_mul_right _ _
      apply ((reduced.mul_right (hc.pow_right a)).mul_right (hc.pow_right n)).dvd_of_dvd_mul_left
      rw [Nat.mul_assoc (p * 2 ^ a), ← onesEq next]
      have eq : p * 2 ^ a * (3 ^ n * (X + 1)) =
          d * (3 ^ n * 3 ^ k * 3 * (y + 1)) + 2 * (3 ^ n * (p * A a)) := by
        calc
          _ = 3 ^ n * (p * 2 ^ a * (X + 1)) := by ac_rfl
          _ = _ := by rw [← hh]; grind
      rw [eq]
      exact Nat.dvd_add (Nat.dvd_mul_right _ _) (Nat.dvd_trans div (Nat.dvd_mul_left _ _))
    obtain ⟨z, ho, hz, hl⟩ := start hp hc dz (onesDiv more)
    exact ⟨z, ho, hz, hl, realizeE ha hap hd hw hlen lag ride h step next ho hl he⟩
  · rintro ⟨z, _, _, hl, v, hv, ht⟩
    exact (theoremE ha hap hlen lag ride h step next hv ht).mp hl

theorem adjacentFour {p d k j ap n : Nat} {w : List Nat}
    (cheap : p < d * 2 ^ k) (hap : 2 ≤ ap) (hw : ∀ e ∈ w, 0 < e)
    (hlen : w.length = j + n) (he : E 4 ap p d j n w) : j ≤ k + 1 := by
  have hb := sizeBound hap hw hlen he
  rw [show A 4 = 7 by rfl] at hb
  by_cases h : k + 2 ≤ j
  · have hm := Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by decide : 0 < 3) h)
    rw [Nat.pow_add, ← Nat.mul_assoc] at hm
    have hl := Nat.mul_le_mul_left d (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k)
    omega
  · omega

theorem blockScore {m p c x t Z a k : Nat} {word : List Nat}
    (r : Rides m p c x t Z word) (len : word.length = k + 2)
    (sum : betaW word = k + a + 1) :
    ∃ y v z, Lock p c x y ∧ Run y (List.replicate m 1) v ∧ Run v word z ∧
      0 < z ∧ Lock p c Z z ∧ m + word.length = m + k + 2 ∧
      c * (2 ^ (m + betaW word) * (z + 1)) = p * (2 ^ (m + k + a + 1) * (Z + 1)) := by
  obtain ⟨y, v, z, _, _, hy, hr, _, ht, _, hz, hl⟩ := r
  refine ⟨y, v, z, hy, hr, ht, hz, hl, by omega, ?_⟩
  rw [show m + betaW word = m + k + a + 1 by omega]
  unfold Lock at hl
  rw [Nat.mul_left_comm c, hl, Nat.mul_left_comm p]

/-- Exact delayed-joining prefix score transfer identity (critic-requested bridge):
    If a visitor locks onto a host endpoint `Z` (reached after prefix `N0` odd steps
    and cumulative gap `B0`) with ratio `p / c`, then the visitor's shifted score
    equals `(p * 3^N0) / (c * 2^B0)` times the host's shifted score at step `N0 + N`. -/
theorem prefixScoreTransfer {p c Z z N0 B0 N B : Nat} (hl : Lock p c Z z) :
    (c * 2 ^ B0) * (2 ^ B * (z + 1) * 3 ^ (N0 + N)) =
    (p * 3 ^ N0) * (2 ^ (B0 + B) * (Z + 1) * 3 ^ N) := by
  unfold Lock at hl
  rw [Nat.pow_add 3 N0 N, Nat.pow_add 2 B0 B]
  calc (c * 2 ^ B0) * (2 ^ B * (z + 1) * (3 ^ N0 * 3 ^ N))
    _ = (c * (z + 1)) * (2 ^ B0 * 2 ^ B * 3 ^ N0 * 3 ^ N) := by ac_rfl
    _ = (p * (Z + 1)) * (2 ^ B0 * 2 ^ B * 3 ^ N0 * 3 ^ N) := by rw [hl]
    _ = (p * 3 ^ N0) * (2 ^ B0 * 2 ^ B * (Z + 1) * 3 ^ N) := by ac_rfl

/-- Strict global cheapness condition for delayed joining:
    if `p * 3^N0 < c * 2^B0`, then the visitor's shifted score is strictly smaller
    than the host's shifted score along the matching block. -/
theorem delayedJoinStrict {p c Z z N0 B0 N B : Nat}
    (hl : Lock p c Z z) (hcheap : p * 3 ^ N0 < c * 2 ^ B0) :
    2 ^ B * (z + 1) * 3 ^ (N0 + N) < 2 ^ (B0 + B) * (Z + 1) * 3 ^ N := by
  have heq := prefixScoreTransfer (N0 := N0) (B0 := B0) (N := N) (B := B) hl
  have hpos : 0 < 2 ^ (B0 + B) * (Z + 1) * 3 ^ N :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos Z)) (Nat.pow_pos (by decide))
  have hlt := Nat.mul_lt_mul_of_pos_right hcheap hpos
  rw [← heq] at hlt
  exact Nat.lt_of_mul_lt_mul_left hlt

end GrowingTrains
