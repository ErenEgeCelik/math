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

theorem unpaddedNoDiscount :
    ∀ (K N x : Nat), 0 < K → ¬ (3 ∣ x + 1) →
      (∀ b : Nat, 0 < b → b ≤ K → b ∣ N) →
      ∀ y p c M D : Nat, TwoChain K (N + 1) x y p c M D → D ≤ M := by
  sorry

theorem unpaddedObstructedWords :
    ∀ K minimum minStart : Nat, 0 < K →
      ∃ n x X : Nat, minimum ≤ n ∧ minStart ≤ x ∧ ¬ (3 ∣ x + 1) ∧ Run x (TwoWord n) X ∧
        ∀ y p c M D : Nat, TwoChain K n x y p c M D → D ≤ M := by
  sorry

theorem inverseTrainCover :
    ∀ (k x X : Nat) (h : List Nat), 0 < k → 3 ^ k ∣ x + 1 →
      Run x h X →
      ∃ y : Nat, y < x ∧ Lock (2 ^ k) (3 ^ k) x y ∧
        Run y (train k) x ∧ Run y (train k ++ h) X := by
  sorry

theorem inverseTrainRide :
    ∀ (X : Orbit) (k : Nat), 0 < k → 3 ^ k ∣ X.x 0 + 1 →
      ∃ Y : Orbit, Y.x 0 < X.x 0 ∧ (∀ i : Nat, Y.x (k + i) = X.x i) ∧
        InfiniteRide X Y (2 ^ k) (3 ^ k) := by
  sorry

theorem oneThirdExitCert :
    ∀ a : Nat, 3 ≤ a → Cert 1 2 1 0 [1, a] [2, a - 2] := by
  sorry

theorem oneThirdExitCoalescence :
    ∀ a x X : Nat, 3 ≤ a → Run x [1, a] X →
      ∃ y : Nat, y < x ∧ Lock 1 2 x y ∧ Run y [2, a - 2] X := by
  sorry

theorem offsetPair :
    ∀ x y X : Nat, y + 2 = x → OddN y → Run x [1, 2] X →
      ∃ Y : Nat, Y + 2 = X ∧ Run y [2, 1] Y := by
  sorry

def OffsetBridge (a r modulus p c shift : Nat) (v : List Nat) : Prop :=
  ∀ x : Nat, x % modulus = r →
    ∃ y X Y : Nat, y + 2 = x ∧ Run x [1, a, 1] X ∧ Run y v Y ∧
      c * (Y + 1) + shift = p * (X + 1)

theorem offsetBridgeEight :
    OffsetBridge 8 358115 524288 243 256 108 [2, 2, 1, 1, 1, 1, 3, 7] := by
  sorry

theorem offsetBridgeNine :
    OffsetBridge 9 1139939 4194304 729 1024 70 [2, 2, 1, 1, 1, 1, 1, 2, 10] := by
  sorry

def ComposedOffsetBridge (a p c shift : Nat) (v : List Nat) : Prop :=
  ∀ n : Nat,
    ∃ x y m w X Y : Nat, y < x ∧ x = 2 * y + 3 ∧ w + 2 = m ∧
      Run x (2 :: (List.replicate n [1, 2]).flatten) m ∧
      Run y (1 :: (List.replicate n [2, 1]).flatten) w ∧
      Run m [1, a, 1] X ∧ Run w v Y ∧ c * (Y + 1) + shift = p * (X + 1)

theorem composedOffsetEight :
    ComposedOffsetBridge 8 243 256 108 [2, 2, 1, 1, 1, 1, 3, 7] := by
  sorry

theorem composedOffsetNine :
    ComposedOffsetBridge 9 729 1024 70 [2, 2, 1, 1, 1, 1, 1, 2, 10] := by
  sorry

end GtCoalesceOffset
