import Init

namespace TwoRunLaurent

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
  | a :: w => (if a then 1 else 0) + ones w

def Reject (w : Word) : Prop := ¬ (twos w - threes w ∣ B w)
def Cuts (w : Word) : Prop := ∀ u v : Word, w = u ++ v → Reject (v ++ u)
def tile (g : Nat) : Word := true :: List.replicate g false
def gapsWord (gs : List Nat) : Word := (gs.map tile).flatten

def block (a : Nat) (gs : List Nat) := repWord [true] a ++ gapsWord gs
def twoRun (a b : Nat) (gs hs : List Nat) : Word := block a gs ++ block b hs
def gapHalf (u : Word) := (twos u + B u - threes u) / 2
def numerator (b : Nat) (u v : Word) :=
  3^b * threes v * gapHalf u + 2^b * twos u * gapHalf v
def P (a b : Nat) (gs hs : List Nat) := twos (twoRun a b gs hs)
def D (a b : Nat) (gs hs : List Nat) := P a b gs hs - threes (twoRun a b gs hs)

/- Integer Bernoulli inequality and the two rational separators. -/
private theorem bern (x y u : Nat) (hy : y ≤ x) (h : u*x ≤ u*y + x) (k : Nat) :
    u*x^k ≤ u*y^k + k*x^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    have h₁ := Nat.mul_le_mul_right (x^k) h
    have h₂ := Nat.mul_le_mul_right y ih
    have h₃ := Nat.mul_le_mul_left (k*x^k) hy
    grind

private theorem separate {L O p q : Nat} (h : 3^O < 2^L) (hq : 0 < q)
    (hp : 2^p < 3^q) : p*O < L*q := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  rw [Nat.pow_mul, Nat.pow_mul]
  have e : (3^q)^O = (3^O)^q := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm q]
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt hp) O) (Nat.le_of_eq e))
    (Nat.pow_lt_pow_left h (Nat.ne_of_gt hq))

private theorem splitPower (b i j k : Nat) (h : k = i*j) : b^k = (b^i)^j := by
  rw [h,Nat.pow_mul]

private theorem splitPowerAdd (b i j k r : Nat) (h : k = i*j+r) :
    b^k = (b^i)^j*b^r := by rw [h,Nat.pow_add,Nat.pow_mul]

/- Laurent core adapted from collatz_single_run_laurent. The degree
   budget now uses 2*O < 5*(3*a+2), where a is the available exponent.
   Bounding the least common multiple. All factorial valuations are truncated
   at an explicit natural index. -/
private def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

private theorem facSucc (i : Nat) : fac (i+1) = (i+1)*fac i := rfl

private theorem facPos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

private theorem binTerm (x y i j : Nat) :
    ∃ b, fac (i+j) = b*(fac i*fac j) ∧ b*x^i*y^j ≤ (x+y)^(i+j) := by
  induction i generalizing j with
  | zero =>
    refine ⟨1, by simp [fac], ?_⟩
    simpa using Nat.pow_le_pow_left (Nat.le_add_left y x) j
  | succ i hi =>
    induction j with
    | zero =>
      refine ⟨1, by simp [fac], ?_⟩
      simpa using Nat.pow_le_pow_left (Nat.le_add_right x y) (i+1)
    | succ j hj =>
      obtain ⟨a, ha, ea⟩ := hi (j+1)
      obtain ⟨b, hb, eb⟩ := hj
      rw [show i.succ+j=i+j.succ by omega] at hb eb
      refine ⟨a+b, ?_, ?_⟩
      · rw [show i.succ+j.succ=(i+j.succ)+1 by omega, facSucc, facSucc i, facSucc j]
        rw [facSucc j] at ha
        rw [facSucc i] at hb
        have aa := congrArg (fun z => (i+1)*z) ha
        have bb := congrArg (fun z => (j+1)*z) hb
        grind
      · have aa := Nat.mul_le_mul_right x ea
        have bb := Nat.mul_le_mul_right y eb
        rw [show i.succ+j.succ=(i+j.succ)+1 by omega, Nat.pow_succ (x+y),
          Nat.pow_succ x, Nat.pow_succ y]
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_add ((x+y)^(i+j.succ))]
        apply Nat.add_le_add
        · rw [Nat.pow_succ y] at aa
          exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) aa
        · rw [Nat.pow_succ x] at bb
          exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) bb

private def denom (m : Nat) := fac (3*m)*fac (2*m)*fac m

private theorem multinomial (m : Nat) :
    ∃ b, fac (6*m) = denom m*b ∧ b ≤ 432^m := by
  obtain ⟨a, ha, ea⟩ := binTerm 1 1 (3*m) (3*m)
  obtain ⟨b, hb, eb⟩ := binTerm 2 1 (2*m) m
  rw [show 3*m+3*m=6*m by omega] at ha ea
  rw [show 2*m+m=3*m by omega] at hb eb
  simp only [Nat.one_pow, Nat.mul_one] at ea eb
  refine ⟨a*b, ?_, ?_⟩
  · unfold denom
    calc
      _ = a*(fac (3*m)*(b*(fac (2*m)*fac m))) := by rw [← hb, ha]
      _ = _ := by ac_rfl
  · apply Nat.le_of_mul_le_mul_right (c := 2^(2*m)) _ (Nat.pow_pos (by decide))
    rw [Nat.mul_assoc, ← show (1+1)^(6*m)*(2+1)^(3*m) = 432^m*2^(2*m) by
      rw [Nat.pow_mul, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow, ← Nat.mul_pow]]
    exact Nat.mul_le_mul ea eb

private def Prime (p : Nat) := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private theorem primeDvd (n : Nat) (hn : 1 < n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : Prime n
    · exact ⟨n,h,Nat.dvd_refl _⟩
    apply Classical.byContradiction
    intro fail
    apply h
    refine ⟨hn, fun d hd => ?_⟩
    have h₁ := Nat.le_of_dvd (by omega : 0 < n) hd
    have h₂ : d ≠ 0 := by intro he; rw [he, Nat.zero_dvd] at hd; omega
    by_cases hh : 1 < d ∧ d < n
    · obtain ⟨p,hp,hpd⟩ := ih d hh.2 hh.1
      exact False.elim (fail ⟨p,hp,Nat.dvd_trans hpd hd⟩)
    omega

private theorem stripP {p : Nat} (hp : Prime p) (n : Nat) (hn : 0 < n) :
    ∃ r t, n = p^r*t ∧ Nat.Coprime p t := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : p ∣ n
    · obtain ⟨r,t,e,c⟩ := ih (n/p) (Nat.div_lt_self hn hp.1)
        (Nat.div_pos (Nat.le_of_dvd hn h) (by have := hp.1; omega))
      refine ⟨r+1,t,?_,c⟩
      calc
        n = p*(n/p) := (Nat.mul_div_cancel' h).symm
        _ = _ := by rw [e, Nat.pow_succ]; ac_rfl
    · refine ⟨0,n,by simp,?_⟩
      rcases hp.2 _ (Nat.gcd_dvd_left p n) with he|he
      · exact he
      · exact False.elim (h (he ▸ Nat.gcd_dvd_right p n))

private theorem byPowers {n z : Nat} (hn : 0 < n)
    (h : ∀ p r, Prime p → p^r ∣ n → p^r ∣ z) : n ∣ z := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : n = 1
    · simp [he]
    obtain ⟨p,hp,hd⟩ := primeDvd n (by omega)
    obtain ⟨r,t,eq,c⟩ := stripP hp n hn
    have hr : r ≠ 0 := by
      intro e; rw [e, Nat.pow_zero, Nat.one_mul] at eq
      rw [eq] at hd
      have := c.eq_one_of_dvd hd
      exact (Nat.ne_of_gt hp.1) this
    have ht : 0 < t := by cases t <;> simp_all
    have hlt : t < n := by
      rw [eq]
      have hpow := Nat.pow_lt_pow_right hp.1 (Nat.pos_of_ne_zero hr)
      simpa using Nat.mul_lt_mul_of_pos_right hpow ht
    have ht' := ih t hlt ht (fun q i hq hqi =>
      h q i hq (Nat.dvd_trans hqi (eq.symm ▸ Nat.dvd_mul_left t (p^r) : t ∣ n)))
    have hd' : p^r ∣ n := ⟨t,eq⟩
    rw [eq]
    exact (c.pow_left r).mul_dvd_of_dvd_of_dvd (h p r hp hd') ht'

private def valF (p n : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => valF p n i + n / p^(i+1)

private theorem valStep {n p r t : Nat} (hp : Prime p)
    (he : n+1 = p^r*t) (hc : Nat.Coprime p t) (i : Nat) :
    valF p (n+1) i = valF p n i + min i r := by
  induction i with
  | zero => simp [valF]
  | succ i ih =>
    simp only [valF, ih, Nat.succ_div]
    have hh : p^(i+1) ∣ n+1 ↔ i+1 ≤ r := by
      rw [he, ← Nat.pow_dvd_pow_iff_le_right hp.1]
      exact ⟨(hc.pow_left _).dvd_of_dvd_mul_right, fun h => Nat.dvd_mul_right_of_dvd h _⟩
    split <;> omega

private theorem valFac {p : Nat} (hp : Prime p) (n i : Nat) (h : n ≤ i) :
    ∃ t, fac n = p^(valF p n i)*t ∧ Nat.Coprime p t := by
  induction n with
  | zero =>
    have h₀ : valF p 0 i = 0 := by induction i <;> simp_all [valF]
    exact ⟨1, by simp [fac,h₀], Nat.coprime_one_right _⟩
  | succ n ih =>
    obtain ⟨a,ha,ca⟩ := ih (by omega)
    obtain ⟨r,b,hb,cb⟩ := stripP hp (n+1) (Nat.succ_pos _)
    have hr : r ≤ i := by
      have h₁ := Nat.le_of_dvd (Nat.succ_pos n) (show p^r ∣ n+1 from ⟨b,hb⟩)
      have h₂ : 2^r ≤ p^r := Nat.pow_le_pow_left hp.1 r
      have h₃ : r < 2^r := Nat.lt_two_pow_self
      omega
    refine ⟨a*b, ?_, ca.mul_right cb⟩
    rw [valStep hp hb cb, Nat.min_eq_right hr, Nat.pow_add, facSucc, ha]
    rw [hb]
    ac_rfl

private def cost (p m i : Nat) :=
  valF p (3*m) i + valF p (2*m) i + valF p m i

private theorem denomVal {p : Nat} (hp : Prime p) (m : Nat) :
    ∃ t, denom m = p^(cost p m (6*m))*t ∧ Nat.Coprime p t := by
  obtain ⟨a,ha,ca⟩ := valFac hp (3*m) (6*m) (by omega)
  obtain ⟨b,hb,cb⟩ := valFac hp (2*m) (6*m) (by omega)
  obtain ⟨c,hc,cc⟩ := valFac hp m (6*m) (by omega)
  refine ⟨a*b*c,?_, (ca.mul_right cb).mul_right cc⟩
  unfold denom cost
  rw [ha,hb,hc,Nat.pow_add,Nat.pow_add]
  ac_rfl

private theorem floors (m v : Nat) (hv : 0 < v) :
    3*m/v + 2*m/v + m/v + (if m < v ∧ v ≤ 6*m then 1 else 0) ≤ 6*m/v := by
  have eq (a b : Nat) (e : 6*m = a*b) (ha : 0 < a) : 6*m/v/a = b/v := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm v a, ← Nat.div_div_eq_div_mul, e,
      Nat.mul_div_cancel_left _ ha]
  have h₂ := eq 2 (3*m) (by omega) (by decide)
  have h₃ := eq 3 (2*m) (by omega) (by decide)
  have h₆ := eq 6 m rfl (by decide)
  split
  next h =>
    have := Nat.div_pos h.2 hv
    have := Nat.div_eq_of_lt h.1
    omega
  next => omega

private theorem valNonneg {p : Nat} (hp : Prime p) (m i : Nat) :
    cost p m i ≤ valF p (6*m) i := by
  have hh := hp.1
  unfold cost
  induction i with
  | zero => simp [valF]
  | succ i ih =>
    have := floors m (p^(i+1)) (Nat.pow_pos (by omega))
    simp only [valF]
    omega

private theorem valBound {m p r : Nat} (hp : Prime p) (hm : 0 < m)
    (hr : p^r ≤ 6*m) (i : Nat) :
    ∃ s, p^s ≤ m ∧ cost p m i + min i r ≤ valF p (6*m) i + s := by
  induction i with
  | zero => exact ⟨0,hm,by simp [cost,valF]⟩
  | succ i ih =>
    obtain ⟨s,hs,hi⟩ := ih
    have hh := hp.1
    have hf := floors m (p^(i+1)) (Nat.pow_pos (by omega))
    unfold cost at hi ⊢
    simp only [valF]
    by_cases e : p^(i+1) ≤ m
    · refine ⟨min (i+1) r, Nat.le_trans (Nat.pow_le_pow_right (by omega)
        (Nat.min_le_left _ _)) e, Nat.add_le_add_right (valNonneg hp m (i+1)) _⟩
    · refine ⟨s,hs,?_⟩
      by_cases f : i+1 ≤ r
      · have := Nat.le_trans (Nat.pow_le_pow_right (by omega : 0 < p) f) hr
        rw [ite_eq_left (by omega)] at hf
        omega
      omega

private def d : Nat → Nat
  | 0 => 1
  | i+1 => Nat.lcm (d i) (i+1)

private theorem dPos (i : Nat) : 0 < d i := by
  induction i with
  | zero => decide
  | succ i ih => exact Nat.lcm_pos ih (Nat.succ_pos _)

private theorem clears {i k : Nat} (hk : 0 < k) (hle : k ≤ i) : k ∣ d i := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases he : k = i+1
    · rw [he]; exact Nat.dvd_lcm_right _ _
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

private theorem leastD {z i : Nat} (h : ∀ k, 0 < k → k ≤ i → k ∣ z) : d i ∣ z := by
  induction i with
  | zero => exact Nat.one_dvd _
  | succ i ih =>
    exact Nat.lcm_dvd (ih (fun k hk hl => h k hk (by omega))) (h _ (by omega) (by omega))

private theorem lcmSix (m : Nat) (hm : 0 < m) :
    ∃ b, fac (6*m) = denom m*b ∧ d (6*m) ∣ d m*b ∧ d m*b ≤ d m*432^m := by
  obtain ⟨b,heb,hb⟩ := multinomial m
  refine ⟨b,heb,leastD ?_, Nat.mul_le_mul_left _ hb⟩
  intro k hk hkm
  apply byPowers hk
  intro p r hp hd
  have hpr := Nat.le_trans (Nat.le_of_dvd hk hd) hkm
  have hr : r ≤ 6*m := by
    have := Nat.lt_two_pow_self (n := r)
    have h₂ : 2^r ≤ p^r := Nat.pow_le_pow_left hp.1 r
    omega
  obtain ⟨s,hs,he⟩ := valBound hp hm hpr (6*m)
  rw [Nat.min_eq_right hr] at he
  obtain ⟨a,ha,ca⟩ := denomVal hp m
  obtain ⟨t,ht,_⟩ := valFac hp (6*m) (6*m) (Nat.le_refl _)
  have hpos : 0 < p := Nat.lt_trans (by decide) hp.1
  have hh := Nat.pow_dvd_pow p he
  rw [Nat.pow_add, Nat.pow_add] at hh
  have hh' : p^(cost p m (6*m))*p^r ∣ fac (6*m)*d m :=
    Nat.dvd_trans hh (Nat.mul_dvd_mul (show p^(valF p (6*m) (6*m)) ∣ fac (6*m)
      from ⟨t,ht⟩) (clears (Nat.pow_pos hpos) hs))
  rw [heb, ha, show p^(cost p m (6*m))*a*b*d m =
      p^(cost p m (6*m))*(a*(d m*b)) by ac_rfl] at hh'
  exact (ca.pow_left r).dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hpos) hh')

private theorem boundD (n : Nat) (hn : ∃ j, n = 6^j) : d (10*n) ≤ 432^(2*n) := by
  obtain ⟨j,rfl⟩ := hn
  induction j with
  | zero => decide
  | succ j ih =>
    have hj : 0 < 6^j := Nat.pow_pos (by decide)
    obtain ⟨b,he,hd,hb⟩ := lcmSix (10*6^j) (by omega)
    have hpos : 0 < b := by
      have := facPos (6*(10*6^j))
      cases b with
      | zero => simp_all
      | succ b => omega
    rw [Nat.pow_succ 6 j, show 10*(6^j*6) = 6*(10*6^j) by omega]
    apply Nat.le_trans (Nat.le_of_dvd (Nat.mul_pos (dPos _) hpos) hd)
    apply Nat.le_trans hb
    rw [show 2*(6^j*6) = 2*6^j+10*6^j by omega, Nat.pow_add]
    exact Nat.mul_le_mul_right _ ih

private theorem growth (n : Nat) (hn : 36 ≤ n) : 4800*n*(10*n+1) < 2^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => decide
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.pow_succ]
    have := Nat.zero_le (k*k)
    grind

private theorem chooseDegree (O a n : Nat) (ha : 2*O < 5*(3*a+2))
    (hn : 36 ≤ n) (hp : ∃ j, n = 6^j) (he : ∃ k, n = 2*k) (h : 52*n+5 ≤ a) :
    ∃ N, 36 ≤ N ∧ (∃ j, N = 6^j) ∧ (∃ k, N = 2*k) ∧ 52*N+5 ≤ a ∧
      2*O*(10*N+1) ≤ 2^N := by
  by_cases e : 2*O*(10*n+1) ≤ 2^n
  · exact ⟨n,hn,hp,he,h,e⟩
  have big := Nat.lt_of_mul_lt_mul_right (Nat.lt_trans (growth n hn) (Nat.lt_of_not_ge e))
  obtain ⟨j,hj⟩ := hp
  exact chooseDegree O a (n*6) ha (by omega) ⟨j+1,by rw [Nat.pow_succ,hj]⟩
    ⟨n*3,by omega⟩ (by omega)
termination_by O-n

private def scaleM (n : Nat) := (10*n+1)*d (10*n)
private def sizeR (n : Nat) := 524288^n
private def mass (n : Nat) := 4*8589934592^n

private theorem scaleFacts (n O a : Nat) (hn : 36 ≤ n) (hp : ∃ j, n = 6^j)
    (ha : 52*n+5 ≤ a) (ho : 2*O*(10*n+1) ≤ 2^n) :
    0 < scaleM n ∧ (∀ k, 0 < k → k ≤ 10*n+1 → k ∣ scaleM n) ∧
    2*O*scaleM n ≤ sizeR n ∧ 8*scaleM n*mass n ≤ 2^a := by
  have hm := boundD n hp
  have hh : d (10*n) ≤ (2^18)^n := by
    rw [Nat.pow_mul] at hm
    exact Nat.le_trans hm (Nat.pow_le_pow_left (by decide) n)
  have h₁ : 10*n+1 ≤ 2^n := by
    have := growth n hn
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 4800*n)) (Nat.le_of_lt this)
  unfold scaleM sizeR mass
  refine ⟨Nat.mul_pos (by omega) (dPos _), ?_, ?_, ?_⟩
  · intro k hk hl
    by_cases e : k = 10*n+1
    · rw [e]; exact Nat.dvd_mul_right _ _
    exact Nat.dvd_mul_left_of_dvd (clears hk (by omega)) _
  · rw [← Nat.mul_assoc]
    have h := Nat.mul_le_mul ho hh
    rw [← Nat.mul_pow] at h
    exact h
  · have h := Nat.mul_le_mul h₁ hh
    rw [← Nat.mul_pow] at h
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 h))
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) ha)
    rw [Nat.pow_add, Nat.pow_mul, show (2^52 : Nat) = (2*2^18)*8589934592 by decide,
      Nat.mul_pow (2*2^18)]
    grind

/- Sparse coefficients in the variable -x. Equal exponents may occur more
   than once. This keeps every weight nonnegative, including at degree zero. -/
private abbrev Terms := List (Int × Nat)

private def good (D : Nat) (p : Terms) : Prop :=
  ∀ t ∈ p, t.1.natAbs ≤ D ∧ 12^(-t.1).toNat ∣ t.2

private def hasC (p : Terms) := ∃ m, (0,m) ∈ p ∧ 0 < m
private def weight : Terms → Nat
  | [] => 0
  | t::p => t.2 + weight p

private def ev (x : Rat) : Terms → Rat
  | [] => 0
  | t::p => t.2 * (-x)^t.1 + ev x p

private def timesT (t : Int × Nat) (p : Terms) : Terms :=
  p.map (fun s => (t.1+s.1,t.2*s.2))
private def times (p q : Terms) : Terms := p.flatMap (fun t => timesT t q)

private theorem timesMem {p q : Terms} {t : Int × Nat} : t ∈ times p q ↔
    ∃ u ∈ p, ∃ v ∈ q, (u.1+v.1,u.2*v.2) = t := by
  simp [times,timesT]

private theorem timesGood {p q : Terms} {a b : Nat} (hp : good a p) (hq : good b q) :
    good (a+b) (times p q) := by
  intro t ht
  obtain ⟨u,hu,v,hv,rfl⟩ := timesMem.mp ht
  obtain ⟨h₁,h₂⟩ := hp u hu
  obtain ⟨h₃,h₄⟩ := hq v hv
  refine ⟨Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add h₁ h₃), ?_⟩
  have h := Nat.mul_dvd_mul h₂ h₄
  rw [← Nat.pow_add] at h
  exact Nat.dvd_trans (Nat.pow_dvd_pow 12 (by dsimp; omega)) h

private theorem timesC {p q : Terms} (hp : hasC p) (hq : hasC q) : hasC (times p q) := by
  obtain ⟨m,hm,h₁⟩ := hp
  obtain ⟨n,hn,h₂⟩ := hq
  exact ⟨m*n,timesMem.mpr ⟨_,hm,_,hn,rfl⟩,Nat.mul_pos h₁ h₂⟩

private theorem timesWeight (p q : Terms) : weight (times p q) = weight p * weight q := by
  have ap (s t : Terms) : weight (s++t) = weight s + weight t := by
    induction s <;> simp_all [weight,Nat.add_assoc]
  have mt (u : Int × Nat) : weight (timesT u q) = u.2*weight q := by
    induction q <;> simp_all [timesT,weight,Nat.mul_add]
  induction p with
  | nil => simp [times,weight]
  | cons t p ih =>
    change weight (timesT t q ++ times p q) = _
    rw [ap,mt,ih,weight,Nat.add_mul]

private theorem timesEv (p q : Terms) (x : Rat) (hx : 0 < x) :
    ev x (times p q) = ev x p * ev x q := by
  have ap (s t : Terms) : ev x (s++t) = ev x s + ev x t := by
    induction s <;> simp_all [ev,Rat.add_assoc,Rat.zero_add]
  have mt (u : Int × Nat) : ev x (timesT u q) = u.2*(-x)^u.1*ev x q := by
    induction q with
    | nil => simp [timesT,ev]
    | cons t q ih =>
      change (↑(u.2*t.2) : Rat)*(-x)^(u.1+t.1) + ev x (timesT u q) = _
      rw [ih,Rat.natCast_mul,Rat.zpow_add (by grind : -x ≠ 0),ev]
      grind
  induction p with
  | nil => simp [times,ev]
  | cons t p ih =>
    change ev x (timesT t q ++ times p q) = _
    rw [ap,mt,ih,ev,Rat.add_mul]

private def Expansion (D A : Nat) (f : Rat → Rat) : Prop :=
  ∃ p, good D p ∧ hasC p ∧ weight p ≤ A ∧ ∀ x, 0 < x → ev x p = f x

private theorem Expansion.mul {D E A B : Nat} {f g : Rat → Rat}
    (hf : Expansion D A f) (hg : Expansion E B g) :
    Expansion (D+E) (A*B) (fun x => f x*g x) := by
  obtain ⟨p,hp,cp,wp,ep⟩ := hf
  obtain ⟨q,hq,cq,wq,eq⟩ := hg
  refine ⟨times p q,timesGood hp hq,timesC cp cq,?_,fun x hx => ?_⟩
  · rw [timesWeight]; exact Nat.mul_le_mul wp wq
  · rw [timesEv _ _ _ hx, ep x hx, eq x hx]

private theorem Expansion.pow {D A : Nat} {f : Rat → Rat}
    (hf : Expansion D A f) (n : Nat) : Expansion (D*n) (A^n) (fun x => (f x)^n) := by
  induction n with
  | zero =>
    refine ⟨[(0,1)],?_,⟨1,by simp,by decide⟩,by simp [weight],?_⟩
    · simp [good]
    · intro x hx; simp [ev,Rat.add_zero]
  | succ n ih =>
    rw [Nat.mul_succ,Nat.pow_succ]
    simp only [Rat.pow_succ]
    exact ih.mul hf

private def lin (x : Rat) := 3-x
private def quad (x : Rat) := 7-x-12/x
private def cubic (x : Rat) := 16-7*x+x^2-12/x
private def R (x : Rat) := cubic x ^ 3 * quad x ^ 4
private def F (n : Nat) (x : Rat) := (3-x) * R x ^ n

private theorem expandF (n : Nat) : Expansion (10*n+1) (mass n) (F n) := by
  have hl : Expansion 1 4 lin := by
    refine ⟨[(0,3),(1,1)],?_,⟨3,by simp,by decide⟩,by decide,?_⟩
    · simp [good]
    · intro x hx; simp [ev,lin]; grind
  have hz (x : Rat) : (-x)^(-1 : Int) = -(x⁻¹) := by
    rw [Rat.zpow_neg, Rat.zpow_one]
    grind
  have hq : Expansion 1 20 quad := by
    refine ⟨[(0,7),(1,1),(-1,12)],?_,⟨7,by simp,by decide⟩,by decide,?_⟩
    · simp [good]
    · intro x hx; simp [ev,quad,hz]; grind
  have hc : Expansion 2 36 cubic := by
    refine ⟨[(0,16),(1,7),(2,1),(-1,12)],?_,⟨16,by simp,by decide⟩,by decide,?_⟩
    · simp [good]
    · intro x hx
      have h₂ : (-x)^(2:Int) = (-x)^2 := rfl
      simp [ev,cubic,hz,h₂]; grind
  have hr : Expansion 10 8589934592 R := by
    obtain ⟨p,hg,hh,hw,he⟩ := (hc.pow 3).mul (hq.pow 4)
    exact ⟨p,hg,hh,Nat.le_trans hw (by decide),he⟩
  rw [Nat.add_comm]
  exact hl.mul (hr.pow n)

/- Homogeneous Horner evaluation includes both endpoints. -/
private def hor (u v : Rat) : List Nat → Rat
  | [] => 0
  | c::cs => c*u^cs.length + v*hor u v cs

private def linear (a b : Nat) : Nat → List Nat → List Nat
  | k, [] => [k]
  | k, c::cs => (a*c+k) :: linear a b (b*c) cs

private def grow (a b : Nat) (cs : List Nat) : Nat → List Nat
  | 0 => cs
  | n+1 => linear a b 0 (grow a b cs n)

private theorem horLinear (a b : Nat) (u v : Rat) (cs : List Nat) (k : Nat) :
    hor u v (linear a b k cs) = k*u^cs.length + (a*u+b*v)*hor u v cs := by
  have len (ts : List Nat) (m : Nat) : (linear a b m ts).length = ts.length+1 := by
    induction ts generalizing m <;> simp_all [linear]
  induction cs generalizing k with
  | nil => simp [linear,hor,Rat.add_zero]
  | cons c cs ih =>
    rw [linear,hor,len,ih,hor,List.length_cons,Rat.pow_succ,Rat.natCast_add,
      Rat.natCast_mul,Rat.natCast_mul]
    grind

private theorem horGrow (a b : Nat) (u v : Rat) (cs : List Nat) (n : Nat) :
    hor u v (grow a b cs n) = (a*u+b*v)^n*hor u v cs := by
  induction n with
  | zero => simp [grow]
  | succ n ih =>
    rw [grow,horLinear,ih,Rat.pow_succ]
    grind

private def dominates : List Nat → List Nat → Bool
  | [], [] => true
  | c::cs, d::ds => decide (d < c) && dominates cs ds
  | _, _ => false

private theorem horLe (u v : Rat) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (cs ds : List Nat) (h : dominates cs ds = true) :
    ds.length = cs.length ∧ hor u v ds ≤ hor u v cs := by
  induction cs generalizing ds with
  | nil => cases ds <;> simp_all [dominates,hor]
  | cons c cs ih =>
    cases ds with
    | nil => contradiction
    | cons e es =>
      simp only [dominates,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨hl,he⟩ := ih es h.2
      refine ⟨by simp [hl],?_⟩
      rw [hor,hor,hl]
      have := Rat.mul_le_mul_of_nonneg_left he hv
      have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (Nat.le_of_lt h.1))
        (Rat.pow_nonneg (n := cs.length) hu)
      grind

private def cert (l r d a b c e f g : Nat) :=
  dominates (grow 1 1 (grow l r [d^10] 7) 10)
    (grow f g (grow c e (grow a b [524288] 6) 7) 4)

private theorem horOne (d : Nat) (u v : Rat) : hor u v [d] = d := by
  simp [hor,Rat.add_zero]

private theorem useCert (l r d a b c e f g : Nat) (hc : cert l r d a b c e f g = true)
    (u v x y : Rat) (hd : 0 < (d : Rat)) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u+v = 1) (hw : l*u+r*v = d*x) (ha : a*u+b*v = d*(x-2))
    (hb : c*u+e*v = d*y) (hf : f*u+g*v = d*(4-x)) :
    524288*((x-2)^6*y^7*(4-x)^4) ≤ x^7 := by
  unfold cert at hc
  have he := (horLe u v hu hv _ _ hc).2
  simp only [horGrow,horOne,hw,ha,hb,hf,Rat.natCast_pow,Rat.natCast_ofNat,
    Rat.one_mul,h] at he
  apply Rat.le_of_mul_le_mul_left (c := (d:Rat)^17) _ (Rat.pow_pos hd)
  rw [Lean.Grind.CommSemiring.mul_pow (d:Rat) x,
      Lean.Grind.CommSemiring.mul_pow (d:Rat) (x-2),
      Lean.Grind.CommSemiring.mul_pow (d:Rat) y,
      Lean.Grind.CommSemiring.mul_pow (d:Rat) (4-x)] at he
  grind

private theorem cert1 : cert 10 12 5 0 2 5 3 10 8 = true := by decide
private theorem cert2 : cert 12 15 5 2 5 3 0 8 5 = true := by decide
private theorem cert3 : cert 9 11 3 3 5 0 2 3 1 = true := by decide
private theorem cert4 : cert 11 12 3 5 6 2 3 1 0 = true := by decide

private theorem Ridentity (x : Rat) (hx : 0 < x) :
    x^7*R x = (x-2)^6*(x-3)^7*(4-x)^4 := by
  have h : x*cubic x = (x-2)^2*(x-3) := by unfold cubic; grind
  have g : x*quad x = (x-3)*(4-x) := by unfold quad; grind
  have aux (a b c d e : Rat) (hp : x*a=b^2*c) (hq : x*d=c*e) :
      x^7*(a^3*d^4) = b^6*c^7*e^4 := by
    calc
      _ = (x*a)^3*(x*d)^4 := by grind
      _ = _ := by rw [hp,hq]; grind
  exact aux _ _ _ _ _ h g

private theorem ratPowLe {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) (n : Nat) : x^n ≤ y^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih hx)
      (Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (Rat.le_trans hx h)))

private theorem reverseOdd (a b x z : Rat) (hz : 0 < z)
    (lo : 0 ≤ a*(3-x)^7*b) (hi : 524288*(a*(3-x)^7*b) ≤ z) :
    -z ≤ 524288*(a*(x-3)^7*b) ∧ 524288*(a*(x-3)^7*b) ≤ z := by
  grind

private theorem Rsmall (x : Rat) (hl : 2 ≤ x) (hr : x ≤ 4) :
    -1 ≤ 524288*R x ∧ 524288*R x ≤ 1 := by
  have hw := Ridentity x (by grind)
  have hp : 0 < x^7 := Rat.pow_pos (by grind)
  have hn := Rat.pow_nonneg (n := 6) (by grind : 0 ≤ x-2)
  have hq := Rat.pow_nonneg (n := 4) (by grind : 0 ≤ 4-x)
  suffices ht : -x^7 ≤ 524288*(x^7*R x) ∧ 524288*(x^7*R x) ≤ x^7 by
    exact ⟨Rat.le_of_mul_le_mul_left (by grind) hp, Rat.le_of_mul_le_mul_left (by grind) hp⟩
  rw [hw]
  rcases Rat.le_total (a := x) (b := 3) with h|h
  · have h₁ : 524288*((x-2)^6*(3-x)^7*(4-x)^4) ≤ x^7 := by
      by_cases he : 5*x ≤ 12
      · apply useCert _ _ _ _ _ _ _ _ _ cert1 ((12-5*x)/2) ((5*x-10)/2) <;> grind
      · apply useCert _ _ _ _ _ _ _ _ _ cert2 ((15-5*x)/3) ((5*x-12)/3) <;> grind
    have h₂ := Rat.mul_nonneg (Rat.mul_nonneg hn (Rat.pow_nonneg (n := 7)
      (by grind : 0 ≤ 3-x))) hq
    exact reverseOdd _ _ x _ hp h₂ h₁
  · have h₁ : 524288*((x-2)^6*(x-3)^7*(4-x)^4) ≤ x^7 := by
      by_cases he : 3*x ≤ 11
      · apply useCert _ _ _ _ _ _ _ _ _ cert3 ((11-3*x)/2) ((3*x-9)/2) <;> grind
      · apply useCert _ _ _ _ _ _ _ _ _ cert4 (12-3*x) (3*x-11) <;> grind
    have h₂ := Rat.mul_nonneg (Rat.mul_nonneg hn (Rat.pow_nonneg (n := 7)
      (by grind : 0 ≤ x-3))) hq
    grind

private theorem evenPower (r : Rat) (a : -1 ≤ r) (b : r ≤ 1) (n : Nat)
    (he : ∃ k, n = 2*k) : 0 ≤ r^n ∧ r^n ≤ 1 := by
  obtain ⟨k,rfl⟩ := he
  induction k with
  | zero => simp; decide
  | succ k ih =>
    rw [Nat.mul_succ, Lean.Grind.Semiring.pow_add]
    have h : 0 ≤ r^2 := by
      rcases Rat.le_total (a := 0) (b := r) with hr|hr
      · exact Rat.pow_nonneg hr
      · have := Rat.mul_nonneg (by grind : 0 ≤ -r) (by grind : 0 ≤ -r)
        grind
    have := Rat.mul_nonneg (by grind : 0 ≤ 1-r) (by grind : 0 ≤ 1+r)
    exact ⟨Rat.mul_nonneg ih.1 h,Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
      (by grind : r^2 ≤ 1) ih.1) (by grind)⟩

private theorem Fbound (n : Nat) (he : ∃ k, n = 2*k) (x : Rat) (hl : 2 ≤ x) (hr : x ≤ 4) :
    (x ≤ 3 → 0 ≤ sizeR n * F n x ∧ sizeR n * F n x ≤ 1) ∧
    (3 ≤ x → -1 ≤ sizeR n * F n x ∧ sizeR n * F n x ≤ 0) := by
  obtain ⟨a,b⟩ := Rsmall x hl hr
  obtain ⟨c,d⟩ := evenPower _ a b n he
  rw [Lean.Grind.CommSemiring.mul_pow] at c d
  have h : (sizeR n : Rat)*F n x = (3-x)*(524288^n*R x^n) := by
    unfold sizeR F
    rw [Rat.natCast_pow, Rat.natCast_ofNat]
    grind
  rw [h]
  constructor
  · intro hx
    exact ⟨Rat.mul_nonneg (by grind) c,
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left d (by grind)) (by grind)⟩
  · intro hx
    have := Rat.mul_nonneg (by grind : 0 ≤ x-3) c
    have := Rat.mul_le_mul_of_nonneg_left d (by grind : 0 ≤ x-3)
    grind

/- First differences on a rational mesh. The variation majorant V
   telescopes, so we need no explicit bound on its magnitude. -/
private def Within (e b : Rat) : Prop := -b ≤ e ∧ e ≤ b

private theorem Within.add {e b f c : Rat} (h : Within e b) (g : Within f c) :
    Within (e+f) (b+c) := by unfold Within at *; grind

private theorem Within.scale {e b : Rat} (h : Within e b) (z : Rat) :
    Within (z*e) (z.abs*b) := by
  unfold Within at *
  rcases Rat.le_total (a := 0) (b := z) with hz|hz
  · rw [Rat.abs_of_nonneg hz]
    have := Rat.mul_le_mul_of_nonneg_left h.1 hz
    have := Rat.mul_le_mul_of_nonneg_left h.2 hz
    grind
  · rw [Rat.abs_of_nonpos hz]
    have := Rat.mul_le_mul_of_nonneg_left h.1 (by grind : 0 ≤ -z)
    have := Rat.mul_le_mul_of_nonneg_left h.2 (by grind : 0 ≤ -z)
    grind

private theorem secant (x y k : Rat) (hx : 0 < x) (hxy : x ≤ y)
    (he : k*(y-x) = x) (i : Nat) :
    i*x^i ≤ k*(y^i-x^i) ∧ k*(y^i-x^i) ≤ i*y^i := by
  induction i with
  | zero => simp; grind
  | succ i ih =>
    have hl := Rat.mul_le_mul_of_nonneg_right ih.1 (Rat.le_of_lt hx)
    have hu := Rat.mul_le_mul_of_nonneg_right ih.2 (Rat.le_of_lt hx)
    have hp := ratPowLe (Rat.le_of_lt hx) hxy i
    have hm := Rat.mul_le_mul_of_nonneg_left hxy (Rat.pow_nonneg (n := i)
      (Rat.le_trans (Rat.le_of_lt hx) hxy))
    have ht := Rat.mul_le_mul_of_nonneg_left hm (Rat.natCast_nonneg (a := i))
    have hq := Rat.mul_le_mul_of_nonneg_right hp (Rat.le_of_lt hx)
    have eq := congrArg (fun z => z*y^i) he
    rw [Rat.natCast_add,Rat.pow_succ,Rat.pow_succ]
    grind

private theorem monomial (j : Int) (hj : j ≠ 0) :
    ∃ V : Rat → Rat, ∀ x y k : Rat, 0 < x → x ≤ y → k*(y-x) = x →
      Within (k*(y^j/j-x^j/j) - x^j) (V y - V x) := by
  let i := j.natAbs
  have hi : 0 < (i:Rat) := Rat.natCast_pos.mpr (Int.natAbs_pos.mpr hj)
  rcases Int.natAbs_eq j with e|e
  · refine ⟨fun x => x^i,fun x y k hx hxy he => ?_⟩
    have hh := secant x y k hx hxy he i
    rw [show j = (i:Int) from e,Rat.zpow_natCast,Rat.zpow_natCast,Rat.intCast_natCast]
    have h₁ : x^i ≤ k*(y^i/i-x^i/i) := Rat.le_of_mul_le_mul_left (by grind) hi
    have h₂ : k*(y^i/i-x^i/i) ≤ y^i := Rat.le_of_mul_le_mul_left (by grind) hi
    unfold Within; grind
  · refine ⟨fun x => -((x^i : Rat)⁻¹),fun x y k hx hxy he => ?_⟩
    have hh := secant x y k hx hxy he i
    rw [show j = -(i:Int) from e,Rat.zpow_neg,Rat.zpow_neg,Rat.zpow_natCast,
      Rat.zpow_natCast,Rat.intCast_neg,Rat.intCast_natCast]
    have hp : 0 < x^i := Rat.pow_pos hx
    have hq : 0 < y^i := Rat.pow_pos (by grind)
    have hpq := Rat.mul_pos (Rat.mul_pos hi hp) hq
    have h₁ : (y^i)⁻¹ ≤ k*((y^i)⁻¹/(-↑i)-(x^i)⁻¹/(-↑i)) :=
      Rat.le_of_mul_le_mul_left (by grind) hpq
    have h₂ : k*((y^i)⁻¹/(-↑i)-(x^i)⁻¹/(-↑i)) ≤ (x^i)⁻¹ :=
      Rat.le_of_mul_le_mul_left (by grind) hpq
    unfold Within; grind

private theorem monSign (m : Nat) (j : Int) :
    ∃ z : Rat, ∀ x : Rat, m*(-x)^j = z*x^j := by
  obtain ⟨i,e|e⟩ : ∃ i : Nat, j = (i:Int) ∨ j = -(i:Int) := ⟨_,Int.natAbs_eq j⟩
  · refine ⟨m*(-1:Rat)^i,fun x => ?_⟩
    have h : (-x)^i = (-1:Rat)^i * x^i := by
      rw [← Lean.Grind.CommSemiring.mul_pow]; congr 1; grind
    rw [e,Rat.zpow_natCast,Rat.zpow_natCast,h]
    grind
  · refine ⟨m*((-1:Rat)^i)⁻¹,fun x => ?_⟩
    have h : (-x)^i = (-1:Rat)^i * x^i := by
      rw [← Lean.Grind.CommSemiring.mul_pow]; congr 1; grind
    rw [e,Rat.zpow_neg,Rat.zpow_neg,Rat.zpow_natCast,Rat.zpow_natCast,h,Rat.inv_mul_rev]
    grind

private theorem integralMon (j : Int) (m v : Nat)
    (hm : 12^(-j).toNat ∣ m) (hv : 0 < v) (hd : v ∣ 12) :
    ∃ z : Int, (m:Rat)*(-(v:Rat))^j = z := by
  obtain ⟨i,e|e⟩ : ∃ i : Nat, j = (i:Int) ∨ j = -(i:Int) := ⟨_,Int.natAbs_eq j⟩
  · refine ⟨(m:Int)*(-(v:Int))^i,?_⟩
    rw [e,Rat.zpow_natCast,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_neg,
      Rat.intCast_natCast,Rat.intCast_natCast]
  · rw [e,Int.neg_neg,Int.toNat_natCast] at hm
    have he : (-(v:Int))^i ∣ (m:Int) := by
      apply Int.dvd_trans _ (Int.natCast_dvd_natCast.mpr hm)
      rw [Int.natCast_pow]
      obtain ⟨q,hq⟩ := Int.neg_dvd.mpr (Int.natCast_dvd_natCast.mpr hd)
      rw [hq,Int.mul_pow]
      exact ⟨_,rfl⟩
    obtain ⟨z,hz⟩ := he
    have he' := congrArg (fun t : Int => (t:Rat)) hz
    simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_neg,Rat.intCast_natCast] at he'
    have hpos : ((-(v:Rat))^i : Rat) ≠ 0 := by
      have hv' := Rat.natCast_pos.mpr hv
      have h₁ := Rat.pow_pos (n := i) hv'
      have heq : (-(v:Rat))^i * (-(v:Rat))^i = ((v:Rat)^i)*((v:Rat)^i) := by
        rw [← Lean.Grind.CommSemiring.mul_pow, ← Lean.Grind.CommSemiring.mul_pow]
        congr 1; grind
      have := Rat.mul_pos h₁ h₁
      grind
    refine ⟨z,?_⟩
    rw [e,Rat.zpow_neg,Rat.zpow_natCast,he']
    grind

private def Model (M C : Nat) (f G V : Rat → Rat) : Prop :=
  (∀ v : Nat, 0 < v → v ∣ 12 → ∃ z : Int, (M:Rat)*G v = z) ∧
  ∀ x y k : Rat, 0 < x → x ≤ y → k*(y-x) = x →
    Within (k*(G y-G x) + C - f x) (V y-V x)

private theorem modelAtom (M m : Nat) (j : Int) (hj : j ≠ 0)
    (hd : j.natAbs ∣ M) (hm : 12^(-j).toNat ∣ m) :
    ∃ G V, Model M 0 (fun x => m*(-x)^j) G V := by
  obtain ⟨V,hV⟩ := monomial j hj
  obtain ⟨z,hz⟩ := monSign m j
  refine ⟨fun x => m*(-x)^j/j,fun x => z.abs*V x,?_,?_⟩
  · intro v hv hdiv
    obtain ⟨b,hb⟩ := integralMon j m v hm hv hdiv
    obtain ⟨a,ha⟩ := Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr hd)
    have hr := congrArg (fun t : Int => (t:Rat)) ha
    rw [Rat.intCast_natCast,Rat.intCast_mul] at hr
    have hn : (j:Rat) ≠ 0 := fun h => hj (Rat.intCast_eq_zero_iff.mp h)
    refine ⟨a*b,?_⟩
    dsimp only
    rw [hb,hr,Rat.intCast_mul]
    grind
  · intro x y k hx hxy he
    have hw := (hV x y k hx hxy he).scale z
    dsimp only
    rw [hz y,hz x]
    unfold Within at *
    grind

private theorem modelSum {M C D : Nat} {f g G H V W : Rat → Rat}
    (ha : Model M C f G V) (hb : Model M D g H W) :
    Model M (C+D) (fun x => f x+g x) (fun x => G x+H x) (fun x => V x+W x) := by
  constructor
  · intro v hv hd
    obtain ⟨a,ea⟩ := ha.1 v hv hd
    obtain ⟨b,eb⟩ := hb.1 v hv hd
    exact ⟨a+b,by rw [Rat.intCast_add]; grind⟩
  · intro x y k hx hxy he
    have ht := (ha.2 x y k hx hxy he).add (hb.2 x y k hx hxy he)
    rw [Rat.natCast_add]
    unfold Within at *
    grind

/-- Collected coefficient in the basis (-x)^j. -/
private def coeff (j : Int) : Terms → Nat
  | [] => 0
  | t::ts => (if t.1 = j then t.2 else 0) + coeff j ts

private theorem coefficientBounds {D : Nat} (p : Terms) (hp : good D p) :
    coeff 0 p ≤ weight p ∧ (hasC p → 0 < coeff 0 p) ∧
      ∀ i : Nat, 12^i ∣ coeff (-(i:Int)) p := by
  induction p with
  | nil => simp [coeff,weight,hasC]
  | cons t p ih =>
    obtain ⟨j,m⟩ := t
    have h : 12^(-j).toNat ∣ m := (hp (j,m) (by simp)).2
    obtain ⟨hu,hc,hd⟩ := ih (fun u h => hp u (by simp [h]))
    refine ⟨?_,?_,?_⟩
    · simp only [coeff,weight]
      split <;> omega
    · rintro ⟨b,hb,h₁⟩
      rcases List.mem_cons.mp hb with he|he
      · cases he
        simp only [coeff,↓reduceIte]
        omega
      · exact Nat.add_pos_right _ (hc ⟨b,he,h₁⟩)
    · intro i
      rw [coeff]
      apply Nat.dvd_add _ (hd i)
      by_cases e : j = -(i:Int)
      · rw [e,Int.neg_neg,Int.toNat_natCast] at h
        simpa only [e,↓reduceIte] using h
      · simp [e]

private theorem modelList (D M : Nat) (hd : ∀ k, 0 < k → k ≤ D → k ∣ M)
    (p : Terms) (hp : good D p) :
    ∃ G V, Model M (coeff 0 p) (fun x => ev x p) G V := by
  induction p with
  | nil =>
    refine ⟨fun _ => 0,fun _ => 0,?_,?_⟩
    · intro v _ _; exact ⟨0,by simp⟩
    · intro x y k _ _ _; simp [ev,coeff,Within]; grind
  | cons t p ih =>
    obtain ⟨j,m⟩ := t
    have hg : j.natAbs ≤ D ∧ 12^(-j).toNat ∣ m := hp (j,m) (by simp)
    obtain ⟨G,V,hM⟩ := ih (fun s hs => hp s (by simp [hs]))
    by_cases hj : j = 0
    · subst j
      have hc : Model M m (fun x => m*(-x)^(0:Int)) (fun _ => 0) (fun _ => 0) := by
        constructor
        · intro v _ _; exact ⟨0,by simp⟩
        · intro x y k _ _ _; simp [Within]; grind
      exact ⟨_,_,modelSum hc hM⟩
    · obtain ⟨A,B,hA⟩ := modelAtom M m j hj (hd _ (Int.natAbs_pos.mpr hj) hg.1) hg.2
      simp only [coeff,hj,↓reduceIte]
      exact ⟨_,_,modelSum hA hM⟩

private theorem modelF (n : Nat) (hd : ∀ k, 0 < k → k ≤ 10*n+1 → k ∣ scaleM n) :
    ∃ C G V, 0 < C ∧ C ≤ mass n ∧ Model (scaleM n) C (F n) G V := by
  obtain ⟨p,hp,h₁,h₂,h₃⟩ := expandF n
  obtain ⟨hc,he,_⟩ := coefficientBounds p hp
  obtain ⟨G,V,h⟩ := modelList _ _ hd p hp
  refine ⟨coeff 0 p,G,V,he h₁,Nat.le_trans hc h₂,h.1,?_⟩
  intro x y k hx hxy hk
  rw [← h₃ x hx]
  exact h.2 x y k hx hxy hk

/- Harmonic differences and potential estimates on one step. -/
private def H : Nat → Rat
  | 0 => 0
  | k+1 => H k + (k:Rat)⁻¹

private theorem telescope (T V : Nat → Rat) (l r : Rat) (a b : Nat) (hab : a ≤ b)
    (h : ∀ k, a ≤ k → k < b →
      l - (V (k+1)-V k) ≤ T (k+1)-T k ∧ T (k+1)-T k ≤ r + (V (k+1)-V k)) :
    (b-a:Rat)*l - (V b-V a) ≤ T b-T a ∧ T b-T a ≤ (b-a:Rat)*r + (V b-V a) := by
  induction b with
  | zero => have he : a = 0 := by omega
            subst a; grind
  | succ b ih =>
    by_cases he : a = b+1
    · subst a; grind
    have := ih (by omega) (fun k hk hk' => h k hk (by omega))
    have := h b (by omega) (by omega)
    rw [Rat.natCast_add]
    grind

private theorem drift (k s m g f c v l r : Rat) (hs : 0 < s) (hk : s ≤ k) (hm : 0 ≤ m)
    (hl : l ≤ 0) (hr : 0 ≤ r) (hf : l ≤ m*f ∧ m*f ≤ r)
    (hv : Within (k*g + c - f) v) :
    l-m*v ≤ s*(m*g+m*c*k⁻¹) ∧ s*(m*g+m*c*k⁻¹) ≤ r+m*v := by
  unfold Within at hv
  have h₁ := Rat.mul_le_mul_of_nonneg_left hv.1 hm
  have h₂ := Rat.mul_le_mul_of_nonneg_left hv.2 hm
  have hp : 0 < k := by grind
  have iden : k*(m*g+m*c*k⁻¹) = m*(k*g+c) := by
    have eq : k*(m*c*k⁻¹) = m*c := by
      rw [Rat.mul_comm k, Rat.mul_assoc, Rat.inv_mul_cancel k (Rat.ne_of_gt hp), Rat.mul_one]
    rw [Rat.mul_add,eq]
    grind
  have hh : l-m*v ≤ k*(m*g+m*c*k⁻¹) ∧ k*(m*g+m*c*k⁻¹) ≤ r+m*v := by rw [iden]; grind
  have h₃ := Rat.mul_nonneg hm (by grind : 0 ≤ v)
  rcases Rat.le_total (a := m*g+m*c*k⁻¹) (b := 0) with h|h
  · have := Rat.mul_le_mul_of_nonneg_right hk (by grind : 0 ≤ -(m*g+m*c*k⁻¹))
    have := Rat.mul_nonneg (Rat.le_of_lt hs) (by grind : 0 ≤ -(m*g+m*c*k⁻¹))
    grind
  · have := Rat.mul_le_mul_of_nonneg_right hk h
    have := Rat.mul_nonneg (Rat.le_of_lt hs) h
    grind

private theorem gridPoint (a s k : Nat) (ha : 1 ≤ a) (hs : 0 < s)
    (hk : a*s ≤ k) (hu : k < (a+1)*s) :
    s ≤ k ∧ (a:Rat) ≤ (k:Rat)/s ∧ (k:Rat)/s ≤ a+1 ∧
    (k:Rat)*(((↑(k+1) : Rat)/s) - (k:Rat)/s) = (k:Rat)/s := by
  have hs' := Rat.natCast_pos.mpr hs
  have h₁ := Rat.natCast_le_natCast.mpr hk
  have h₂ := Rat.natCast_lt_natCast.mpr hu
  rw [Rat.natCast_mul] at h₁
  rw [Rat.natCast_mul,Rat.natCast_add] at h₂
  refine ⟨Nat.le_trans (Nat.le_mul_of_pos_left s ha) hk,?_,?_,?_⟩
  · exact Rat.le_of_mul_le_mul_right (by grind) hs'
  · apply Rat.le_of_mul_le_mul_right _ hs'
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hs')]
    exact Rat.le_of_lt h₂
  · rw [Rat.natCast_add]; grind

private theorem mesh {M C : Nat} {G V f : Rat → Rat} (hm : Model M C f G V)
    (a s : Nat) (ha : 1 ≤ a) (hs : 0 < s) (l r : Rat) (hl : l ≤ 0) (hr : 0 ≤ r)
    (hf : ∀ x : Rat, a ≤ x → x ≤ a+1 → l ≤ M*f x ∧ M*f x ≤ r) :
    (s:Rat)*l - M*(V (a+1)-V a) ≤
      (s:Rat)*(M*C*(H ((a+1)*s)-H (a*s)) + M*(G (a+1)-G a)) ∧
    (s:Rat)*(M*C*(H ((a+1)*s)-H (a*s)) + M*(G (a+1)-G a)) ≤
      (s:Rat)*r + M*(V (a+1)-V a) := by
  let T (k : Nat) := (s:Rat)*(M*C*H k + M*G ((k:Rat)/s))
  let W (k : Nat) := (M:Rat)*V ((k:Rat)/s)
  have hs' := Rat.natCast_pos.mpr hs
  have ha' := Rat.natCast_pos.mpr ha
  have hstep (k : Nat) (hk : a*s ≤ k) (hu : k < (a+1)*s) :
      l - (W (k+1)-W k) ≤ T (k+1)-T k ∧ T (k+1)-T k ≤ r + (W (k+1)-W k) := by
    obtain ⟨hks,hx,hy,he⟩ := gridPoint a s k ha hs hk hu
    have hxy : (k:Rat)/s ≤ (↑(k+1):Rat)/s := by
      rw [Rat.natCast_add]
      exact Rat.le_of_mul_le_mul_right (by grind) hs'
    have hv := hm.2 _ _ _ (by grind : (0:Rat) < (k:Rat)/s) hxy he
    have h := drift _ _ _ _ _ _ _ _ _ hs' (Rat.natCast_le_natCast.mpr hks)
      Rat.natCast_nonneg hl hr (hf _ hx hy) hv
    unfold W T
    rw [H]
    grind
  have h := telescope T W l r (a*s) ((a+1)*s) (Nat.mul_le_mul_right _ (by omega)) hstep
  unfold T W at h
  have hs₀ := Rat.ne_of_gt hs'
  simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat,Rat.mul_div_cancel hs₀] at h
  grind

private theorem fineEnough (a δ : Rat) (hδ : 0 < δ) :
    ∃ N : Nat, 0 < N ∧ ∀ s : Nat, N ≤ s → a ≤ s*δ := by
  refine ⟨(a/δ).ceil.toNat+1,Nat.succ_pos _,fun s hs => ?_⟩
  have hc : (a/δ).ceil ≤ (s:Int) := by omega
  have h := Rat.le_trans Rat.le_ceil (Rat.intCast_le_intCast.mpr hc)
  rw [Rat.intCast_natCast] at h
  have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hδ)
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt hδ)] at this

private def Near (W l r : Rat) (p q : Nat) : Prop :=
  ∃ z : Int, l ≤ W*(H q-H p)+z ∧ W*(H q-H p)+z ≤ r

private theorem slab {M C : Nat} {G V f : Rat → Rat} (hm : Model M C f G V)
    (a : Nat) (ha : 1 ≤ a) (h₁ : a ∣ 12) (h₂ : a+1 ∣ 12)
    (l r δ : Rat) (hl : l ≤ 0) (hr : 0 ≤ r) (hδ : 0 < δ)
    (hf : ∀ x : Rat, a ≤ x → x ≤ a+1 → l ≤ M*f x ∧ M*f x ≤ r) :
    ∃ N : Nat, 0 < N ∧ ∀ s, N ≤ s → Near (M*C:Rat) (l-δ) (r+δ) (a*s) ((a+1)*s) := by
  obtain ⟨N,hN,hn⟩ := fineEnough (M*(V (a+1)-V a)) δ hδ
  obtain ⟨b,hb⟩ := hm.1 _ ha h₁
  obtain ⟨c,hc⟩ := hm.1 (a+1) (Nat.succ_pos _) h₂
  rw [Rat.natCast_add] at hc
  refine ⟨N,hN,fun s hs => ⟨c-b,?_⟩⟩
  have hp := Nat.lt_of_lt_of_le hN hs
  have he := mesh hm a s ha hp l r hl hr hf
  have hv := hn s hs
  have hs' := Rat.natCast_pos.mpr hp
  have hx : (M:Rat)*(G (a+1)-G a) = ((c-b:Int):Rat) := by
    rw [Rat.intCast_sub]
    change (M:Rat)*G ((a:Rat)+1) = c at hc
    grind
  rw [hx] at he
  exact ⟨Rat.le_of_mul_le_mul_left (by grind) hs', Rat.le_of_mul_le_mul_left (by grind) hs'⟩

private def Steps (N : Nat) (W b δ : Rat) :=
  ∀ s : Nat, N ≤ s → ∀ v : Nat, v = 2 ∨ v = 4 → Near W (-b-δ) δ (3*s) (v*s)

private theorem makeSteps {M C n : Nat} {G V : Rat → Rat} (hm : Model M C (F n) G V)
    (he : ∃ k, n = 2*k) (δ : Rat) (hδ : 0 < δ) :
    ∃ N, 0 < N ∧ Steps N (M*C:Rat) ((M:Rat)/sizeR n) δ := by
  let b := (M:Rat)/sizeR n
  have hp : 0 < (sizeR n:Rat) := Rat.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 524288))
  have hb : 0 ≤ b := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hp))
  have hbm : b*(sizeR n:Rat) = M := Rat.div_mul_cancel (Rat.ne_of_gt hp)
  have down : ∀ x : Rat, (2:Nat) ≤ x → x ≤ ((2:Nat):Rat)+1 → 0 ≤ M*F n x ∧ M*F n x ≤ b := by
    intro x hx hy
    obtain ⟨a,c⟩ := (Fbound n he x (by grind) (by grind)).1 (by grind)
    have := Rat.mul_nonneg hb a
    have := Rat.mul_le_mul_of_nonneg_left c hb
    have := congrArg (fun z => z*F n x) hbm
    grind
  have up : ∀ x : Rat, (3:Nat) ≤ x → x ≤ ((3:Nat):Rat)+1 → -b ≤ M*F n x ∧ M*F n x ≤ 0 := by
    intro x hx hy
    obtain ⟨a,c⟩ := (Fbound n he x (by grind) (by grind)).2 (by grind)
    have := Rat.mul_le_mul_of_nonneg_left a hb
    have := Rat.mul_le_mul_of_nonneg_left c hb
    have := congrArg (fun z => z*F n x) hbm
    grind
  obtain ⟨A,hA,ha⟩ := slab hm 2 (by decide) (by decide) (by decide) 0 b δ
    Rat.le_refl hb hδ down
  obtain ⟨B,hB,hb'⟩ := slab hm 3 (by decide) (by decide) (by decide) (-b) 0 δ
    (by grind) Rat.le_refl hδ up
  refine ⟨A+B,by omega,?_⟩
  intro s hs v hv
  rcases hv with hv|hv <;> subst v
  · obtain ⟨z,hz⟩ := ha s (by omega)
    refine ⟨-z,?_⟩
    change -(b:Rat)-δ ≤ _ ∧ _ ≤ δ
    rw [Rat.intCast_neg]
    change 0-δ ≤ (M*C:Rat)*(H (3*s)-H (2*s))+z ∧
      (M*C:Rat)*(H (3*s)-H (2*s))+z ≤ b+δ at hz
    grind
  · simpa only [Rat.zero_add] using hb' s (by omega)

private theorem Near.join {W l r l' r' : Rat} {x y z : Nat}
    (h : Near W l r x y) (g : Near W l' r' y z) :
    Near W (l+l') (r+r') x z := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  exact ⟨a+b,by rw [Rat.intCast_add]; grind⟩

private theorem path {N : Nat} {W b δ : Rat} (h : Steps N W b δ)
    (L O S : Nat) (h₁ : O ≤ L) (h₂ : L ≤ 2*O) (hS : N ≤ S) :
    Near W (O*(-b-δ)) (O*δ) (S*3^O) (S*2^L) := by
  induction O generalizing L S with
  | zero =>
    have : L = 0 := by omega
    subst L
    exact ⟨0,by simp [Rat.add_zero]; grind⟩
  | succ O ih =>
    have hn := Nat.le_trans hS (Nat.le_mul_of_pos_right S (Nat.pow_pos (n := O) (by decide : 0 < 3)))
    rw [Rat.natCast_add, Rat.add_mul, Rat.add_mul, Nat.pow_succ,
      show S*(3^O*3) = 3*(S*3^O) by ac_rfl]
    change Near W (O*(-b-δ)+1*(-b-δ)) (O*δ+1*δ) _ _
    rw [Rat.one_mul,Rat.one_mul,Rat.add_comm ((O:Rat)*_),Rat.add_comm ((O:Rat)*δ)]
    by_cases hl : L ≤ 2*O+1
    · have ht := ih (L-1) (S*2) (by omega) (by omega) (by omega)
      have he : S*2*2^(L-1) = S*2^L := by
        rw [Nat.mul_assoc, Nat.mul_comm 2, ← Nat.pow_succ, show (L-1).succ = L by omega]
      rw [he,show S*2*3^O = 2*(S*3^O) by ac_rfl] at ht
      exact (h _ hn 2 (.inl rfl)).join ht
    · have ht := ih (L-2) (S*4) (by omega) (by omega) (by omega)
      have he : S*4*2^(L-2) = S*2^L := by
        rw [Nat.mul_assoc, Nat.mul_comm 4, show 4 = 2^2 by decide, ← Nat.pow_add,
          Nat.sub_add_cancel (by omega)]
      rw [he,show S*4*3^O = 4*(S*3^O) by ac_rfl] at ht
      exact (h _ hn 4 (.inr rfl)).join ht

private theorem harmonic (N Q P : Nat) (hn : 0 < N) (hq : 0 < Q) (h : Q < P) :
    1 ≤ (P:Rat)*(H (N*P)-H (N*Q)) ∧ (Q:Rat)*(H (N*P)-H (N*Q)) ≤ (P:Rat)-Q := by
  have h₁ := Rat.natCast_pos.mpr hn
  have h₂ := Rat.natCast_pos.mpr hq
  have h₃ := Rat.natCast_lt_natCast.mpr h
  have ht : (Q:Rat)+1 ≤ P := by
    have := Rat.natCast_le_natCast.mpr (show Q+1 ≤ P from h)
    rw [Rat.natCast_add] at this; exact this
  have ha := Rat.natCast_pos.mpr (Nat.mul_pos hn hq)
  have hb := Rat.natCast_pos.mpr (Nat.mul_pos hn (Nat.lt_trans hq h))
  have aux (x y : Rat) (hx : 0 < x) (hy : x ≤ y) : y⁻¹ ≤ x⁻¹ := by
    have hxy := Rat.mul_pos hx (by grind : 0 < y)
    exact Rat.le_of_mul_le_mul_right (by grind) hxy
  have he := telescope H (fun _ => 0) ((↑(N*P):Rat)⁻¹) ((↑(N*Q):Rat)⁻¹)
    (N*Q) (N*P) (Nat.mul_le_mul_left _ (Nat.le_of_lt h)) (by
      intro k hk hkp
      have hk' := Rat.natCast_le_natCast.mpr hk
      have hl := aux _ _ (by grind : (0:Rat) < k)
        (Rat.natCast_le_natCast.mpr (Nat.le_of_lt hkp))
      have hu := aux _ _ ha hk'
      rw [H]
      grind)
  have hl := Rat.mul_le_mul_of_nonneg_left he.1 (Rat.le_of_lt hb)
  have hu := Rat.mul_le_mul_of_nonneg_left he.2 (Rat.le_of_lt ha)
  have hlow : ((↑(N*P):Rat)-(↑(N*Q):Rat)) ≤ (↑(N*P):Rat)*(H (N*P)-H (N*Q)) := by grind
  have hupp : (↑(N*Q):Rat)*(H (N*P)-H (N*Q)) ≤ ((↑(N*P):Rat)-(↑(N*Q):Rat)) := by grind
  rw [Rat.natCast_mul,Rat.natCast_mul] at hlow hupp
  have hres : (P:Rat)-Q ≤ (P:Rat)*(H (N*P)-H (N*Q)) :=
    Rat.le_of_mul_le_mul_left (by grind) h₁
  exact ⟨by grind, Rat.le_of_mul_le_mul_left (by grind) h₁⟩

private theorem noInteger (P Q A W b δ O K : Rat) (z : Int)
    (hp : 1 ≤ P) (hq : 0 < Q) (ha : 2 ≤ A) (hw : 1 ≤ W) (hW : 8*W ≤ A)
    (hb : 2*O*b ≤ 1) (hδ : 4*P*(O*δ) = 1)
    (hf : A*(P-Q) < P) (hk : 1 ≤ P*K ∧ Q*K ≤ P-Q)
    (hz : O*(-b-δ) ≤ W*K+z ∧ W*K+z ≤ O*δ) : False := by
  have h₁ : 0 < P := by grind
  have h₂ : 0 < K := by
    apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt h₁)
    grind
  have h₃ := Rat.mul_le_mul_of_nonneg_right hw (Rat.le_of_lt h₂)
  have h₄ := Rat.mul_le_mul_of_nonneg_left h₃ (Rat.le_of_lt h₁)
  have h₅ : 0 ≤ P-Q := by
    have := Rat.mul_pos hq h₂
    grind
  have h₆ := Rat.mul_le_mul_of_nonneg_right ha h₅
  have h₇ := Rat.mul_le_mul_of_nonneg_left hk.2 (by grind : 0 ≤ A)
  have h₈ := Rat.mul_le_mul_of_nonneg_right hW (Rat.mul_nonneg (Rat.le_of_lt hq) (Rat.le_of_lt h₂))
  have h₉ : 4*W*K < 1 := Rat.lt_of_mul_lt_mul_left (by grind) (Rat.le_of_lt hq)
  have h₁₀ : 4*(O*δ) ≤ 1 := Rat.le_of_mul_le_mul_left (by grind) h₁
  by_cases e : 0 ≤ z
  · have hz₀ := Rat.intCast_nonneg.mpr e
    have := Rat.mul_le_mul_of_nonneg_left (by grind : W*K ≤ O*δ) (Rat.le_of_lt h₁)
    grind
  · have := Rat.intCast_le_intCast.mpr (show z ≤ -1 by omega)
    rw [Rat.intCast_neg, Rat.intCast_one] at this
    grind

private theorem largeGap (L O a n : Nat) (ho : 0 < O) (h : 3^O < 2^L)
    (hs : 5*L < 8*O) (hn : 36 ≤ n) (hp : ∃ j, n = 6^j) (he : ∃ k, n = 2*k)
    (ha : 52*n+5 ≤ a) (hh : 2*O*(10*n+1) ≤ 2^n) : 2^L ≤ 2^a*(2^L-3^O) := by
  obtain ⟨hm,hd,hb,hw⟩ := scaleFacts n O a hn hp ha hh
  obtain ⟨C,G,V,hC,hc,Hm⟩ := modelF n hd
  let P := 2^L
  let Q := 3^O
  let A := 2^a
  have hP : 0 < P := Nat.pow_pos (by decide)
  have hQ : 0 < Q := Nat.pow_pos (by decide)
  have hp' := Rat.natCast_pos.mpr hP
  have ho' := Rat.natCast_pos.mpr ho
  let δ : Rat := (4*P*O:Rat)⁻¹
  have hpos : 0 < (4*P*O:Rat) := Rat.mul_pos (Rat.mul_pos (by decide) hp') ho'
  have hδ : 4*(P:Rat)*(O*δ) = 1 := by
    rw [← Rat.mul_assoc]; exact Rat.mul_inv_cancel _ (Rat.ne_of_gt hpos)
  obtain ⟨N,hN,Hs⟩ := makeSteps Hm he δ (Rat.inv_pos.mpr hpos)
  have hL : O ≤ L := by
    have ht := Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (by decide : 2 ≤ 3) O) h
    exact Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ht)
  obtain ⟨z,hz⟩ := path Hs L O N hL (by omega) (Nat.le_refl _)
  have hK := harmonic N Q P hN hQ h
  apply Nat.le_of_not_lt
  intro hf
  have hf' := Rat.natCast_lt_natCast.mpr (show A*(P-Q) < P from hf)
  rw [Rat.natCast_mul] at hf'
  have hsub : (↑(P-Q):Rat) = (P:Rat)-Q := by
    have h' := congrArg (fun t : Nat => (t:Rat)) (Nat.sub_add_cancel (Nat.le_of_lt
      (show Q < P from h)))
    rw [Rat.natCast_add] at h'
    grind
  rw [hsub] at hf'
  have hw' := Rat.natCast_le_natCast.mpr
    (Nat.le_trans (Nat.mul_le_mul_left (8*scaleM n) hc) hw)
  rw [Rat.natCast_mul,Rat.natCast_mul] at hw'
  have hw₀ := Rat.natCast_le_natCast.mpr (show 1 ≤ scaleM n*C from Nat.mul_pos hm hC)
  rw [Rat.natCast_mul] at hw₀
  have hb' := Rat.natCast_le_natCast.mpr hb
  rw [Rat.natCast_mul,Rat.natCast_mul] at hb'
  have hs' : 0 < (sizeR n:Rat) := Rat.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 524288))
  have scale : 2*(O:Rat)*((scaleM n:Rat)/sizeR n) ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ hs'
    rw [Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hs'),Rat.one_mul]
    exact hb'
  have hA : 2 ≤ A := Nat.pow_le_pow_right (i := 1) (by decide : 0 < 2) (by omega)
  exact noInteger P Q A ((scaleM n:Rat)*C) _ δ O _ z
    (Rat.natCast_le_natCast.mpr (show 1 ≤ P from hP)) (Rat.natCast_pos.mpr hQ)
    (Rat.natCast_le_natCast.mpr hA) hw₀ (by change 8*((scaleM n:Rat)*C) ≤ (2^a:Nat); grind)
    scale hδ hf' hK hz

/- Multiply two rational comparisons without introducing division. -/
private theorem cross {a b c d x y : Nat} (hx : 0 < x) (hy : 0 < y)
    (h : a*x ≤ b*y) (g : c*y ≤ d*x) : a*c ≤ b*d := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hx hy)
  calc
    _ = (a*x)*(c*y) := by ac_rfl
    _ ≤ (b*y)*(d*x) := Nat.mul_le_mul h g
    _ = _ := by ac_rfl

/- For short words retain the whole q-th power of (t-1)/t. -/
private theorem shortGap {L O t b k : Nat}
    (ho : O ≤ b) (hk : 84*O+k ≤ L*53)
    (hc : 479*t^53 < 2^k*(479-b)*(t-1)^53) :
    2^L ≤ t*(2^L-3^O) := by
  apply Nat.le_of_not_lt
  intro hf
  rw [Nat.mul_sub] at hf
  have h₁ : (t-1)*2^L ≤ t*3^O := by rw [Nat.sub_mul,Nat.one_mul]; omega
  have h₂ := Nat.pow_le_pow_left h₁ 53
  rw [Nat.mul_pow,Nat.mul_pow] at h₂
  have hu := bern (3^53) (2^84) 479 (by decide) (by decide) O
  have h₃ : (479-b)*(3^O)^53 ≤ 479*(2^84)^O := by
    rw [← Nat.pow_mul, Nat.mul_comm O 53, Nat.pow_mul, Nat.sub_mul]
    have := Nat.mul_le_mul_right ((3^53)^O) ho
    omega
  have h₄ : 2^k*(2^84)^O ≤ (2^L)^53 := by
    rw [Nat.mul_comm, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) hk
  have h₅ : 2^k*(479-b)*(3^O)^53 ≤ 479*(2^L)^53 := by
    rw [Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ h₃)
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ h₄
  exact Nat.not_le_of_gt hc (cross (Nat.pow_pos (Nat.pow_pos (by decide)))
    (Nat.pow_pos (Nat.pow_pos (by decide))) h₅ h₂)

private theorem gap48 {L O : Nat} (h : 3^O < 2^L) (ho : O ≤ 40) :
    2^L ≤ 48*(2^L-3^O) := by
  have hs := separate h (by decide : 0 < 53) (by decide : 2^84 < 3^53)
  have hk : 84*O+2 ≤ L*53 := by
    by_cases e : 41*L ≤ 65*O <;> omega
  exact shortGap ho hk (by decide)

private theorem gap112 {L O : Nat} (h : 3^O < 2^L) (ho : O ≤ 90) :
    2^L ≤ 112*(2^L-3^O) := by
  exact shortGap (k := 1) ho (separate h (by decide) (by decide)) (by decide)

/- The Bernoulli bound on a block can be repeated, then restricted to
   any shorter prefix by cancelling the unused factors. -/
private theorem grouped (x y u b j O : Nat) (hx : 0 < x) (hy : y ≤ x)
    (hu : u*x ≤ u*y+x) (ho : O ≤ b*j) :
    (u-b)^j*x^O ≤ u^j*y^O := by
  have h := bern x y u hy hu b
  have h' : (u-b)*x^b ≤ u*y^b := by rw [Nat.sub_mul]; omega
  have hp := Nat.pow_le_pow_left h' j
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at hp
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le ho
  rw [hr,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc] at hp
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := r) hx)
  exact Nat.le_trans hp (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy r))

private theorem middleGap {L O p q u t b j : Nat} (h : 3^O < 2^L)
    (hq : 0 < q) (hp : 2^p < 3^q) (hu : u*3^q ≤ u*2^p + 3^q)
    (ho : O ≤ b*j) (hc : u^j*t < 2*(u-b)^j*(t-q)) :
    2^L ≤ t*(2^L-3^O) := by
  apply Nat.le_of_not_lt
  intro hf
  rw [Nat.mul_sub] at hf
  have h₁ := bern (2^L) (3^O) t (Nat.le_of_lt h) (by omega) q
  have h₂ : (t-q)*(2^L)^q ≤ t*(3^O)^q := by rw [Nat.sub_mul]; omega
  have h₃ := grouped (3^q) (2^p) u b j O (Nat.pow_pos (by decide)) (Nat.le_of_lt hp) hu ho
  rw [← Nat.pow_mul,Nat.mul_comm q O,Nat.pow_mul] at h₃
  have h₄ : 2*(2^p)^O ≤ (2^L)^q := by
    rw [Nat.mul_comm, ← Nat.pow_mul, ← Nat.pow_succ, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (separate h hq hp)
  have h₅ : 2*(u-b)^j*(3^O)^q ≤ u^j*(2^L)^q := by
    rw [Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ h₃)
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ h₄
  exact Nat.not_le_of_gt hc (cross (Nat.pow_pos (Nat.pow_pos (by decide)))
    (Nat.pow_pos (Nat.pow_pos (by decide))) h₅ h₂)

theorem third_power_gap : ∀ L O s : Nat, 91 ≤ O → 3^O < 2^L →
    5*L < 8*O → 2*O < 5*s → 2^L ≤ 2^(s/3) * (2^L - 3^O) := by
  intro L O s ho h hs he
  by_cases cap : O < 15000
  · have e₁ := splitPower 3 133 5 665 (by decide)
    have e₂ := splitPowerAdd 2 175 6 1054 4 (by decide)
    have hp : 2^1054 < 3^665 := by rw [e₁,e₂]; decide
    have hu : 22900*3^665 ≤ 22900*2^1054 + 3^665 := by rw [e₁,e₂]; decide
    by_cases small : O ≤ 5000
    · apply Nat.le_trans (middleGap (p := 1054) (q := 665) (u := 22900) (t := 2^12) (b := 5000) (j := 1)
        h (by decide) hp hu (Nat.le_trans small (by decide)) (by decide))
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    · apply Nat.le_trans (middleGap (p := 1054) (q := 665) (u := 22900) (t := 2^16) (b := 1500) (j := 10)
        h (by decide) hp hu (by omega) (by decide))
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨n,hn,hp,hev,ha,hh⟩ := chooseDegree O (s/3) 36 (by omega) (by decide)
    ⟨2,by decide⟩ ⟨18,by decide⟩ (by omega)
  exact largeGap L O (s/3) n (by omega) h hs hn hp hev ha hh

/- Concatenation and the exact integer walk carried by a closing word. -/
private theorem qPow (w : Word) : threes w = 3^ones w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [threes,ones,ih,Nat.pow_add]; cases a <;> simp

private theorem qPos (w : Word) : 0 < threes w := by
  rw [qPow]; exact Nat.pow_pos (by decide)

private theorem pCons (a : Bool) (w : Word) : twos (a::w) = 2*twos w := by
  simp [twos,Nat.pow_succ,Nat.mul_comm]

private theorem catP (u v : Word) : twos (u++v) = twos u*twos v := by
  simp [twos,Nat.pow_add]

private theorem catO (u v : Word) : ones (u++v) = ones u+ones v := by
  induction u <;> simp_all [ones,Nat.add_assoc]

private theorem catQ (u v : Word) : threes (u++v) = threes u*threes v := by
  rw [qPow,catO,Nat.pow_add,qPow,qPow]

private theorem catB (u v : Word) : B (u++v) = threes v*B u + twos u*B v := by
  induction u with
  | nil => simp [B,twos]
  | cons b u ih =>
    rw [List.cons_append,B,B,pCons,ih,catQ]
    cases b <;> simp <;> grind

private theorem positiveB (w : Word) (h : 0 < ones w) : 0 < B w := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    cases a with
    | false => simp [ones] at h; simpa [B] using Nat.mul_pos (by decide : 0 < 2) (ih h)
    | true => exact Nat.add_pos_left (qPos w) _

private def Walk (w : Word) (x z : Nat) := twos w*z = threes w*x+B w

private theorem firstStep {w : Word} {x z : Nat} {b : Bool} (h : Walk (b::w) x z) :
    ∃ y, 2*y = (if b then 3*x+1 else x) ∧ Walk w y z := by
  have e : 2*(twos w*z) = threes w*(if b then 3*x+1 else x) + 2*B w := by
    unfold Walk at h
    rw [pCons,threes,B] at h
    cases b <;> simp_all <;> grind
  have co : Nat.Coprime 2 (threes w) := by
    rw [qPow]; exact Nat.Coprime.pow_right _ (by decide)
  have hd : 2 ∣ threes w*(if b then 3*x+1 else x) :=
    (Nat.dvd_add_left (Nat.dvd_mul_right 2 (B w))).mp (by rw [← e]; exact Nat.dvd_mul_right _ _)
  obtain ⟨y,hy⟩ := co.dvd_of_dvd_mul_left hd
  refine ⟨y,hy.symm,?_⟩
  unfold Walk
  rw [hy] at e
  grind

private theorem walkSplit (u v : Word) (x z : Nat) (h : Walk (u++v) x z) :
    ∃ y, Walk u x y ∧ Walk v y z := by
  induction u generalizing x with
  | nil => exact ⟨x,by simp [Walk,twos,threes,B],h⟩
  | cons b u ih =>
    obtain ⟨t,ht,he⟩ := firstStep (w := u++v) (b := b) h
    obtain ⟨y,hy,hv⟩ := ih t he
    refine ⟨y,?_,hv⟩
    unfold Walk at hy ⊢
    rw [pCons,threes,B]
    have eq := congrArg (fun z => threes u*z) ht
    cases b <;> simp_all <;> grind

private theorem walkJoin {u v : Word} {x y z : Nat} (hu : Walk u x y) (hv : Walk v y z) :
    Walk (u++v) x z := by
  unfold Walk at *
  rw [catP,catQ,catB,Nat.mul_assoc,hv,Nat.mul_add,
    ← Nat.mul_assoc, Nat.mul_comm (twos u) (threes v), Nat.mul_assoc,hu]
  grind

private theorem cutsOfNoWalk (w : Word) (ho : 0 < ones w)
    (h : ∀ x, Walk w x x → False) : Cuts w := by
  intro u v e hd
  have hv : 0 < ones (v++u) := by rw [catO,Nat.add_comm,← catO,← e]; exact ho
  obtain ⟨x,hx⟩ := hd
  have hl : threes (v++u) < twos (v++u) := by
    have := positiveB _ hv
    by_cases hh : twos (v++u) ≤ threes (v++u)
    · rw [Nat.sub_eq_zero_of_le hh,Nat.zero_mul] at hx; omega
    omega
  have hw : Walk (v++u) x x := by
    unfold Walk
    rw [hx,Nat.sub_mul]
    have := Nat.mul_le_mul_right x (Nat.le_of_lt hl)
    omega
  obtain ⟨y,h₁,h₂⟩ := walkSplit v u x x hw
  apply h y
  rw [e]; exact walkJoin h₂ h₁

private theorem zeroTile (g : Nat) :
    ones (List.replicate g false) = 0 ∧ B (List.replicate g false) = 0 := by
  induction g <;> simp_all [List.replicate_succ,ones,B]

private theorem tileFacts (g : Nat) (h : 1 ≤ g) :
    2*ones (tile g) ≤ (tile g).length ∧ threes (tile g)+B (tile g) ≤ twos (tile g) := by
  obtain ⟨a,b⟩ := zeroTile g
  have he : 2^2 ≤ 2^(g+1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [qPow,tile,ones,B,qPow,twos,List.length_cons,List.length_replicate,a,b]
  simp; exact ⟨by omega,he⟩

private theorem gapsFacts (gs : List Nat) (hg : ∀ g ∈ gs, 1 ≤ g) :
    2*ones (gapsWord gs) ≤ (gapsWord gs).length ∧
    threes (gapsWord gs)+B (gapsWord gs) ≤ twos (gapsWord gs) := by
  induction gs with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons g gs ih =>
    obtain ⟨a,b⟩ := ih (fun i hi => hg i (by simp [hi]))
    obtain ⟨c,d⟩ := tileFacts g (hg g (by simp))
    change 2*ones (tile g ++ gapsWord gs) ≤ (tile g ++ gapsWord gs).length ∧
      threes (tile g ++ gapsWord gs)+B (tile g ++ gapsWord gs) ≤ twos (tile g ++ gapsWord gs)
    rw [catO,List.length_append,catQ,catB,catP]
    have h₁ := Nat.mul_le_mul_left (twos (tile g)) b
    have h₂ := Nat.mul_le_mul_left (threes (gapsWord gs)) d
    exact ⟨by omega,by grind⟩

private theorem runFacts (a : Nat) : (repWord [true] a).length = a ∧
    ones (repWord [true] a) = a ∧ B (repWord [true] a) + 2^a = 3^a := by
  induction a with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ a ih =>
    obtain ⟨hl,ho,hb⟩ := ih
    change (true :: repWord [true] a).length = _ ∧ ones (true :: repWord [true] a) = _ ∧
      B (true :: repWord [true] a) + _ = _
    rw [ones,B,qPow,ho,Nat.pow_succ 2,Nat.pow_succ 3,List.length_cons,hl]
    refine ⟨rfl, Nat.add_comm 1 a, ?_⟩
    change 3^a + 2*B (repWord [true] a) + 2^a*2 = 3^a*3
    omega

private theorem runStart (a : Nat) (v : Word) (x z : Nat)
    (h : Walk (repWord [true] a ++ true::v) x z) : 2*2^a ≤ x+1 := by
  obtain ⟨y,h₁,h₂⟩ := walkSplit (repWord [true] a) (true::v) x z h
  obtain ⟨t,ht,_⟩ := firstStep h₂
  change 2*t = 3*y+1 at ht
  obtain ⟨hl,ho,hb⟩ := runFacts a
  unfold Walk twos at h₁
  rw [hl,qPow,ho] at h₁
  have he : 2^a*(y+1) = 3^a*(x+1) := by grind
  have hd : 2*2^a ∣ 3^a*(x+1) := by
    rw [← he]
    obtain ⟨u,hu⟩ : 2 ∣ y+1 := Nat.dvd_of_mod_eq_zero (by omega)
    exact ⟨u,by rw [hu]; ac_rfl⟩
  have hc : Nat.Coprime (2*2^a) (3^a) := by
    rw [Nat.mul_comm,← Nat.pow_succ]
    exact Nat.Coprime.pow _ _ (by decide)
  exact Nat.le_of_dvd (Nat.succ_pos _) (hc.dvd_of_dvd_mul_left hd)

private theorem gapBounds (gs : List Nat) (hg : ∀ g ∈ gs, 1 ≤ g) :
    gapHalf (gapsWord gs) + threes (gapsWord gs) ≤ twos (gapsWord gs) := by
  have := (gapsFacts gs hg).2
  unfold gapHalf
  omega

private theorem gapEq (gs : List Nat) (hu : gs ≠ []) (hg : ∀ g ∈ gs, 1 ≤ g) :
    twos (gapsWord gs) + B (gapsWord gs) =
      threes (gapsWord gs) + 2*gapHalf (gapsWord gs) := by
  have h := (gapsFacts gs hg).2
  obtain ⟨v,hv⟩ : ∃ v, gapsWord gs = true::v := by
    cases gs with
    | nil => contradiction
    | cons g gs => exact ⟨List.replicate g false ++ gapsWord gs,rfl⟩
  unfold gapHalf
  rw [hv,pCons,B,threes] at h ⊢
  simp only [↓reduceIte] at h ⊢
  omega

private theorem blockP (a : Nat) (gs : List Nat) :
    twos (block a gs) = 2^a*twos (gapsWord gs) := by
  rw [block,catP,twos,(runFacts a).1]

private theorem blockQ (a : Nat) (gs : List Nat) :
    threes (block a gs) = 3^a*threes (gapsWord gs) := by
  rw [block,catQ,qPow,(runFacts a).2.1]

private theorem blockShift (a : Nat) (gs : List Nat) (hu : gs ≠ [])
    (hg : ∀ g ∈ gs, 1 ≤ g) :
    twos (block a gs) + B (block a gs) =
      threes (block a gs) + 2*2^a*gapHalf (gapsWord gs) := by
  have h := congrArg (fun z => 2^a*z) (gapEq gs hu hg)
  have e := congrArg (fun z => threes (gapsWord gs)*z) (runFacts a).2.2
  have p : twos (repWord [true] a) = 2^a := by rw [twos,(runFacts a).1]
  rw [blockP,blockQ,block,catB,p]
  grind

private theorem factors (a b : Nat) (gs hs : List Nat)
    (hd : 0 < D a b gs hs) :
    D a b gs hs + (3^a*threes (gapsWord gs))*(3^b*threes (gapsWord hs)) =
      2^a*2^b*(twos (gapsWord gs)*twos (gapsWord hs)) := by
  have h : D a b gs hs + threes (twoRun a b gs hs) = P a b gs hs := by
    unfold D at *; omega
  rw [P,twoRun,catP,catQ,blockP,blockP,blockQ,blockQ] at h
  rw [h]; ac_rfl

/- The two projected numerators act as homogeneous coordinates. -/
private theorem recurrence (A C t v α β h j d : Nat)
    (he : d + α*β = A*C*(t*v)) :
    C*t*(α*j+A*v*h) = α*(β*h+C*t*j) + h*d := by
  have := congrArg (fun z => h*z) he
  grind

private theorem absorbError {s d C t h M α N : Nat}
    (hs : 1 ≤ s) (hm : s*d ≤ C*M) (ht : h ≤ t)
    (he : C*t*M = α*N + h*d) : (s-1)*(C*t)*M ≤ s*α*N := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hs
  subst s
  have h₁ := Nat.mul_le_mul ht hm
  have h₂ := congrArg (fun z => (1+r)*z) he
  rw [show 1+r-1 = r by omega]
  grind

private theorem coupledProduct (r s p q d : Nat) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hp : 0 < p) (he : d+q = p) (hm : (s-1)*(r-1)*p ≤ s*r*q) :
    r*s*d < (r+s)*p := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hs
  subst r s
  rw [show 1+j-1 = j by omega,show 1+i-1 = i by omega] at hm
  have := congrArg (fun z => (1+j)*(1+i)*z) he
  grind

/- Write N and M for the two numerators. Lower bounds r*d ≤ A*N and
   s*d ≤ C*M absorb the additive terms of the two recurrences. Their
   product gives (s-1)(r-1)P ≤ srQ, so rsD < (r+s)P. -/
private theorem pairEstimate (A C t v α β h j d r s : Nat)
    (he : d + α*β = A*C*(t*v)) (hd : 0 < d)
    (ht : h ≤ t) (hv : j ≤ v) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hn : r*d ≤ A*(β*h+C*t*j)) (hm : s*d ≤ C*(α*j+A*v*h)) :
    r*s*d < (r+s)*(A*C*(t*v)) := by
  have hn' : 0 < β*h+C*t*j := Nat.pos_of_mul_pos_left
    (Nat.lt_of_lt_of_le (Nat.mul_pos hr hd) hn)
  have hm' : 0 < α*j+A*v*h := Nat.pos_of_mul_pos_left
    (Nat.lt_of_lt_of_le (Nat.mul_pos hs hd) hm)
  have e₁ := recurrence A C t v α β h j d he
  have e₂ := recurrence C A v t β α j h d (by rw [Nat.mul_comm β,he]; ac_rfl)
  have hc := cross hm' hn' (absorbError hs hm ht e₁) (absorbError hr hn hv e₂)
  apply coupledProduct r s _ _ d hr hs (by omega) he
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : (s-1)*(r-1)*(A*C*(t*v)) =
    (s-1)*(C*t)*((r-1)*(A*v)))) (Nat.le_trans hc (Nat.le_of_eq (by ac_rfl)))

private theorem pairFloors (a b : Nat) (gs hs : List Nat) (r s : Nat)
    (hg : ∀ g ∈ gs, 1 ≤ g) (hh : ∀ g ∈ hs, 1 ≤ g)
    (hd : 0 < D a b gs hs) (hr : 1 ≤ r) (hs' : 1 ≤ s)
    (hn : r*D a b gs hs ≤ 2^a*numerator b (gapsWord gs) (gapsWord hs))
    (hm : s*D a b gs hs ≤ 2^b*numerator a (gapsWord hs) (gapsWord gs)) :
    r*s*D a b gs hs < (r+s)*P a b gs hs := by
  have ht := gapBounds gs hg
  have hv := gapBounds hs hh
  have h := pairEstimate _ _ _ _ _ _ (gapHalf (gapsWord gs)) (gapHalf (gapsWord hs))
    _ _ _ (factors a b gs hs hd) hd (by omega) (by omega) hr hs' hn hm
  rw [P,twoRun,catP,blockP,blockP]
  exact Nat.lt_of_lt_of_eq h (by ac_rfl)

private theorem directEstimate (C E t v g h j : Nat)
    (he : C ≤ E) (hE : 0 < E) (hg : 0 < g) (ht : h < t) (hv : j+g ≤ v) :
    E*g*h + C*t*j < E*(t*v) := by
  have h₁ := Nat.mul_lt_mul_of_pos_left ht (Nat.mul_pos hE hg)
  have h₂ := Nat.mul_le_mul_right j (Nat.mul_le_mul_right t he)
  have h₃ := Nat.mul_le_mul_left (E*t) hv
  grind

private theorem thirdFactor (a b : Nat) (hab : b ≤ a) :
    2^((a+b)/3) * min (2^a+2^b) (3^b) ≤ 2^(a+b) := by
  by_cases h : (a+b)/3 < b
  · have e := Nat.pow_le_pow_right (by decide : 0 < 2) hab
    have e' : min (2^a+2^b) (3^b) ≤ 2^(a+1) := by
      rw [Nat.pow_succ]; omega
    apply Nat.le_trans (Nat.mul_le_mul_left _ e')
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have e : min (2^a+2^b) (3^b) ≤ 2^(2*b) := by
      rw [Nat.pow_mul]
      exact Nat.le_trans (Nat.min_le_right _ _) (Nat.pow_le_pow_left (by decide) b)
    apply Nat.le_trans (Nat.mul_le_mul_left _ e)
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem factor112 (a b : Nat) (hab : b ≤ a) (hs : 17 ≤ a+b) :
    112 * min (2^a+2^b) (3^b) ≤ 2^(a+b) := by
  by_cases hb : b ≤ 6
  · have h := Nat.pow_le_pow_right (by decide : 0 < 3) hb
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) hs
    omega
  rw [Nat.pow_add]
  by_cases e : b = 7
  · subst b
    have h : 2^10 ≤ 2^a := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h : 256 ≤ 2^b := Nat.pow_le_pow_right (i := 8) (by decide : 0 < 2) (by omega)
  have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) hab
  have h₂ := Nat.mul_le_mul_left (2^a) h
  omega

private theorem applyFactor {k m t d p : Nat} (hk : 0 < k)
    (h : t*d < m*p) (he : k*m ≤ t) : k*d < p := by
  apply Nat.lt_of_mul_lt_mul_left (a := t)
  rw [Nat.mul_left_comm]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h hk)
    (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ he)

theorem two_run_coupling (a b : Nat) (gs hs : List Nat)
    (hab : b ≤ a) (hb : 1 ≤ b) (hu : gs ≠ []) (hv : hs ≠ [])
    (hg : ∀ g ∈ gs, 1 ≤ g) (hh : ∀ g ∈ hs, 1 ≤ g)
    (hd : 0 < D a b gs hs)
    (hna : D a b gs hs ≤ numerator b (gapsWord gs) (gapsWord hs))
    (hnb : D a b gs hs ≤ numerator a (gapsWord hs) (gapsWord gs)) :
    2^(a+b) * D a b gs hs < min (2^a + 2^b) (3^b) * P a b gs hs ∧
    2^((a+b)/3) * D a b gs hs < P a b gs hs ∧
    (17 ≤ a+b → 112 * D a b gs hs < P a b gs hs) := by
  -- These hypotheses specify the two-run grammar. The inequalities
  -- themselves also hold for empty gaps and a zero smaller run.
  clear hb hu hv
  have h₁ := pairFloors a b gs hs (2^a) (2^b) hg hh hd
    (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    (Nat.mul_le_mul_left _ hna) (Nat.mul_le_mul_left _ hnb)
  rw [← Nat.pow_add] at h₁
  have ht : gapHalf (gapsWord gs) < twos (gapsWord gs) := by
    have := gapBounds gs hg
    have := qPos (gapsWord gs)
    omega
  have hn : numerator b (gapsWord gs) (gapsWord hs) <
      3^b*(twos (gapsWord gs)*twos (gapsWord hs)) :=
    directEstimate _ _ _ _ _ _ _ (Nat.pow_le_pow_left (by decide) b)
      (Nat.pow_pos (by decide)) (qPos _) ht (gapBounds hs hh)
  have h₂ : 2^(a+b)*D a b gs hs < 3^b*P a b gs hs := by
    apply Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt hna hn)
      (Nat.pow_pos (n := a+b) (by decide : 0 < 2)))
    rw [P,twoRun,catP,blockP,blockP,Nat.pow_add]
    ac_rfl
  have h : 2^(a+b)*D a b gs hs < min (2^a+2^b) (3^b)*P a b gs hs := by
    rcases Nat.le_total (2^a+2^b) (3^b) with e|e
    · rw [Nat.min_eq_left e]; exact h₁
    · rw [Nat.min_eq_right e]; exact h₂
  exact ⟨h,applyFactor (Nat.pow_pos (by decide)) h (thirdFactor a b hab),
    fun hs' => applyFactor (by decide) h (factor112 a b hab hs')⟩

/- A finite descent certificate for the minimum. Only a first drop is
   required. Strong induction passes that drop along the closing walk. -/
private def step (x : Nat) := if x % 2 = 0 then x/2 else (3*x+1)/2

private def drops (m x : Nat) : Nat → Bool
  | 0 => decide (x < m)
  | n+1 => if x < m then true else drops m (step x) n

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem descent : ∀ i : Fin 188, drops (i.val+3) (i.val+3) 59 = true := by
  decide

private def Back (z x : Nat) := ∃ u, Walk u x z

private theorem smallEnd (w : Word) (x z : Nat) (h : Walk w x z) (hx : x ≤ 2) :
    z ≤ 2 := by
  induction w generalizing x with
  | nil => simp [Walk,twos,threes,B] at h; omega
  | cons b w ih =>
    obtain ⟨y,hy,hw⟩ := firstStep h
    apply ih y hw
    cases b <;> simp at hy <;> omega

private theorem advance {w : Word} {z : Nat} (hw : 0 < ones w) (hz : Walk w z z)
    (x : Nat) (h : Back z x) : Back z (step x) := by
  obtain ⟨u,hu⟩ := h
  have hh := walkJoin hu hz
  cases e : u++w with
  | nil =>
    have := catO u w
    rw [e,ones] at this
    omega
  | cons b v =>
    rw [e] at hh
    obtain ⟨y,hy,hv⟩ := firstStep hh
    have he : step x = y := by
      unfold step
      cases b <;> simp at hy <;> split <;> omega
    exact ⟨v,he.symm ▸ hv⟩

private theorem followDrop {z : Nat} (hs : ∀ x, Back z x → Back z (step x))
    (m x n : Nat) (hx : Back z x) (hd : drops m x n = true) :
    ∃ y, y < m ∧ Back z y := by
  induction n generalizing x with
  | zero => exact ⟨x,of_decide_eq_true hd,hx⟩
  | succ n ih =>
    rw [drops] at hd
    split at hd
    next h => exact ⟨x,h,hx⟩
    next => exact ih (step x) (hs x hx) hd

private theorem minimum {w : Word} {z : Nat} (hw : 0 < ones w)
    (hz : Walk w z z) (hz' : 3 ≤ z) (x : Nat) (hx : Back z x) : 191 ≤ x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : 191 ≤ x
    · exact h
    have hl : 3 ≤ x := by
      obtain ⟨u,hu⟩ := hx
      by_cases e : x ≤ 2
      · have := smallEnd u x z hu e; omega
      omega
    have hd : drops x x 59 = true := by
      have := descent ⟨x-3,by omega⟩
      simpa only [Nat.sub_add_cancel hl] using this
    obtain ⟨y,hy,hb⟩ := followDrop (advance hw hz) x x 59 hx hd
    have := ih y hy hb
    omega

private theorem chainBound (w : Word) (x z : Nat) (h : Walk w x z)
    (hm : ∀ y, Back z y → 191 ≤ y) :
    twos w*191^ones w*z ≤ 574^ones w*x := by
  induction w generalizing x with
  | nil => simp [Walk,twos,threes,B] at h; simp [twos,ones,h]
  | cons b w ih =>
    have hx := hm x ⟨_,h⟩
    obtain ⟨y,hy,he⟩ := firstStep h
    have ht := ih y he
    rw [pCons,ones]
    cases b with
    | false =>
      change 2*y = x at hy
      have hn := Nat.mul_le_mul_left 2 ht
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [← hy]
      grind
    | true =>
      change 2*y = 3*x+1 at hy
      have hl : 2*191*y ≤ 574*x := by omega
      have hm' := Nat.mul_le_mul_left (574^ones w) hl
      have hn := Nat.mul_le_mul_left (2*191) ht
      simp only [↓reduceIte,Nat.pow_add,Nat.pow_one]
      grind

private theorem strictSlope (w : Word) (x : Nat) (ho : 0 < ones w)
    (hx : 3 ≤ x) (h : Walk w x x) : 5*w.length < 8*ones w := by
  have he := Nat.le_of_mul_le_mul_right (chainBound w x x h (minimum ho h hx)) (by omega)
  have hb := Nat.pow_le_pow_left he 5
  unfold twos at hb
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,
      Nat.mul_comm (ones w) 5, Nat.pow_mul 191, Nat.pow_mul 574] at hb
  have hc := Nat.pow_lt_pow_left (by decide : 574^5 < 2^8*191^5) (Nat.ne_of_gt ho)
  rw [Nat.mul_pow,← Nat.pow_mul 2] at hc
  rw [Nat.mul_comm 5]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hb hc))

/- Compose the two shifted affine identities before subtracting Q. -/
private theorem shiftedCat (u v : Word) (i j : Nat)
    (hu : twos u + B u = threes u + i)
    (hv : twos v + B v = threes v + j) :
    twos (u++v) + B (u++v) = threes (u++v) + threes v*i + twos u*j := by
  rw [catP,catQ,catB]
  have := congrArg (fun z => threes v*z) hu
  have := congrArg (fun z => twos u*z) hv
  grind

private theorem projection (a b : Nat) (gs hs : List Nat)
    (hu : gs ≠ []) (hv : hs ≠ []) (hg : ∀ g ∈ gs, 1 ≤ g) (hh : ∀ g ∈ hs, 1 ≤ g) :
    P a b gs hs + B (twoRun a b gs hs) = threes (twoRun a b gs hs) +
      2*2^a*numerator b (gapsWord gs) (gapsWord hs) := by
  have he := shiftedCat _ _ _ _ (blockShift a gs hu hg) (blockShift b hs hv hh)
  rw [blockQ,blockP] at he
  rw [P,twoRun,he,numerator]
  grind

private theorem walkIdentity (p q z x d n : Nat) (he : d+q = p)
    (hw : p*x = q*x+z) (hp : p+z = q+n) : d*(x+1) = n := by
  have := congrArg (fun t => t*x) he
  grind

private theorem startFloors (a b : Nat) (gs hs : List Nat) (x : Nat)
    (ha : 1 ≤ a) (hu : gs ≠ []) (hv : hs ≠ [])
    (hg : ∀ g ∈ gs, 1 ≤ g) (hh : ∀ g ∈ hs, 1 ≤ g)
    (ho : 0 < ones (twoRun a b gs hs)) (hd : 0 < D a b gs hs)
    (hw : Walk (twoRun a b gs hs) x x) :
    3 ≤ x ∧ D a b gs hs ≤ numerator b (gapsWord gs) (gapsWord hs) ∧
      96*D a b gs hs ≤ 2^a*numerator b (gapsWord gs) (gapsWord hs) := by
  have hstart : 2*2^a ≤ x+1 := by
    obtain ⟨y,hy,_⟩ := walkSplit (block a gs) (block b hs) x x hw
    cases gs with
    | nil => contradiction
    | cons g gs => exact runStart a (List.replicate g false ++ gapsWord gs) x y hy
  have hx : 3 ≤ x := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) ha
    omega
  have hm := minimum ho hw hx x ⟨_,hw⟩
  have he : D a b gs hs + threes (twoRun a b gs hs) = P a b gs hs := by
    unfold D at *; omega
  have h := walkIdentity _ _ _ x _ _ he hw (projection a b gs hs hu hv hg hh)
  refine ⟨hx,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 2)
      (Nat.pow_pos (by decide : 0 < 2) (n := a)))
    rw [← h,Nat.mul_comm (2*2^a)]
    exact Nat.mul_le_mul_left _ hstart
  · have h₁ := Nat.mul_le_mul_left (D a b gs hs) (show 192 ≤ x+1 by omega)
    rw [h,Nat.mul_assoc 2] at h₁
    omega

private theorem sizes (a b : Nat) (gs hs : List Nat) (ha : 1 ≤ a)
    (hg : ∀ g ∈ gs, 1 ≤ g) (hh : ∀ g ∈ hs, 1 ≤ g) :
    0 < ones (twoRun a b gs hs) ∧
    2*ones (twoRun a b gs hs) ≤ (twoRun a b gs hs).length + (a+b) := by
  have h₁ := (gapsFacts gs hg).1
  have h₂ := (gapsFacts hs hh).1
  simp only [twoRun,block,catO,List.length_append,(runFacts a).1,(runFacts b).1,
    (runFacts a).2.1,(runFacts b).2.1]
  omega

private theorem swapD (a b : Nat) (gs hs : List Nat) :
    D b a hs gs = D a b gs hs := by
  simp only [D,P,twoRun,catP,catQ]
  rw [Nat.mul_comm (twos (block b hs)), Nat.mul_comm (threes (block b hs))]

private theorem orderedImpossible (a b : Nat) (gs hs : List Nat) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hab : b ≤ a) (hu : gs ≠ []) (hv : hs ≠ [])
    (hg : ∀ g ∈ gs, 1 ≤ g) (hh : ∀ g ∈ hs, 1 ≤ g)
    (x y : Nat) (h₁ : Walk (block a gs) x y) (h₂ : Walk (block b hs) y x) :
    False := by
  let w := twoRun a b gs hs
  have hw : Walk w x x := walkJoin h₁ h₂
  obtain ⟨ho,hlen⟩ := sizes a b gs hs ha hg hh
  have hq : threes w < twos w := by
    apply Nat.lt_of_mul_lt_mul_right (a := x)
    have hp : 0 < B w := positiveB w ho
    unfold Walk at hw
    omega
  have hd : 0 < D a b gs hs := Nat.sub_pos_of_lt hq
  have hd' : 0 < D b a hs gs := by rw [swapD]; exact hd
  obtain ⟨hx,hn,hr⟩ := startFloors a b gs hs x ha hu hv hg hh ho hd hw
  obtain ⟨_,hm,ht⟩ := startFloors b a hs gs y hb hv hu hh hg
    (sizes b a hs gs hb hh hg).1 hd' (walkJoin h₂ h₁)
  rw [swapD] at hm ht
  have slope := strictSlope w x ho hx hw
  have he : 2*ones w < 5*(a+b) := by
    change 2*ones w ≤ w.length + (a+b) at hlen
    omega
  have hp : 3^ones w < 2^w.length := by rw [← qPow]; exact hq
  by_cases small : ones w ≤ 40
  · have low := gap48 hp small
    rw [← qPow] at low
    change P a b gs hs ≤ 48*D a b gs hs at low
    have high := pairFloors a b gs hs 96 96 hg hh hd (by decide) (by decide) hr ht
    omega
  obtain ⟨_,hc,h112⟩ := two_run_coupling a b gs hs hab hb hu hv hg hh hd hn hm
  by_cases mid : ones w ≤ 90
  · have low := gap112 hp mid
    rw [← qPow] at low
    exact Nat.not_le_of_gt (h112 (by omega)) low
  have low := third_power_gap w.length (ones w) (a+b) (by omega) hp slope he
  rw [← qPow] at low
  exact Nat.not_le_of_gt hc low

theorem no_two_run : ∀ (a b : Nat) (gs hs : List Nat),
    1 ≤ a → 1 ≤ b → gs ≠ [] → hs ≠ [] →
    (∀ g ∈ gs, 1 ≤ g) → (∀ g ∈ hs, 1 ≤ g) →
    Cuts (twoRun a b gs hs) := by
  intro a b gs hs ha hb hu hv hg hh
  apply cutsOfNoWalk _ (sizes a b gs hs ha hg hh).1
  intro x hw
  obtain ⟨y,h₁,h₂⟩ := walkSplit (block a gs) (block b hs) x x hw
  rcases Nat.le_total b a with hab|hab
  · exact orderedImpossible a b gs hs ha hb hab hu hv hg hh x y h₁ h₂
  · exact orderedImpossible b a hs gs hb ha hab hv hu hh hg y x h₂ h₁

end TwoRunLaurent
