import Init

namespace MCircuitLaurent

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

def circWord (rs : List (Nat × Nat)) : Word :=
  (rs.map fun r => List.replicate r.1 true ++ List.replicate r.2 false).flatten

def goodCircs (rs : List (Nat × Nat)) : Prop :=
  rs ≠ [] ∧ ∀ r ∈ rs, 1 ≤ r.1 ∧ 1 ≤ r.2

def geomNum (p q m : Nat) : Nat :=
  ((List.range m).map fun i => p^i * q^(m-i)).sum

def capacity (n : Nat) : Nat := 2^n / (2*(10*n+1))

def longWord (bs : List (Nat × List Nat)) : Word :=
  (bs.map fun b => repWord [true] b.1 ++ gapsWord b.2).flatten

def goodLong (bs : List (Nat × List Nat)) : Prop :=
  ∀ b ∈ bs, 1 ≤ b.1 ∧ b.2 ≠ [] ∧ ∀ g ∈ b.2, 1 ≤ g

def excess (bs : List (Nat × List Nat)) : Nat := (bs.map Prod.fst).sum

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

private theorem separator {L O a p q u t b : Nat} (h : 3^O < 2^L)
    (hq : 0 < q) (hp : 2^p < 3^q) (hu : u*3^q ≤ u*2^p + 3^q)
    (ho : O ≤ b) (ht : t ≤ 2^a) (hc : u*t < 2*(u-b)*(t-q)) :
    2^L ≤ 2^a * (2^L - 3^O) := by
  apply Nat.le_of_not_lt
  intro hf
  have ht' := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (2^L-3^O) ht) hf
  rw [Nat.mul_sub] at ht'
  have hb := bern (2^L) (3^O) t (Nat.le_of_lt h) (by omega) q
  have hb' : (t-q)*(2^L)^q ≤ t*(3^O)^q := by rw [Nat.sub_mul]; omega
  have hu' := bern (3^q) (2^p) u (Nat.le_of_lt hp) hu O
  have hb'' : (u-b)*(3^O)^q ≤ u*(2^p)^O := by
    rw [← Nat.pow_mul, Nat.mul_comm O q, Nat.pow_mul, Nat.sub_mul]
    have := Nat.mul_le_mul_right ((3^q)^O) ho
    omega
  have hd : 2*(2^p)^O ≤ (2^L)^q := by
    rw [Nat.mul_comm, ← Nat.pow_mul, ← Nat.pow_succ, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (separate h hq hp)
  have h₁ := Nat.mul_le_mul_right 2 hb''
  have h₂ := Nat.mul_le_mul_left u hd
  have h₃ : 2*(u-b)*(3^O)^q ≤ u*(2^L)^q := by grind
  have h₄ := Nat.mul_le_mul h₃ hb'
  have h₅ := Nat.mul_lt_mul_of_pos_right hc
    (Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by decide : 0 < 3) : 0 < 3^O) (n := q))
      (Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^L) (n := q)))
  grind

private theorem splitPower (b i j k : Nat) (h : k = i*j) : b^k = (b^i)^j := by
  rw [h,Nat.pow_mul]

private theorem splitPowerAdd (b i j k r : Nat) (h : k = i*j+r) :
    b^k = (b^i)^j*b^r := by rw [h,Nat.pow_add,Nat.pow_mul]

/- Bounding the least common multiple. All factorial valuations are truncated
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

private theorem growth (n : Nat) (hn : 36 ≤ n) : 1600*n*(10*n+1) < 2^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => decide
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.pow_succ]
    have := Nat.zero_le (k*k)
    grind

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
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 1600*n)) (Nat.le_of_lt this)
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

/- The overlap is propagated for an arbitrary rational multiplier A / C.
   The +1 belongs inside the comparison with the integer capacity. -/
private theorem capLow {n : Nat} (hn : 36 ≤ n) : 800*n ≤ capacity n := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*(10*n+1))).mpr
  rw [show 800*n*(2*(10*n+1)) = 1600*n*(10*n+1) by grind]
  exact Nat.le_of_lt (growth n hn)

private theorem capStep {n : Nat} (hn : 36 ≤ n) :
    12*(capacity n+1) ≤ capacity (6*n)+1 := by
  have h := capLow hn
  have hh : capacity n * (2*(10*n+1)) ≤ 2^n := Nat.div_mul_le_self _ _
  have hx : 144 ≤ 2^(5*n) :=
    Nat.le_trans (by decide : 144 ≤ 2^8) (Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.le_trans _ (Nat.le_succ _)
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*(10*(6*n)+1))).mpr
  calc
    _ ≤ (24*capacity n) * (6*(2*(10*n+1))) := Nat.mul_le_mul (by omega) (by omega)
    _ = 144*(capacity n*(2*(10*n+1))) := by grind
    _ ≤ 2^(5*n)*2^n := Nat.mul_le_mul hx hh
    _ = 2^(6*n) := by rw [← Nat.pow_add,show 5*n+n = 6*n by omega]

/- The certificate search terminates for every positive denominator.
   Capacity grows at least twelvefold while the degree grows sixfold. -/
private theorem overlapExists (A C b : Nat) (hc : 0 < C) :
    ∃ n, 36 ≤ n ∧ (∃ j : Nat, n = 6^j) ∧
      A*(52*(6*n)+5+b) ≤ (capacity n+1)*C := by
  have aux (k : Nat) : ∃ n, 36 ≤ n ∧ (∃ j : Nat, n = 6^j) ∧
      (k+1)*n ≤ capacity n+1 := by
    induction k with
    | zero => exact ⟨36,by decide,⟨2,by decide⟩,by decide⟩
    | succ k ih =>
      obtain ⟨n,hn,⟨j,hj⟩,hk⟩ := ih
      refine ⟨6*n,by omega,⟨j+1,by rw [Nat.pow_succ,hj,Nat.mul_comm]⟩,?_⟩
      apply Nat.le_trans _ (capStep hn)
      apply Nat.le_trans _ (Nat.mul_le_mul_left 12 hk)
      have h := Nat.mul_le_mul_right n (show k.succ+1 ≤ 2*(k+1) by omega)
      grind
  obtain ⟨n,hn,hj,hk⟩ := aux (A*(317+b))
  refine ⟨n,hn,hj,?_⟩
  have h := Nat.le_mul_of_pos_right b (by omega : 0 < n)
  calc
    _ ≤ A*((317+b)*n) := Nat.mul_le_mul_left A (by rw [Nat.add_mul]; omega)
    _ = A*(317+b)*n := (Nat.mul_assoc _ _ _).symm
    _ ≤ (A*(317+b)+1)*n := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ ≤ capacity n+1 := hk
    _ ≤ _ := Nat.le_mul_of_pos_right _ hc

private theorem cover (O A C b n : Nat) (hn : 36 ≤ n) (hj : ∃ j : Nat, n = 6^j)
    (hover : A*(52*(6*n)+5+b) ≤ (capacity n+1)*C)
    (hbig : A*(52*n+5+b) ≤ O*C) :
    ∃ N, 36 ≤ N ∧ (∃ j : Nat, N = 6^j) ∧ O ≤ capacity N ∧ A*(52*N+5+b) ≤ O*C := by
  by_cases hh : O ≤ capacity n
  · exact ⟨n,hn,hj,hh,hbig⟩
  have hlow := capLow hn
  have hu := Nat.mul_le_mul_right C (show 6*(capacity n+1) ≤ capacity (6*n)+1 by
    have := capStep hn; omega)
  obtain ⟨j,hj⟩ := hj
  apply cover O A C b (6*n) (by omega) ⟨j+1,by rw [Nat.pow_succ,hj,Nat.mul_comm]⟩
  · calc
      _ ≤ A*(6*(52*(6*n)+5+b)) := Nat.mul_le_mul_left A (by omega)
      _ = 6*(A*(52*(6*n)+5+b)) := by ac_rfl
      _ ≤ 6*((capacity n+1)*C) := Nat.mul_le_mul_left 6 hover
      _ ≤ _ := by rw [← Nat.mul_assoc]; exact hu
  · exact Nat.le_trans hover (Nat.mul_le_mul_right C (by omega))
termination_by O-n

private theorem wideGap {L O : Nat} (ho : 0 < O) (hs : 8*O ≤ 5*L) :
    2^L ≤ 128*(2^L-3^O) := by
  have h : 128*3^O < 127*2^L := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 5 ≠ 0)).mp
    rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm O,
      Nat.mul_comm L,Nat.pow_mul 3]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ho)
    rw [Nat.pow_succ (3^5),← Nat.mul_assoc,Nat.mul_right_comm]
    apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
      (by decide : 128^5*3^5 < 127^5*2^8) (Nat.pow_pos (by decide : 0 < 3^5) (n := i)))
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3^5 ≤ 2^8) i))
    rw [Nat.mul_comm,← Nat.pow_succ,← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) hs
  omega

private theorem degreeGap {L O n : Nat} (ho : 0 < O) (h : 3^O < 2^L)
    (hn : 36 ≤ n) (hj : ∃ j : Nat, n = 6^j) (hc : O ≤ capacity n) :
    2^L ≤ 2^(52*n+5)*(2^L-3^O) := by
  by_cases hs : 5*L < 8*O
  · have he : ∃ k, n = 2*k := by
      obtain ⟨j,rfl⟩ := hj
      cases j with
      | zero => contradiction
      | succ j => exact ⟨6^j*3, by rw [Nat.pow_succ]; omega⟩
    apply largeGap L O _ n ho h hs hn hj he (Nat.le_refl _)
    have := (Nat.le_div_iff_mul_le (by omega : 0 < 2*(10*n+1))).mp hc
    rw [Nat.mul_comm 2 O,Nat.mul_assoc]
    exact this
  exact Nat.le_trans (wideGap ho (by omega)) (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (i := 7) (by decide : 0 < 2) (by omega)))

private theorem rowOne {L O : Nat} (h : 3^O < 2^L) (ho : O ≤ 5000) :
    2^L ≤ 2^11*(2^L-3^O) := by
  have e₁ := splitPower 3 133 5 665 (by decide)
  have e₂ := splitPowerAdd 2 175 6 1054 4 (by decide)
  exact separator (p := 1054) (q := 665) (u := 22900) (t := 2^11)
    h (by decide) (by rw [e₁,e₂]; decide) (by rw [e₁,e₂]; decide) ho
    (Nat.le_refl _) (by decide)

private theorem rowTwo : 2^50508 < 3^31867 ∧
    137000*3^31867 ≤ 137000*2^50508 + 3^31867 := by
  have e₁ := splitPowerAdd 3 159 200 31867 67 (by decide)
  have e₂ := splitPowerAdd 2 252 200 50508 108 (by decide)
  rw [e₁,e₂]
  decide

theorem sixth_power_gap : ∀ L O s : Nat, 5001 ≤ O → 3^O < 2^L →
    5*L < 8*O → 2*O < 5*s → 2^L ≤ 2^(s/6) * (2^L - 3^O) := by
  intro L O s ho h _hs hw
  by_cases small : O ≤ 28154
  · exact separator (p := 50508) (q := 31867) (u := 137000) (t := 2^18)
      h (by decide) rowTwo.1 rowTwo.2 small
      (Nat.pow_le_pow_right (by decide) (by omega)) (by decide)
  obtain ⟨n,hn,hj,hc,hb⟩ := cover O 15 1 0 36 (by decide) ⟨2,by decide⟩
    (by decide) (by omega)
  exact Nat.le_trans (degreeGap (by omega) h hn hj hc)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))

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

/- A binary index pair keeps the finite descent check shallow. -/
private def step (x : Nat) := if x % 2 = 0 then x/2 else (3*x+1)/2

private def drops (m x : Nat) : Nat → Bool
  | 0 => decide (x < m)
  | n+1 => if x < m then true else drops m (step x) n

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem descent : ∀ i j : Fin 128, drops (128*i.val+j.val+2) (128*i.val+j.val+2) 105 = true := by
  decide +kernel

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
    (hz : Walk w z z) (hz' : 3 ≤ z) (x : Nat) (hx : Back z x) : 16384 ≤ x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : 16384 ≤ x
    · exact h
    have hl : 3 ≤ x := by
      obtain ⟨u,hu⟩ := hx
      by_cases e : x ≤ 2
      · have := smallEnd u x z hu e; omega
      omega
    have hd : drops x x 105 = true := by
      have h₀ := descent ⟨(x-2)/128,by omega⟩ ⟨(x-2)%128,by omega⟩
      change drops (128*((x-2)/128)+(x-2)%128+2) _ _ = true at h₀
      rw [show 128*((x-2)/128)+(x-2)%128+2 = x by omega] at h₀
      exact h₀
    obtain ⟨y,hy,hb⟩ := followDrop (advance hw hz) x x 105 hx hd
    have := ih y hy hb
    omega

private theorem chainBound (w : Word) (x z : Nat) (h : Walk w x z)
    (hm : ∀ y, Back z y → 16384 ≤ y) :
    twos w*16384^ones w*z ≤ 49153^ones w*x := by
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
      have hl : 2*16384*y ≤ 49153*x := by omega
      have hm' := Nat.mul_le_mul_left (49153^ones w) hl
      have hn := Nat.mul_le_mul_left (2*16384) ht
      simp only [↓reduceIte,Nat.pow_add,Nat.pow_one]
      grind

private theorem strictSlope (w : Word) (x : Nat) (ho : 0 < ones w)
    (hx : 3 ≤ x) (h : Walk w x x) : 5*w.length < 8*ones w := by
  have he := Nat.le_of_mul_le_mul_right (chainBound w x x h (minimum ho h hx)) (by omega)
  have hb := Nat.pow_le_pow_left he 5
  unfold twos at hb
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,
      Nat.mul_comm (ones w) 5, Nat.pow_mul 16384, Nat.pow_mul 49153] at hb
  have hc := Nat.pow_lt_pow_left (by decide : 49153^5 < 2^8*16384^5) (Nat.ne_of_gt ho)
  rw [Nat.mul_pow,← Nat.pow_mul 2] at hc
  rw [Nat.mul_comm 5]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hb hc))

/- Store the weight and the actual word together. In shifted coordinates
   each block has growth at most (3/2)^a and additive error below c. -/
private abbrev Row := Nat × Word
private def joinRows (rs : List Row) : Word := (rs.map Prod.snd).flatten
private def total (rs : List Row) := (rs.map Prod.fst).sum

private def Valid (c : Nat) (r : Row) := ∀ x y, Walk r.2 x y →
  c*2^r.1 ≤ x+1 ∧ 2^r.1*(y+1) ≤ 3^r.1*(x+1) ∧
  twos r.2*(y+1) < threes r.2*(x+1) + c*twos r.2

private theorem shiftRun {a x y : Nat} (h : Walk (repWord [true] a) x y) :
    2^a*(y+1) = 3^a*(x+1) := by
  obtain ⟨hl,ho,hb⟩ := runFacts a
  unfold Walk twos at h
  rw [hl,qPow,ho] at h
  grind

private theorem rowValid (a c : Nat) (u : Word) (ha : 1 ≤ a)
    (hs : ∀ x z, Walk (repWord [true] a ++ u) x z → c*2^a ≤ x+1)
    (hg : threes u + B u ≤ twos u) (he : twos u + B u < threes u + c*twos u) :
    Valid c (a,repWord [true] a ++ u) := by
  intro x z hw
  obtain ⟨y,hy,hz⟩ := walkSplit (repWord [true] a) u x z hw
  have e := shiftRun hy
  have py : 1 ≤ y := by
    have hlt := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left (by decide : 2 < 3) (Nat.ne_of_gt ha)) (Nat.succ_pos x)
    rw [← e] at hlt
    have := Nat.lt_of_mul_lt_mul_left hlt
    omega
  unfold Walk at hz
  have hz' : z ≤ y := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < twos u from Nat.pow_pos (by decide))
    have h₁ := Nat.mul_le_mul_right y hg
    have h₂ := Nat.le_mul_of_pos_right (B u) py
    grind
  refine ⟨hs x z hw,Nat.le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hz')) (Nat.le_of_eq e),?_⟩
  change twos (repWord [true] a ++ u)*(z+1) < threes (repWord [true] a ++ u)*(x+1) +
    c*twos (repWord [true] a ++ u)
  have pp : twos (repWord [true] a) = 2^a := by rw [twos,(runFacts a).1]
  rw [catP,catQ,pp,qPow,(runFacts a).2.1]
  have h₁ := Nat.mul_lt_mul_of_pos_left he (show 0 < 2^a from Nat.pow_pos (by decide))
  have h₂ := congrArg (fun t => 2^a*t) hz
  have h₃ := congrArg (fun t => threes u*t) e
  grind

private def ordinary (r : Nat × Nat) : Row :=
  (r.1,repWord [true] r.1 ++ List.replicate r.2 false)
private def extended (r : Nat × List Nat) : Row :=
  (r.1,repWord [true] r.1 ++ gapsWord r.2)

private theorem ordinaryValid (r : Nat × Nat) (ha : 1 ≤ r.1) : Valid 1 (ordinary r) := by
  obtain ⟨ho,hb⟩ := zeroTile r.2
  apply rowValid r.1 1 _ ha
  · intro x z h
    obtain ⟨y,hy,_⟩ := walkSplit _ _ _ _ h
    have hd : 2^r.1 ∣ 3^r.1*(x+1) := ⟨y+1,(shiftRun hy).symm⟩
    have hc : Nat.Coprime (2^r.1) (3^r.1) := Nat.Coprime.pow _ _ (by decide)
    rw [Nat.one_mul]
    exact Nat.le_of_dvd (Nat.succ_pos _) (hc.dvd_of_dvd_mul_left hd)
  · rw [qPow,ho,hb,Nat.pow_zero,Nat.add_zero]
    exact Nat.pow_pos (by decide)
  · rw [hb]; have := qPos (List.replicate r.2 false); omega

private theorem extendedValid (r : Nat × List Nat)
    (hg : 1 ≤ r.1 ∧ r.2 ≠ [] ∧ ∀ g ∈ r.2, 1 ≤ g) : Valid 2 (extended r) := by
  have h := (gapsFacts r.2 hg.2.2).2
  apply rowValid r.1 2 _ hg.1 _ h
  · have := qPos (gapsWord r.2); omega
  · obtain ⟨v,hv⟩ : ∃ v, gapsWord r.2 = true::v := by
      cases e : r.2 with
      | nil => exact False.elim (hg.2.1 e)
      | cons g gs => exact ⟨List.replicate g false ++ gapsWord gs,rfl⟩
    rw [hv]
    exact runStart r.1 v

private theorem joinCat (u v : List Row) :
    joinRows (u++v) = joinRows u ++ joinRows v := by simp [joinRows]

private theorem totalCat (u v : List Row) :
    total (u++v) = total u + total v := by simp [total]

private theorem ordinaryWord (rs : List (Nat × Nat)) :
    joinRows (rs.map ordinary) = circWord rs ∧ total (rs.map ordinary) = ones (circWord rs) := by
  have eq (a : Nat) : repWord [true] a = List.replicate a true := by
    induction a <;> simp_all [repWord,List.replicate_succ]
  induction rs with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    change (repWord [true] r.1 ++ List.replicate r.2 false) ++ joinRows (rs.map ordinary) =
        (List.replicate r.1 true ++ List.replicate r.2 false) ++ circWord rs ∧
      r.1 + total (rs.map ordinary) =
        ones ((List.replicate r.1 true ++ List.replicate r.2 false) ++ circWord rs)
    rw [ih.1,ih.2,← eq,catO,catO,(runFacts r.1).2.1,(zeroTile r.2).1,Nat.add_zero]
    exact ⟨rfl,rfl⟩

private theorem extendedWord (bs : List (Nat × List Nat)) :
    joinRows (bs.map extended) = longWord bs ∧ total (bs.map extended) = excess bs := by
  simp [joinRows,total,extended,longWord,excess,Function.comp_def]

/- Clear all denominators in the geometric recurrence. -/
private theorem geomStep (p q m : Nat) :
    geomNum p q (m+1) = geomNum p q m*q + p^m*q := by
  have aux (l : List Nat) (h : ∀ i ∈ l, i < m) :
      (l.map fun i => p^i*q^(m+1-i)).sum = (l.map fun i => p^i*q^(m-i)).sum*q := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have hi := h i (by simp)
      simp only [List.map_cons,List.sum_cons,Nat.add_mul]
      rw [ih (fun j hj => h j (by simp [hj])),show m+1-i = m-i+1 by omega,
        Nat.pow_succ,Nat.mul_assoc]
  unfold geomNum
  rw [List.range_succ,List.map_append,List.sum_append,aux _ (fun _ hi => List.mem_range.mp hi)]
  simp

private theorem logStep {A a p q c k x : Nat} (hq : 0 < q) (ht : 3^q < 2^p)
    (hs : c*2^a ≤ x+1) (hx : 2^A*(x+1) < 3^A*(c*2^k)) :
    q*(A+a) < p*A+q*k := by
  have h₁ := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (2^A) hs) hx
  rw [Nat.mul_left_comm, Nat.mul_left_comm (3^A)] at h₁
  have h₂ := Nat.pow_lt_pow_left (Nat.lt_of_mul_lt_mul_left h₁) (Nat.ne_of_gt hq)
  rw [← Nat.pow_add,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul 3,Nat.mul_comm A q,
    Nat.pow_mul 3,← Nat.pow_mul 2 k] at h₂
  have h₃ := Nat.lt_of_lt_of_le h₂
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_lt ht) A))
  rw [← Nat.pow_mul,← Nat.pow_add,Nat.mul_comm (A+a),Nat.mul_comm k q] at h₃
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h₃

private theorem accumulate {p q c k : Nat} (hq : 0 < q) (ht : 3^q < 2^p)
    (rs : List Row) (hv : ∀ r ∈ rs, Valid c r) (A x z : Nat)
    (hw : Walk (joinRows rs) x z) (hx : 2^A*(x+1) < 3^A*(c*2^k)) :
    (A+total rs)*q^rs.length ≤ p^rs.length*A + geomNum p q rs.length*k ∧
    (rs ≠ [] → (A+total rs)*q^rs.length < p^rs.length*A + geomNum p q rs.length*k) := by
  induction rs generalizing A x with
  | nil => simp [total,geomNum]
  | cons r rs ih =>
    obtain ⟨y,hy,hz⟩ := walkSplit r.2 (joinRows rs) x z hw
    obtain ⟨hs,hg,_⟩ := hv r (by simp) x y hy
    have hstep := logStep hq ht hs hx
    have hnext : 2^(A+r.1)*(y+1) < 3^(A+r.1)*(c*2^k) := by
      rw [Nat.pow_add,Nat.pow_add,Nat.mul_assoc]
      apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hg)
      rw [Nat.mul_left_comm,Nat.mul_comm (3^A),Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hx (Nat.pow_pos (by decide))
    have hind := (ih (fun i hi => hv i (by simp [hi])) (A+r.1) y hz hnext).1
    have hp : 0 < p := by
      have := Nat.pow_pos (n := q) (by decide : 0 < 3)
      cases p with
      | zero => rw [Nat.pow_zero] at ht; omega
      | succ p => omega
    have h₁ := Nat.mul_le_mul_right q hind
    have h₂ := Nat.mul_lt_mul_of_pos_left hstep (Nat.pow_pos hp (n := rs.length))
    have hmain : (A+total (r::rs))*q^(r::rs).length <
        p^(r::rs).length*A + geomNum p q (r::rs).length*k := by
      change (A+(r.1+total rs))*q^(rs.length+1) <
        p^(rs.length+1)*A + geomNum p q (rs.length+1)*k
      rw [geomStep,Nat.pow_succ,Nat.pow_succ]
      grind
    exact ⟨Nat.le_of_lt hmain,fun _ => hmain⟩

private theorem startBound {p q c k : Nat} (hq : 0 < q) (ht : 3^q < 2^p)
    (rs : List Row) (hne : rs ≠ []) (hv : ∀ r ∈ rs, Valid c r)
    (hbig : geomNum p q rs.length*k ≤ total rs*q^rs.length)
    (x : Nat) (hw : Walk (joinRows rs) x x) : c*2^k ≤ x+1 := by
  apply Nat.le_of_not_lt
  intro h
  have hh := (accumulate (k := k) hq ht rs hv 0 x x hw (by simpa using h)).2 hne
  simp only [Nat.zero_add,Nat.mul_zero] at hh
  exact Nat.not_lt_of_ge hbig hh

/- Compose the local errors after scaling by a common lower bound K.
   The suffix multiplier Q*Y is bounded by P times the final height. -/
private theorem shiftLow {w : Word} {x z : Nat} (hw : Walk w x z) :
    threes w*(x+1) ≤ twos w*(z+1) := by
  have h : threes w ≤ twos w+B w := by
    clear hw
    induction w with
    | nil => exact Nat.le_refl _
    | cons b w ih =>
      rw [threes,pCons,B]
      cases b <;> simp <;> omega
  unfold Walk at hw
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_one]
  omega

private theorem composeLoss (P Q T U X Y Z c K m : Nat)
    (hk : 0 < K) (hu : 0 < U) (hy : c*K ≤ Y)
    (ha : P*Y < Q*X+c*P) (hb : U*Y ≤ T*Z)
    (ht : K*(T*Z) ≤ K*(U*Y)+m*(T*Z)) :
    K*(P*T*Z) < K*(Q*U*X)+(m+1)*(P*T*Z) := by
  have h₁ := Nat.mul_lt_mul_of_pos_left ha (Nat.mul_pos hk hu)
  have h₂ := Nat.mul_le_mul_left (P*U) hy
  have h₃ := Nat.mul_le_mul_left P hb
  have h₄ := Nat.mul_le_mul_left P ht
  grind

private def Floors (rs : List Row) (x z M : Nat) :=
  ∀ u v : List Row, rs = u++v → ∀ y, Walk (joinRows u) x y → Walk (joinRows v) y z → M ≤ y+1

private theorem loss {c K : Nat} (hk : 0 < K) (rs : List Row)
    (hv : ∀ r ∈ rs, Valid c r) (x z : Nat) (hw : Walk (joinRows rs) x z)
    (hf : Floors rs x z (c*K)) :
    K*(twos (joinRows rs)*(z+1)) ≤ K*(threes (joinRows rs)*(x+1)) +
      rs.length*(twos (joinRows rs)*(z+1)) ∧
    (rs ≠ [] → K*(twos (joinRows rs)*(z+1)) < K*(threes (joinRows rs)*(x+1)) +
      rs.length*(twos (joinRows rs)*(z+1))) := by
  induction rs generalizing x with
  | nil =>
    simp [Walk,joinRows,twos,threes,B] at hw
    simp [joinRows,twos,threes,hw]
  | cons r rs ih =>
    obtain ⟨y,hy,hz⟩ := walkSplit r.2 (joinRows rs) x z hw
    have floorY := hf [r] rs rfl y (by simpa [joinRows] using hy) hz
    have hf' : Floors rs y z (c*K) := by
      intro u v e t h₁ h₂
      exact hf (r::u) v (by rw [e]; rfl) t (walkJoin hy h₁) h₂
    have ht := (ih (fun i hi => hv i (by simp [hi])) y hz hf').1
    have he := (hv r (by simp) x y hy).2.2
    have hd := composeLoss _ _ _ _ _ _ _ _ _ _ hk (qPos _) floorY he (shiftLow hz) ht
    rw [show joinRows (r::rs) = r.2 ++ joinRows rs from rfl,catP,catQ,List.length_cons]
    exact ⟨Nat.le_of_lt hd,fun _ => hd⟩

private theorem cycleLoss {c K x : Nat} {rs : List Row} (hk : 0 < K)
    (hne : rs ≠ []) (hv : ∀ r ∈ rs, Valid c r) (hw : Walk (joinRows rs) x x)
    (hf : Floors rs x x (c*K)) :
    K*(twos (joinRows rs)-threes (joinRows rs)) < rs.length*twos (joinRows rs) := by
  have h := (loss hk rs hv x x hw hf).2 hne
  rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc,← Nat.add_mul] at h
  have := Nat.lt_of_mul_lt_mul_right h
  rw [Nat.mul_sub]
  have hp : 0 < twos (joinRows rs) := Nat.pow_pos (by decide)
  have hp' := Nat.mul_pos (List.length_pos_iff.mpr hne) hp
  omega

private theorem envelope {p q c k x : Nat} {rs : List Row} (hq : 0 < q) (ht : 3^q < 2^p)
    (hne : rs ≠ []) (hv : ∀ r ∈ rs, Valid c r) (hw : Walk (joinRows rs) x x)
    (hbig : geomNum p q rs.length*k ≤ total rs*q^rs.length) :
    2^k*(twos (joinRows rs)-threes (joinRows rs)) < rs.length*twos (joinRows rs) := by
  apply cycleLoss (Nat.pow_pos (by decide)) hne hv hw
  intro u v e y hu hv'
  have hl : (v++u).length = rs.length := by simp [e,Nat.add_comm]
  have hw' : Walk (joinRows (v++u)) y y := by rw [joinCat]; exact walkJoin hv' hu
  apply startBound (k := k) hq ht (v++u) _ _ _ y hw'
  · exact List.length_pos_iff.mp (hl.symm ▸ List.length_pos_iff.mpr hne)
  · intro r hr
    apply hv
    rw [e,List.mem_append]
    exact (List.mem_append.mp hr).symm
  · rw [hl,totalCat,Nat.add_comm,← totalCat,← e]
    exact hbig

private theorem project {p q c a b x : Nat} {rs : List Row} (hq : 0 < q) (ht : 3^q < 2^p)
    (hne : rs ≠ []) (hv : ∀ r ∈ rs, Valid c r) (hw : Walk (joinRows rs) x x)
    (hb : rs.length ≤ 2^b) (hbig : geomNum p q rs.length*(a+b) ≤ total rs*q^rs.length) :
    2^a*(twos (joinRows rs)-threes (joinRows rs)) < twos (joinRows rs) := by
  have h := Nat.lt_of_lt_of_le (envelope hq ht hne hv hw hbig) (Nat.mul_le_mul_right _ hb)
  rw [Nat.add_comm a b,Nat.pow_add,Nat.mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_left h

private theorem closedGap {w : Word} {x : Nat} (ho : 0 < ones w) (hw : Walk w x x) :
    3^ones w < 2^w.length := by
  rw [← qPow]
  change threes w < twos w
  apply Nat.lt_of_mul_lt_mul_right (a := x)
  have := positiveB w ho
  unfold Walk at hw
  omega

private theorem longRows {bs : List (Nat × List Nat)} (hg : goodLong bs) :
    ∀ r ∈ bs.map extended, Valid 2 r := by
  intro r hr
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
  exact extendedValid b (hg b hb)

private theorem longCount (bs : List (Nat × List Nat)) (hg : goodLong bs) :
    2*ones (longWord bs) ≤ (longWord bs).length + excess bs := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    have h₁ := ih (fun r hr => hg r (by simp [hr]))
    have h₂ := (gapsFacts b.2 (hg b (by simp)).2.2).1
    change 2*ones ((repWord [true] b.1 ++ gapsWord b.2) ++ longWord bs) ≤
      ((repWord [true] b.1 ++ gapsWord b.2) ++ longWord bs).length + (b.1 + excess bs)
    rw [catO,catO,List.length_append,List.length_append,(runFacts b.1).1,(runFacts b.1).2.1]
    omega

private theorem longPos {bs : List (Nat × List Nat)} (hm : 1 ≤ bs.length) (hg : goodLong bs) :
    0 < ones (longWord bs) := by
  cases bs with
  | nil => contradiction
  | cons b bs =>
    have h := (hg b (by simp)).1
    change 0 < ones ((repWord [true] b.1 ++ gapsWord b.2) ++ longWord bs)
    rw [catO,catO,(runFacts b.1).2.1]
    omega

private theorem longStart {bs : List (Nat × List Nat)} {x : Nat}
    (hm : 1 ≤ bs.length) (hg : goodLong bs) (hw : Walk (longWord bs) x x) : 3 ≤ x := by
  cases bs with
  | nil => contradiction
  | cons b bs =>
    obtain ⟨y,hy,_⟩ := walkSplit (extended b).2 (longWord bs) x x hw
    have hb := hg b (by simp)
    have h := (extendedValid b hb x y hy).1
    change 2*2^b.1 ≤ x+1 at h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hb.1
    omega

private theorem longSlope {bs : List (Nat × List Nat)} {x : Nat}
    (hm : 1 ≤ bs.length) (hg : goodLong bs) (hw : Walk (longWord bs) x x) :
    5*(longWord bs).length < 8*ones (longWord bs) ∧ 2*ones (longWord bs) < 5*excess bs := by
  have hs := strictSlope _ x (longPos hm hg) (longStart hm hg hw) hw
  have hl := longCount bs hg
  exact ⟨hs,by omega⟩

private theorem longProject {bs : List (Nat × List Nat)} {x p q a b : Nat}
    (hm : 1 ≤ bs.length) (hg : goodLong bs) (hw : Walk (longWord bs) x x)
    (hq : 0 < q) (ht : 3^q < 2^p) (hb : bs.length ≤ 2^b)
    (hbig : geomNum p q bs.length*(a+b) ≤ excess bs*q^bs.length) :
    2^a*(twos (longWord bs)-threes (longWord bs)) < twos (longWord bs) := by
  obtain ⟨he,hwgt⟩ := extendedWord bs
  rw [← he] at hw ⊢
  apply project (b := b) hq ht _ (longRows hg) hw
  · simpa only [List.length_map] using hb
  · simpa only [List.length_map,hwgt] using hbig
  · exact List.length_pos_iff.mp (by rw [List.length_map]; exact hm)

theorem no_m_circuit_bounded (rs : List (Nat × Nat)) (p q b n : Nat)
    (hr : goodCircs rs) (hq : 0 < q) (ht : 3^q < 2^p)
    (hb : rs.length ≤ 2^b) (hn : 36 ≤ n) (hj : ∃ j : Nat, n = 6^j)
    (hover : geomNum p q rs.length * (52*(6*n)+5+b) ≤
      (capacity n + 1) * q^rs.length)
    (hbig : geomNum p q rs.length * (52*n+5+b) ≤
      ones (circWord rs) * q^rs.length) :
    Cuts (circWord rs) := by
  obtain ⟨he,hwgt⟩ := ordinaryWord rs
  have ho : 0 < ones (circWord rs) := by
    rw [← hwgt]
    cases rs with
    | nil => exact False.elim (hr.1 rfl)
    | cons r rs =>
      change 0 < r.1 + total (rs.map ordinary)
      exact Nat.add_pos_left (hr.2 r (by simp)).1 _
  apply cutsOfNoWalk _ ho
  intro x hw
  obtain ⟨N,hN,hj',hc,hw'⟩ := cover _ _ _ b n hn hj hover hbig
  have low := degreeGap ho (closedGap ho hw) hN hj' hc
  rw [← qPow] at low
  apply Nat.not_lt_of_ge low
  change 2^(52*N+5)*(twos (circWord rs)-threes (circWord rs)) < twos (circWord rs)
  have hv : ∀ r ∈ rs.map ordinary, Valid 1 r := by
    intro r h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact ordinaryValid i (hr.2 i hi).1
  rw [← he] at hw ⊢
  exact project (b := b) hq ht (by simpa using hr.1) hv hw
    (by simpa only [List.length_map] using hb) (by rw [List.length_map,hwgt]; exact hw')

theorem no_m_long_bounded (bs : List (Nat × List Nat)) (p q b n : Nat)
    (hm : 1 ≤ bs.length) (hg : goodLong bs) (hq : 0 < q) (ht : 3^q < 2^p)
    (hb : bs.length ≤ 2^b) (hn : 36 ≤ n) (hj : ∃ j : Nat, n = 6^j)
    (hover : 5 * geomNum p q bs.length * (52*(6*n)+5+b) ≤
      (capacity n + 1) * (2 * q^bs.length))
    (hbig : 5 * geomNum p q bs.length * (52*n+5+b) ≤
      ones (longWord bs) * (2 * q^bs.length)) :
    Cuts (longWord bs) := by
  have ho := longPos hm hg
  apply cutsOfNoWalk _ ho
  intro x hw
  obtain ⟨N,hN,hj',hc,hw'⟩ := cover _ _ _ b n hn hj hover hbig
  have low := degreeGap ho (closedGap ho hw) hN hj' hc
  rw [← qPow] at low
  apply Nat.not_lt_of_ge low
  apply longProject hm hg hw hq ht hb
  have hs := Nat.mul_le_mul_right (q^bs.length) (Nat.le_of_lt (longSlope hm hg hw).2)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 5)
  rw [← Nat.mul_assoc]
  apply Nat.le_trans hw'
  rw [← Nat.mul_assoc, Nat.mul_comm _ 2,← Nat.mul_assoc]
  exact hs

/- For s < 72 the minimum supplies eleven bits of separation.
   Beyond this point the geometric estimate pays for two entire bits
   of overhead, avoiding fractional powers of the number of starts. -/
private theorem threeSmall {bs : List (Nat × List Nat)} {x : Nat}
    (hm : bs.length = 3) (hg : goodLong bs) (hw : Walk (longWord bs) x x) :
    2^11*(twos (longWord bs)-threes (longWord bs)) < twos (longWord bs) := by
  have hlen : 1 ≤ bs.length := by omega
  have hmin := minimum (longPos hlen hg) hw (longStart hlen hg hw)
  have he := (extendedWord bs).1
  have hf : Floors (bs.map extended) x x (2*8192) := by
    intro u v _ y _ hy
    have := hmin y ⟨_,hy⟩
    omega
  have hn : bs.map extended ≠ [] := List.length_pos_iff.mp (by rw [List.length_map]; exact hlen)
  rw [← he] at hw
  have h := cycleLoss (by decide : 0 < 8192) hn (longRows hg) hw hf
  rw [he,List.length_map,hm] at h
  omega

theorem three_run_projection (bs : List (Nat × List Nat))
    (hm : bs.length = 3) (hg : goodLong bs)
    (hd : threes (longWord bs) < twos (longWord bs))
    (hc : twos (longWord bs) - threes (longWord bs) ∣ B (longWord bs)) :
    2^(excess bs / 6) * (twos (longWord bs) - threes (longWord bs)) <
      twos (longWord bs) := by
  obtain ⟨x,hx⟩ := hc
  have hw : Walk (longWord bs) x x := by
    unfold Walk
    rw [hx,Nat.sub_mul]
    have := Nat.mul_le_mul_right x (Nat.le_of_lt hd)
    omega
  by_cases h : excess bs < 72
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : excess bs/6 ≤ 11)))
      (threeSmall hm hg hw)
  apply longProject (p := 27) (q := 17) (b := 2) (by omega) hg hw (by decide)
    (by decide) (by omega)
  rw [hm,show geomNum 27 17 3 = 25109 by decide,show 17^3 = 4913 by decide]
  omega

theorem no_three_run (bs : List (Nat × List Nat))
    (hm : bs.length = 3) (hg : goodLong bs) : Cuts (longWord bs) := by
  have hlen : 1 ≤ bs.length := by omega
  have ho := longPos hlen hg
  apply cutsOfNoWalk _ ho
  intro x hw
  have hp := closedGap ho hw
  by_cases small : ones (longWord bs) ≤ 5000
  · have low := rowOne hp small
    rw [← qPow] at low
    exact Nat.not_lt_of_ge low (threeSmall hm hg hw)
  obtain ⟨hs,he⟩ := longSlope hlen hg hw
  have low := sixth_power_gap _ _ _ (by omega : 5001 ≤ ones (longWord bs)) hp hs he
  rw [← qPow] at low hp
  apply Nat.not_lt_of_ge low
  apply three_run_projection bs hm hg hp
  refine ⟨x,?_⟩
  unfold Walk at hw
  rw [Nat.sub_mul]
  omega

end MCircuitLaurent
