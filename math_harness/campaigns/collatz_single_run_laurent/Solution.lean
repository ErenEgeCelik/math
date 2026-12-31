import Init

namespace SingleRunLaurent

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

theorem small_power_gap : ∀ L O a : Nat, 0 < O → O < 5000 → 3^O < 2^L →
    5*L < 8*O → 2*O ≤ L+a → 2^L ≤ 2^a * (2^L - 3^O) := by
  intro L O a _ho hcap h hs ha
  have hlow := separate h (by decide : 0 < 12) (by decide : 2^19 < 3^12)
  by_cases hb : O ≤ 32
  · exact separator (p := 19) (q := 12) (u := 74) (t := 2^7) h (by decide)
      (by decide) (by decide) hb (Nat.pow_le_pow_right (by decide) (by omega)) (by decide)
  · have e₁ := splitPower 3 133 5 665 (by decide)
    have e₂ := splitPowerAdd 2 175 6 1054 4 (by decide)
    exact separator (p := 1054) (q := 665) (u := 20000) (t := 2^14) (b := 4999)
      h (by decide) (by rw [e₁,e₂]; decide) (by rw [e₁,e₂]; decide)
      (by omega) (Nat.pow_le_pow_right (by decide) (by omega)) (by decide)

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

private theorem chooseDegree (O a n : Nat) (ha : 2*O < 5*a)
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

theorem power_gap : ∀ L O a : Nat, 0 < O → 3^O < 2^L → 5*L < 8*O →
    2*O ≤ L+a → 2^L ≤ 2^a * (2^L - 3^O) := by
  intro L O a ho h hs ha
  by_cases hb : O < 5000
  · exact small_power_gap L O a ho hb h hs ha
  obtain ⟨n,hn,hp,he,ha',hh⟩ := chooseDegree O a 36 (by omega) (by decide)
    ⟨2,by decide⟩ ⟨18,by decide⟩ (by omega)
  exact largeGap L O a n ho h hs hn hp he ha' hh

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

/- A finite correction to 33*x makes the slope estimate local. The
   correction is zero above 80. Entries at 1 and 2 give weight zero to
   the alternating orbit. All other positive inputs have positive weight. -/
private def correction : List Nat :=
  [0,33,66,0,21,18,0,6,42,0,35,23,0,39,12,0,3,46,0,2,70,0,10,9,0,0,78,
   0,0,11,0,1,6,0,0,19,0,0,4,0,17,3,0,0,19,0,0,3,0,0,0,0,0,28,
   0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33]

private def score (x : Nat) := 33*x - (if x < 81 then correction.getD x 0 else 0)

private theorem localBound (x : Nat) :
    (3 ≤ x → 0 < score x) ∧
    (if x % 2 = 0 then 2*score (x/2) ≤ score x else
      2*33*score ((3*x+1)/2) ≤ 100*score x) := by
  by_cases h : x < 81
  · have small : ∀ i : Fin 81, (3 ≤ i.val → 0 < score i.val) ∧
        (if i.val % 2 = 0 then 2*score (i.val/2) ≤ score i.val else
          2*33*score ((3*i.val+1)/2) ≤ 100*score i.val) := by decide
    exact small ⟨x,h⟩
  · have upper (v : Nat) : score v ≤ 33*v := Nat.sub_le _ _
    have hx : score x = 33*x := by simp [score,h]
    have := upper (x/2)
    have := upper ((3*x+1)/2)
    rw [hx]
    split <;> omega

private theorem chainBound (w : Word) (x y : Nat) (h : Walk w x y) :
    twos w*33^ones w*score y ≤ 100^ones w*score x := by
  induction w generalizing x with
  | nil => simp [Walk,twos,threes,B] at h; simp [twos,ones,h]
  | cons b w ih =>
    obtain ⟨z,hz,he⟩ := firstStep h
    have hl := (localBound x).2
    have ht := ih z he
    rw [pCons,ones]
    cases b with
    | false =>
      change 2*z = x at hz
      rw [ite_eq_left (by omega : x%2=0),show x/2=z by omega] at hl
      have hm := Nat.mul_le_mul_left (100^ones w) hl
      have hn := Nat.mul_le_mul_left 2 ht
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      grind
    | true =>
      change 2*z = 3*x+1 at hz
      rw [ite_eq_right (by omega : ¬x%2=0),show (3*x+1)/2=z by omega] at hl
      have hm := Nat.mul_le_mul_left (100^ones w) hl
      have hn := Nat.mul_le_mul_left (2*33) ht
      simp only [↓reduceIte,Nat.pow_add,Nat.pow_one]
      grind

private theorem strictSlope (w : Word) (x : Nat) (ho : 0 < ones w)
    (hx : 3 ≤ x) (h : Walk w x x) : 5*w.length < 8*ones w := by
  have he := Nat.le_of_mul_le_mul_right (chainBound w x x h) ((localBound x).1 hx)
  have hb := Nat.pow_le_pow_left he 5
  unfold twos at hb
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,
      Nat.mul_comm (ones w) 5, Nat.pow_mul 33, Nat.pow_mul 100] at hb
  have hc := Nat.pow_lt_pow_left (by decide : 100^5 < 2^8*33^5) (Nat.ne_of_gt ho)
  rw [Nat.mul_pow,← Nat.pow_mul 2] at hc
  rw [Nat.mul_comm 5]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hb hc))

/- Recover the two exceptional words as well as the strict branch. -/
private theorem smallWalk (w : Word) :
    (Walk w 1 1 → w = repWord [true,false] (ones w)) ∧
    (Walk w 2 2 → w = repWord [false,true] (ones w)) := by
  match w with
  | [] => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | [b] =>
    cases b <;> simp [Walk,twos,threes,B]
  | b::c::v =>
    obtain ⟨h₁,h₂⟩ := smallWalk v
    constructor
    · intro h
      obtain ⟨y,hy,he⟩ := firstStep h
      obtain ⟨z,hz,hv⟩ := firstStep he
      have eb : b = true := by cases b <;> simp at hy ⊢ <;> omega
      subst b
      have ey : y = 2 := by simp at hy; omega
      subst y
      have ec : c = false := by cases c <;> simp at hz ⊢ <;> omega
      subst c
      have ez : z = 1 := by simp at hz; omega
      subst z
      rw [ones,ones,show (if true then 1 else 0) + ((if false then 1 else 0) + ones v) =
        ones v+1 by simp [Nat.add_comm],repWord,← h₁ hv]
      rfl
    · intro h
      obtain ⟨y,hy,he⟩ := firstStep h
      obtain ⟨z,hz,hv⟩ := firstStep he
      have eb : b = false := by cases b <;> simp at hy ⊢ <;> omega
      subst b
      have ey : y = 1 := by simp at hy; omega
      subst y
      have ec : c = true := by cases c <;> simp at hz ⊢ <;> omega
      subst c
      have ez : z = 2 := by simp at hz; omega
      subst z
      rw [ones,ones,show (if false then 1 else 0) + ((if true then 1 else 0) + ones v) =
        ones v+1 by simp [Nat.add_comm],repWord,← h₂ hv]
      rfl
termination_by w.length

private theorem slope_ceiling (w : Word) (ho : 0 < ones w) (hp : threes w < twos w)
    (hd : twos w - threes w ∣ B w) :
    5*w.length < 8*ones w ∨ w = repWord [true,false] (ones w) ∨
      w = repWord [false,true] (ones w) := by
  obtain ⟨x,hx⟩ := hd
  have hw : Walk w x x := by
    unfold Walk
    rw [hx,Nat.sub_mul]
    have := Nat.mul_le_mul_right x (Nat.le_of_lt hp)
    omega
  match x with
  | 0 => have := positiveB w ho; rw [Nat.mul_zero] at hx; omega
  | 1 => exact .inr (.inl ((smallWalk w).1 hw))
  | 2 => exact .inr (.inr ((smallWalk w).2 hw))
  | x+3 => exact .inl (strictSlope w _ ho (by omega) hw)

private theorem pairSlope (a : Nat) (gs : List Nat) (ha : 1 ≤ a) (hn : gs ≠ [])
    (w : Word) (hw : w = repWord [true] a ++ gapsWord gs)
    (ho : 0 < ones w) (hq : threes w < twos w) (x : Nat) (h : Walk w x x) :
    5*w.length < 8*ones w := by
  have hd : twos w - threes w ∣ B w := by
    refine ⟨x,?_⟩
    unfold Walk at h
    rw [Nat.sub_mul,h]; omega
  have hh : ∃ v, w = true::true::v := by
    cases a with
    | zero => omega
    | succ a =>
      cases a with
      | zero =>
        cases gs with
        | nil => contradiction
        | cons g gs => exact ⟨List.replicate g false ++ gapsWord gs,hw⟩
      | succ a => exact ⟨repWord [true] a ++ gapsWord gs,hw⟩
  obtain ⟨v,hv⟩ := hh
  rcases slope_ceiling w ho hq hd with hs|hs|hs
  · exact hs
  · rw [hv] at hs
    cases e : ones (true::true::v) <;> rw [e,repWord] at hs <;> simp at hs
  · rw [hv] at hs
    cases e : ones (true::true::v) <;> rw [e,repWord] at hs <;> simp at hs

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

private theorem projection (a : Nat) (v : Word)
    (hv : threes v+B v ≤ twos v) :
    twos (repWord [true] a ++ v) + B (repWord [true] a ++ v) <
      2*twos (repWord [true] a ++ v) + threes (repWord [true] a ++ v) := by
  obtain ⟨hl,ho,hb⟩ := runFacts a
  have hq := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2) (n := a)) (qPos v)
  have h₁ := Nat.mul_le_mul_left (2^a) hv
  have h₂ := congrArg (fun t => t*threes v) hb
  rw [catP,catB,catQ,qPow (repWord [true] a),ho,show twos (repWord [true] a) = 2^a by
    rw [twos,hl]]
  grind

private theorem incompatible (P Q Z X A : Nat) (hq : Q < P) (hc : P*X = Q*X+Z)
    (hs : 2*A ≤ X+1) (hb : P+Z < 2*P+Q) (hg : P ≤ A*(P-Q)) : False := by
  have hd : P-Q+Q = P := Nat.sub_add_cancel (Nat.le_of_lt hq)
  have h₁ := congrArg (fun t => t*X) hd
  have h₂ := Nat.mul_le_mul_right (P-Q) hs
  grind

theorem no_single_run : ∀ (a : Nat) (gs : List Nat), 1 ≤ a → gs ≠ [] →
    (∀ g ∈ gs, 1 ≤ g) → Cuts (repWord [true] a ++ gapsWord gs) := by
  intro a gs ha hn hg
  obtain ⟨hl,ho,_⟩ := runFacts a
  obtain ⟨hlen,hb⟩ := gapsFacts gs hg
  let w := repWord [true] a ++ gapsWord gs
  have hw : 0 < ones w := by unfold w; rw [catO,ho]; omega
  have he : 2*ones w ≤ w.length+a := by
    unfold w; rw [catO,ho,List.length_append,hl]; omega
  apply cutsOfNoWalk w hw
  intro x hx
  have hstart : 2*2^a ≤ x+1 := by
    cases gs with
    | nil => contradiction
    | cons g gs => exact runStart a (List.replicate g false ++ gapsWord gs) x x hx
  have hq : threes w < twos w := by
    apply Nat.lt_of_mul_lt_mul_right (a := x)
    unfold Walk at hx
    have := positiveB w hw
    omega
  have hs := pairSlope a gs ha hn w rfl hw hq x hx
  have hpow := power_gap w.length (ones w) a hw (by rw [← qPow]; exact hq) hs he
  rw [← qPow] at hpow
  exact incompatible _ _ _ _ _ hq hx hstart (projection a _ hb) hpow

private theorem copies (n g : Nat) :
    gapsWord (List.replicate n g) = repWord (tile g) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,repWord,← ih]
    rfl

private theorem ordered (a b c i j : Nat) (ha : 1 ≤ a) (h : 1 ≤ b+c)
    (hi : 1 ≤ i) (hj : 1 ≤ j) :
    Cuts (repWord [true] a ++ repWord (tile i) b ++ repWord (tile j) c) := by
  rw [List.append_assoc,← copies,← copies]
  have he : gapsWord (List.replicate b i) ++ gapsWord (List.replicate c j) =
      gapsWord (List.replicate b i ++ List.replicate c j) := by
    simp [gapsWord,List.flatten_append]
  rw [he]
  apply no_single_run _ _ ha
  · intro heq
    have := congrArg List.length heq
    simp at this
    omega
  · intro g hg
    simp only [List.mem_append,List.mem_replicate] at hg
    omega

theorem no_ordered_region_v2 : ∀ a b c : Nat, 1 ≤ a → 1 ≤ b+c →
    Cuts (repWord [true] a ++ repWord [true,false,false] c ++ repWord [true,false] b) ∧
    Cuts (repWord [true] a ++ repWord [true,false] b ++ repWord [true,false,false] c) := by
  intro a b c ha h
  exact ⟨ordered a c b 2 1 ha (by omega) (by decide) (by decide),
    ordered a b c 1 2 ha h (by decide) (by decide)⟩

end SingleRunLaurent
