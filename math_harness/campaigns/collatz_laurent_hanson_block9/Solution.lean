/- Frozen standalone challenge for Campaign #15 (collatz_laurent_hanson_block9).
   Pure core `import Init`. 8 target theorems (homogeneous 2-log scope: 13.079 < kappa_eff < 13.080). -/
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

def Reject (w : Word) : Prop := ¬ (twos w - threes w ∣ B w)
def Cuts (w : Word) : Prop := ∀ u v : Word, w = u ++ v → Reject (v ++ u)

end SingleRunLaurent

namespace SturmianCollision

abbrev Word := List Nat

def Valid (w : Word) : Prop := w ≠ [] ∧ ∀ e ∈ w, 0 < e

def E (w : Word) : Nat := w.sum
def B : Word → Nat
  | [] => 0
  | e :: t => 3 ^ t.length + 2 ^ e * B t

def D (w : Word) : Int := (2 : Int) ^ E w - (3 : Int) ^ w.length
def M (w : Word) : Nat := max (2 ^ E w) (3 ^ w.length)
def expand (w : Word) : List Bool :=
  (w.map fun e => true :: List.replicate (e - 1) false).flatten

def OddPos (x : Nat) : Prop := 0 < x ∧ x % 2 = 1

def Walk (d : Int) : Word → Nat → Nat → Prop
  | [], x, y => x = y
  | e :: t, x, y => ∃ z : Nat, OddPos z ∧
      3 * (x : Int) + d = (2 : Int) ^ e * (z : Int) ∧ Walk d t z y

def Cycle (d : Int) (w : Word) : Prop :=
  Valid w ∧ ∃ x : Nat, OddPos x ∧ Walk d w x x

def ReducedCycle (d : Int) (w : Word) : Prop :=
  Valid w ∧ ∃ x : Nat, OddPos x ∧ Nat.gcd x d.natAbs = 1 ∧ Walk d w x x

def rot (w : Word) (j : Nat) : Word := w.drop j ++ w.take j

def Primitive (w : Word) : Prop :=
  ∀ i j : Nat, i < w.length → j < w.length → rot w i = rot w j → i = j

def Balanced (w : Word) (b : Nat) : Prop :=
  ∀ j r : Nat, j < w.length → r ≤ w.length →
    w.length * E ((rot w j).take r) ≤ E w * r + w.length * b

/-- Exact zero-float exponential factor complexity: `p_w(k) ≤ C * (lamNum / lamDen)^k`. -/
def ExpComplexity (w : Word) (C lamNum lamDen : Nat) : Prop :=
  0 < lamDen ∧
  ∀ k : Nat, 1 ≤ k → k < w.length →
    ∃ vs : List Word, vs.length * lamDen ^ k ≤ C * lamNum ^ k ∧
      ∀ j : Nat, j < w.length → (rot w j).take k ∈ vs

/-- Exact zero-float logarithmic discrepancy: `B_0(w) ≤ b0 + (c0Num / c0Den) * log_2(O)`. -/
def LogBalanced (w : Word) (b0 c0Num c0Den : Nat) : Prop :=
  0 < c0Den ∧
  ∃ b : Nat, Balanced w b ∧
    2 ^ (c0Den * b) ≤ 2 ^ (c0Den * b0) * w.length ^ c0Num

/-- Exact `lcm(1..s)` helper in pure `Init`. -/
def lcmUpTo : Nat → Nat
  | 0 => 1
  | n + 1 => Nat.lcm (lcmUpTo n) (n + 1)

-- ============================================================================
-- Round-5 Extension 1: Hanson / Sylvester M = 1806 Multinomial `lcm` Bounds
-- ============================================================================

/-- Exact Sylvester/Hanson `M = 1806` base constant
    `C_1806 = 2^903 * 3^602 * 7^258 * 43^42 * 1806` (`1/2 + 1/3 + 1/7 + 1/43 + 1/1806 = 1`). -/
def C1806 : Nat := 2 ^ 903 * 3 ^ 602 * 7 ^ 258 * 43 ^ 42 * 1806

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1000000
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

private def denom (m : Nat) := fac (15*m)*fac (10*m)*fac (6*m)
private def cost (p m i : Nat) :=
  valF p (15*m) i + valF p (10*m) i + valF p (6*m) i

private theorem dPos (i : Nat) : 0 < lcmUpTo i := by
  induction i with
  | zero => decide
  | succ i ih => exact Nat.lcm_pos ih (Nat.succ_pos _)

private theorem clears {i k : Nat} (hk : 0 < k) (hle : k ≤ i) : k ∣ lcmUpTo i := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases he : k = i+1
    · rw [he]; exact Nat.dvd_lcm_right _ _
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

private theorem leastD {z i : Nat} (h : ∀ k, 0 < k → k ≤ i → k ∣ z) : lcmUpTo i ∣ z := by
  induction i with
  | zero => exact Nat.one_dvd _
  | succ i ih =>
    exact Nat.lcm_dvd (ih (fun k hk hl => h k hk (by omega))) (h _ (by omega) (by omega))

private def Val (p n e : Nat) := ∃ t, n = p^e*t ∧ Nat.Coprime p t

private theorem Val.mul {p m n a b : Nat} (h : Val p m a) (g : Val p n b) :
    Val p (m*n) (a+b) := by
  obtain ⟨s,hs,cs⟩ := h
  obtain ⟨t,ht,ct⟩ := g
  exact ⟨s*t,by rw [hs,ht,Nat.pow_add]; ac_rfl,cs.mul_right ct⟩

private theorem Val.compare {p m n a b r : Nat} (h : Val p m a) (g : Val p n b)
    (le : a ≤ b) (hd : p^r ∣ m) : p^r ∣ n := by
  obtain ⟨s,hs,cs⟩ := h
  obtain ⟨t,ht,_⟩ := g
  rw [hs] at hd
  exact Nat.dvd_trans ((cs.pow_left r).dvd_of_dvd_mul_right hd)
    (Nat.dvd_trans (Nat.pow_dvd_pow _ le) ⟨t,ht⟩)

private def hits (p n : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => hits p n i + (if p^(i+1) ≤ n then 1 else 0)

private theorem valD {p : Nat} (hp : Prime p) (n i : Nat) (hn : 0 < n) (hi : n ≤ i) :
    Val p (lcmUpTo n) (hits p n i) := by
  obtain ⟨b,f,hb,cb⟩ := stripP hp (lcmUpTo (n)) (dPos _)
  have hpos : 0 < p := Nat.lt_trans (by decide) hp.1
  have hpr : p^b ≤ n := by
    apply Nat.le_of_not_lt
    intro h
    have hb0 : b ≠ 0 := by intro e; simp [e] at h; omega
    -- Each divisor up to n loses at least one p in this putative excess.
    have bad : lcmUpTo (n) ∣ p^(b-1)*f := by
      apply leastD
      intro k hk hkm
      obtain ⟨i,t,he,ct⟩ := stripP hp k hk
      have hi : i < b := Nat.lt_of_not_ge (fun g =>
        Nat.not_le_of_gt h (Nat.le_trans (Nat.pow_le_pow_right hpos g)
          (Nat.le_trans (Nat.le_of_dvd hk (show p^i ∣ k from ⟨t,he⟩)) hkm)))
      have htk := Nat.dvd_trans (show t ∣ k by rw [he]; exact Nat.dvd_mul_left _ _) (clears hk hkm)
      rw [hb] at htk
      rw [he]
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega))
        ((ct.symm.pow_right b).dvd_of_dvd_mul_left htk)
    have ht := dPos (n)
    rw [hb] at bad ht
    exact Nat.not_le_of_gt (Nat.pow_lt_pow_right hp.1 (show b-1 < b by omega))
      (Nat.le_of_dvd (Nat.pow_pos hpos) (Nat.dvd_of_mul_dvd_mul_right
        (Nat.pos_of_mul_pos_left ht) bad))
  have hr : b ≤ n := by
    have := Nat.lt_two_pow_self (n := b)
    have h₂ : 2^b ≤ p^b := Nat.pow_le_pow_left hp.1 b
    omega
  have eq (j : Nat) : hits p n j = min j b := by
    induction j with
    | zero => simp [hits]
    | succ j ih =>
      rw [hits, ih]
      split
      next h =>
        have hz := clears (Nat.pow_pos hpos) h
        rw [hb] at hz
        have := (Nat.pow_dvd_pow_iff_le_right hp.1).mp
          ((cb.pow_left _).dvd_of_dvd_mul_right hz)
        omega
      next h =>
        have : ¬ j+1 ≤ b := fun e => h (Nat.le_trans (Nat.pow_le_pow_right hpos e) hpr)
        omega
  rw [eq,Nat.min_eq_right (by omega)]
  exact ⟨f,hb,cb⟩

private def num (m : Nat) := fac (30*m)*fac m
private def gain (p m i : Nat) := valF p (30*m) i + valF p m i

private theorem pairVal {p : Nat} (hp : Prime p) (m i : Nat) (hi : 30*m ≤ i) :
    Val p (num m) (gain p m i) ∧ Val p (denom m) (cost p m i) := by
  have h (a : Nat) (ha : a ≤ i) : Val p (fac a) (valF p a i) := valFac hp a i ha
  exact ⟨(h _ hi).mul (h _ (by omega)),
    ((h _ (by omega)).mul (h _ (by omega))).mul (h _ (by omega))⟩

-- A Chebyshev quotient counts each prime power at most once.
private def phi (y : Nat) := y + y/30 - (y/2 + y/3 + y/5)
private theorem phiFacts (m v : Nat) (_hv : 0 < v) :
    30*m/v + m/v = 15*m/v + 10*m/v + 6*m/v + phi (30*m/v) ∧
    phi (30*m/v) ≤ 1 ∧ (30*m < v → phi (30*m/v) = 0) := by
  have h (y : Nat) : y/2+y/3+y/5 ≤ y+y/30 ∧ phi y ≤ 1 := by
    have tab : ∀ j : Fin 30, j.val/2+j.val/3+j.val/5 ≤ j.val ∧
        j.val ≤ j.val/2+j.val/3+j.val/5+1 := by decide +kernel
    have := tab ⟨y%30,by omega⟩
    unfold phi
    dsimp only at this
    omega
  have eq (a b : Nat) (e : 30*m = a*b) (ha : 0 < a) : 30*m/v/a = b/v := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm v a, ← Nat.div_div_eq_div_mul, e,
      Nat.mul_div_cancel_left _ ha]
  refine ⟨?_,(h _).2,fun lt => ?_⟩
  · rw [← eq 2 (15*m) (by omega) (by decide), ← eq 3 (10*m) (by omega) (by decide),
        ← eq 5 (6*m) (by omega) (by decide), ← eq 30 m rfl (by decide)]
    exact (Nat.add_sub_of_le (h _).1).symm
  · rw [Nat.div_eq_of_lt lt]; decide

-- The second quotient is paid for twice below 3m, and by the
-- extra hit at floors 7, 8, 9 between 3m and 30k.
private theorem layer (m k v : Nat) (hk : 7*k ≤ m) (hv : 0 < v) :
    (if v ≤ 30*m then 1 else 0) + (15*m/v+10*m/v+6*m/v) + (30*k/v+k/v) ≤
    (30*m/v+m/v) + (15*k/v+10*k/v+6*k/v) +
      (if v ≤ 5*m then 1 else 0) + (if v ≤ 3*m then 1 else 0) := by
  obtain ⟨a,b,_⟩ := phiFacts m v hv
  obtain ⟨c,d,e⟩ := phiFacts k v hv
  have tab : ∀ i : Fin 10, 1 ≤ i.val → i.val ≠ 6 → phi i.val = 1 := by decide
  by_cases h : v ≤ 3*m
  · rw [ite_eq_left (show v ≤ 30*m by omega), ite_eq_left (show v ≤ 5*m by omega),
        ite_eq_left h]
    omega
  rw [ite_eq_right h]
  have lt : 30*m/v < 10 := (Nat.div_lt_iff_lt_mul hv).mpr (by omega)
  by_cases g : v ≤ 30*k
  · have lo : 7 ≤ 30*m/v := (Nat.le_div_iff_mul_le hv).mpr (by omega)
    have := tab ⟨_,lt⟩ (by dsimp; omega) (by dsimp; omega)
    dsimp only at this
    rw [ite_eq_left (show v ≤ 30*m by omega), ite_eq_left (show v ≤ 5*m by omega)]
    omega
  have := e (by omega)
  by_cases u : v ≤ 5*m
  · rw [ite_eq_left (show v ≤ 30*m by omega), ite_eq_left u]
    omega
  rw [ite_eq_right u]
  by_cases t : v ≤ 30*m
  · have lo := Nat.div_pos t hv
    have hi : 30*m/v < 6 := (Nat.div_lt_iff_lt_mul hv).mpr (by omega)
    have := tab ⟨_,lt⟩ lo (by dsimp; omega)
    dsimp only at this
    rw [ite_eq_left t]
    omega
  rw [ite_eq_right t]
  omega

private theorem denomPos (m : Nat) : 0 < denom m :=
  Nat.mul_pos (Nat.mul_pos (facPos _) (facPos _)) (facPos _)
private theorem numPos (m : Nat) : 0 < num m := Nat.mul_pos (facPos _) (facPos _)

private theorem packed (m k : Nat) (hm : 0 < m) (hk : 7*k ≤ m) :
    lcmUpTo (30*m)*denom m*num k ≤ num m*denom k*lcmUpTo (5*m)*lcmUpTo (3*m) := by
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (numPos _) (denomPos _))
    (dPos _)) (dPos _))
  apply byPowers (Nat.mul_pos (Nat.mul_pos (dPos _) (denomPos _)) (numPos _))
  intro p r hp hd
  have h (i : Nat) : hits p (30*m) i + cost p m i + gain p k i ≤
      gain p m i + cost p k i + hits p (5*m) i + hits p (3*m) i := by
    unfold cost gain
    induction i with
    | zero => simp [hits,valF]
    | succ i ih =>
      have := layer m k (p^(i+1)) hk (Nat.pow_pos (Nat.lt_trans (by decide) hp.1))
      simp only [hits,valF]
      omega
  obtain ⟨a,b⟩ := pairVal hp m (30*m) (by omega)
  obtain ⟨c,d⟩ := pairVal hp k (30*m) (by omega)
  have hv (n : Nat) (hn : 0 < n) (hl : n ≤ 30*m) := valD hp n (30*m) hn hl
  exact (((hv (30*m) (by omega) (by omega)).mul b).mul c).compare
    (((a.mul d).mul (hv (5*m) (by omega) (by omega))).mul (hv (3*m) (by omega) (by omega)))
    (h _) hd
private def linear (a b : Nat) : Nat → List Nat → List Nat
  | k, [] => [k]
  | k, c::cs => (a*c+k) :: linear a b (b*c) cs

private def evalN (x : Nat) : List Nat → Nat
  | [] => 0
  | c::cs => c+x*evalN x cs

private theorem evalLin (a b x : Nat) (cs : List Nat) (k : Nat) :
    evalN x (linear a b k cs) = k + (a+b*x)*evalN x cs := by
  induction cs generalizing k with
  | nil => simp [linear,evalN]
  | cons c cs ih => rw [linear,evalN,ih,evalN]; grind

private def factors (a : Nat) (cs : List Nat) : Nat → List Nat
  | 0 => cs
  | k+1 => linear (k+1) a 0 (factors a cs k)

private theorem blockFac (a x : Nat) (cs : List Nat) (i : Nat) :
    evalN x (factors a cs i)*fac (a*x) = fac (a*x+i)*evalN x cs := by
  induction i with
  | zero => simp [factors,Nat.mul_comm]
  | succ i ih =>
    rw [factors,evalLin,Nat.zero_add,Nat.mul_assoc,ih,← Nat.add_assoc,facSucc]
    rw [show i+1+a*x = a*x+i+1 by omega,Nat.mul_assoc]

private def majorizes : List Nat → List Nat → Bool
  | [], [] => true
  | c::cs, d::ds => decide (d ≤ c) && majorizes cs ds
  | _, _ => false

private theorem evalLe (x : Nat) (cs ds : List Nat) (h : majorizes cs ds = true) :
    evalN x ds ≤ evalN x cs := by
  induction cs generalizing ds with
  | nil => cases ds <;> simp_all [majorizes,evalN]
  | cons c cs ih =>
    cases ds with
    | nil => contradiction
    | cons e es =>
      simp only [majorizes,Bool.and_eq_true,decide_eq_true_eq] at h
      exact Nat.add_le_add h.1 (Nat.mul_le_mul_left x (ih es h.2))

private abbrev C30 := 1007769600000
private def upper := factors 15 (factors 10 (factors 6 [C30] 6) 10) 15
private def lower := factors 30 [1,1] 30
private theorem polyCert : majorizes upper lower = true := by decide +kernel

private theorem ratioBound (m : Nat) : fac (30*m)*fac m ≤ denom m * C30^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have lo : evalN m lower * (fac (30*m)*fac m) = fac (30*(m+1))*fac (m+1) := by
      rw [lower,← Nat.mul_assoc,blockFac,Nat.mul_succ 30,facSucc m]
      simp only [evalN,Nat.mul_zero,Nat.add_zero,Nat.mul_one,Nat.add_comm 1 m,Nat.mul_assoc]
    have up : evalN m upper * denom m = denom (m+1)*C30 := by
      unfold upper denom
      rw [← Nat.mul_assoc,← Nat.mul_assoc,blockFac,Nat.mul_assoc (fac (15*m+15)) _ (fac (10*m)),blockFac,
        Nat.mul_assoc (fac (15*m+15)) _ (fac (6*m)),Nat.mul_assoc (fac (10*m+10)) _ (fac (6*m)),blockFac]
      rw [Nat.mul_succ 15 m,Nat.mul_succ 10 m,Nat.mul_succ 6 m,show evalN m [C30] = C30 by simp [evalN]]
      exact (by ac_rfl)
    rw [← lo]
    apply Nat.le_trans (Nat.mul_le_mul (evalLe m _ _ polyCert) ih)
    rw [← Nat.mul_assoc,up,Nat.pow_succ]
    exact Nat.le_of_eq (by ac_rfl)

private abbrev cMin := 940000000000
private def minor := factors 15 (factors 10 (factors 6 [cMin] 6) 10) 15
private def shift7 : List Nat → List Nat
  | [] => []
  | a::t => linear 7 1 a (shift7 t)

private theorem atShift (x : Nat) (cs : List Nat) :
    evalN x (shift7 cs) = evalN (x+7) cs := by
  induction cs with
  | nil => rfl
  | cons a t ih => rw [shift7,evalLin,ih,evalN,Nat.one_mul,Nat.add_comm 7]

private theorem shifted : majorizes (shift7 lower) (shift7 minor) = true := by decide +kernel

private theorem ratioLow (k : Nat) (hk : 7 ≤ k) : denom k*cMin^k ≤ num k*32 := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases h : m < 7
    · rw [show m = 6 by omega]; decide +kernel
    have le := evalLe (m-7) _ _ shifted
    rw [atShift,atShift,Nat.sub_add_cancel (by omega)] at le
    have lo : evalN m lower * num m = num (m+1) := by
      unfold num
      rw [lower,← Nat.mul_assoc,blockFac,Nat.mul_succ 30,facSucc m]
      simp only [evalN,Nat.mul_zero,Nat.add_zero,Nat.mul_one,Nat.add_comm 1 m,Nat.mul_assoc]
    have up : evalN m minor * denom m = denom (m+1)*cMin := by
      unfold minor denom
      rw [← Nat.mul_assoc,← Nat.mul_assoc,blockFac,Nat.mul_assoc (fac (15*m+15)) _ (fac (10*m)),blockFac,
        Nat.mul_assoc (fac (15*m+15)) _ (fac (6*m)),Nat.mul_assoc (fac (10*m+10)) _ (fac (6*m)),blockFac]
      rw [Nat.mul_succ 15 m,Nat.mul_succ 10 m,Nat.mul_succ 6 m,show evalN m [cMin] = cMin by simp [evalN]]
      exact (by ac_rfl)
    have step := Nat.mul_le_mul le (ih (by omega))
    rw [← Nat.mul_assoc,up,← Nat.mul_assoc,lo] at step
    rw [Nat.pow_succ,Nat.mul_comm (cMin^m),← Nat.mul_assoc]
    exact step

private theorem recurrence (m k : Nat) (hm : 0 < m) (hk : 7*k ≤ m) (hl : 7 ≤ k) :
    lcmUpTo (30*m)*cMin^k ≤ C30^m*32*lcmUpTo (5*m)*lcmUpTo (3*m) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (denomPos m) (denomPos k))
  calc
    _ = lcmUpTo (30*m)*denom m*(denom k*cMin^k) := by ac_rfl
    _ ≤ lcmUpTo (30*m)*denom m*(num k*32) := Nat.mul_le_mul_left _ (ratioLow k hl)
    _ ≤ denom m*C30^m*denom k*lcmUpTo (5*m)*lcmUpTo (3*m)*32 := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.le_trans (packed m k hm hk)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (ratioBound m)))))
    _ = _ := by ac_rfl

private theorem dMono {i j : Nat} (h : i ≤ j) : lcmUpTo i ≤ lcmUpTo j :=
  Nat.le_of_dvd (dPos _) (leastD (fun _ hk hl => clears hk (Nat.le_trans hl h)))

private def chunk (i a : Nat) : Nat → Nat
  | 0 => a
  | k+1 => Nat.lcm (chunk i a k) (i+k+1)

private def checks (i a step : Nat) : Nat → Bool
  | 0 => true
  | k+1 =>
    let b := chunk i a step
    decide (b*b ≤ 2^(3*(i+1))) && checks (i+step) b step k

private theorem early : checks 0 1 1 700 = true := by decide +kernel
private theorem later : checks 700 (lcmUpTo 700) 20 865 = true := by decide +kernel

private theorem checked (i s k n : Nat) (h : checks i (lcmUpTo i) s k = true)
    (hl : i < n) (hu : n ≤ i+s*k) : lcmUpTo n ^ 2 ≤ 2^(3*n) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    have eq (j : Nat) : chunk i (lcmUpTo i) j = lcmUpTo (i+j) := by
      induction j with
      | zero => rfl
      | succ j hj => rw [chunk,hj,← Nat.add_assoc,lcmUpTo]
    simp only [checks,eq,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases he : n ≤ i+s
    · rw [Nat.pow_two]
      exact Nat.le_trans (Nat.mul_le_mul (dMono he) (dMono he))
        (Nat.le_trans h.1 (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [Nat.mul_succ] at hu
    exact ih _ h.2 (by omega) (by omega)

private theorem smallLCM (n : Nat) (hn : 0 < n) (hu : n ≤ 18000) :
    lcmUpTo n ^ 2 ≤ 2^(3*n) := by
  by_cases h : n ≤ 700
  · exact checked 0 1 700 n early hn h
  exact checked 700 20 865 n later (by omega) hu

private theorem swapPow (a b c : Nat) : (a^b)^c = (a^c)^b := by
  rw [← Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]

-- The stronger 89/57 rate gives both frozen Hanson conclusions.
private theorem tightLCM (n : Nat) (hn : 0 < n) : lcmUpTo n ^ 57 ≤ 2^(89*n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n ≤ 18000
    · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      rw [swapPow (lcmUpTo n)]
      apply Nat.le_trans (Nat.pow_le_pow_left (smallLCM n hn h) 57)
      rw [← Nat.pow_mul,← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    let m := (n+29)/30
    let k := m/7
    have hm : 600 ≤ m := by unfold m; omega
    have hm' : n ≤ 30*m ∧ 30*m ≤ n+29 := by unfold m; omega
    have hk : 7*k ≤ m ∧ m ≤ 7*k+6 := by unfold k; omega
    have a := ih (5*m) (by omega) (by omega)
    have b := ih (3*m) (by omega) (by omega)
    have c := Nat.pow_le_pow_left (recurrence m k (by omega) hk.1 (by omega)) 57
    simp only [Nat.mul_pow] at c
    rw [swapPow cMin,swapPow C30] at c
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := k) (by decide +kernel : 0 < 2^2267))
    apply Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (dMono hm'.1) 57)
      (Nat.pow_le_pow_left (by decide +kernel : 2^2267 ≤ cMin^57) k))
    apply Nat.le_trans c
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.pow_le_pow_left (by decide +kernel : C30^57 ≤ 2^2273) m)
      (Nat.le_refl (32^57))) a) b)
    rw [show 32^57 = 2^285 by decide +kernel]
    simp only [← Nat.pow_mul,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

-- Exact decimal enclosure in falsify.py: 1.562419 < log₂(C1806)/1805 < 1.562420.
theorem hanson_1806_lcm_bound :
  C1806 ^ 16 < 2 ^ (25 * 1805) ∧
  ∀ m j : Nat, 1 ≤ m → m ≤ 1806 →
    let N := m * 1806 ^ j
    lcmUpTo N ^ 1805 ≤ C1806 ^ N
 := by
  refine ⟨by decide +kernel,?_⟩
  intro m j hm _ N
  have hn : 0 < N := Nat.mul_pos hm (Nat.pow_pos (by decide))
  apply (Nat.pow_le_pow_iff_left (by decide : 57 ≠ 0)).mp
  rw [swapPow (lcmUpTo N),swapPow C1806]
  apply Nat.le_trans (Nat.pow_le_pow_left (tightLCM N hn) 1805)
  apply Nat.le_trans _ (Nat.pow_le_pow_left (by decide +kernel : 2^(89*1805) ≤ C1806^57) N)
  rw [← Nat.pow_mul,← Nat.pow_mul,show 89*N*1805 = 89*1805*N by omega]
  exact Nat.le_refl _

theorem hanson_1806_all_N_bound :
  ∀ N : Nat, 1 ≤ N → lcmUpTo N ^ 16 ≤ 2 ^ (25 * N)
 := by
  intro N hn
  apply (Nat.pow_le_pow_iff_left (by decide : 57 ≠ 0)).mp
  rw [swapPow (lcmUpTo N)]
  apply Nat.le_trans (Nat.pow_le_pow_left (tightLCM N hn) 16)
  rw [← Nat.pow_mul,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

-- Homogeneous powers of 2 and 3 only. No inhomogeneous Rhin claim.
/-- Exact integer capacity base `B_U7 = floor((M_7^8 / 2^1525)^(1/8))` for
    `R_7(x) = [(x-2)^6 (x-3)^7 (x-4)^4]^12 * (7x^2 - 42x + 60)^2 / x^86` (`M_7 = 147 * 2^228`). -/
def B_U7 : Nat := 26200731868212

theorem r7_slope_lt_1308 :
  2 ^ 58300 < B_U7 ^ 1308
 := by
  decide +kernel

/- The Laurent expansion, harmonic mesh and collision argument below
   extend collatz_entropy_zeroarc. The new kernel is already a square. -/
private def scaleM (n : Nat) := (122*n+1)*lcmUpTo (122*n)
private def M7 : Nat := 147*2^228
private abbrev Qmass : Nat := 3240000000^12*86^2
private def sizeR (n : Nat) := M7^n
private def mass (n : Nat) := 30*Qmass^n
private abbrev Terms := List (Int × Nat)

private def good (D : Nat) (p : Terms) : Prop :=
  ∀ t ∈ p, t.1.natAbs ≤ D ∧ 12^(-t.1).toNat ∣ t.2

private def hasC (p : Terms) := ∃ m, (0,m) ∈ p ∧ 0 < m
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

private theorem timesEv (p q : Terms) (x : Rat) (hx : x ≠ 0) :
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


private def Expansion (D : Nat) (f : Rat → Rat) : Prop :=
  ∃ p, good D p ∧ hasC p ∧ ∀ x, x ≠ 0 → ev x p = f x

private theorem Expansion.mul {D E : Nat} {f g : Rat → Rat}
    (hf : Expansion D f) (hg : Expansion E g) :
    Expansion (D+E) (fun x => f x*g x) := by
  obtain ⟨p,hp,cp,ep⟩ := hf
  obtain ⟨q,hq,cq,eq⟩ := hg
  refine ⟨times p q,timesGood hp hq,timesC cp cq,fun x hx => ?_⟩
  rw [timesEv _ _ _ hx, ep x hx, eq x hx]

private theorem Expansion.pow {D : Nat} {f : Rat → Rat}
    (hf : Expansion D f) (n : Nat) : Expansion (D*n) (fun x => (f x)^n) := by
  induction n with
  | zero =>
    refine ⟨[(0,1)],?_,⟨1,by simp,by decide⟩,?_⟩
    · simp [good]
    · intro x hx; simp [ev,Rat.add_zero]
  | succ n ih =>
    rw [Nat.mul_succ]
    simp only [Rat.pow_succ]
    exact ih.mul hf

private def quad (x : Rat) := 7-x-12/x
private def cubic (x : Rat) := 16-7*x+x^2-12/x
private def R0 (x : Rat) := cubic x ^ 3 * quad x ^ 4
private def peak (x : Rat) := 42-7*x-60/x
private def R (x : Rat) := R0 x ^ 12 * peak x ^ 2
private def F (n : Nat) (x : Rat) := (3-x) * R x ^ n

private def kernelF (rev : Bool) (n : Nat) (x : Rat) :=
  (if rev then 12-36/x else 3-x) * R x ^ n

private theorem expandF (rev : Bool) (n : Nat) : Expansion (122*n+1) (kernelF rev n) := by
  have hz (x : Rat) : (-x)^(-1 : Int) = -(x⁻¹) := by
    rw [Rat.zpow_neg, Rat.zpow_one]
    grind
  have hl : Expansion 1 (fun x => if rev then 12-36/x else 3-x) := by
    cases rev
    · refine ⟨[(0,3),(1,1)],?_,⟨3,by simp,by decide⟩,?_⟩
      · simp [good]
      · intro x hx; simp [ev]; grind
    · refine ⟨[(0,12),(-1,36)],?_,⟨12,by simp,by decide⟩,?_⟩
      · simp [good] <;> decide
      · intro x hx; simp [ev,hz]; grind
  have hq : Expansion 1 quad := by
    refine ⟨[(0,7),(1,1),(-1,12)],?_,⟨7,by simp,by decide⟩,?_⟩
    · simp [good]
    · intro x hx; simp [ev,quad,hz]; grind
  have hc : Expansion 2 cubic := by
    refine ⟨[(0,16),(1,7),(2,1),(-1,12)],?_,⟨16,by simp,by decide⟩,?_⟩
    · simp [good]
    · intro x hx
      have h₂ : (-x)^(2:Int) = (-x)^2 := rfl
      simp [ev,cubic,hz,h₂]; grind
  have h0 : Expansion 10 R0 := (hc.pow 3).mul (hq.pow 4)
  have ht : Expansion 1 peak := by
    refine ⟨[(0,42),(1,7),(-1,60)],?_,⟨42,by simp,by decide⟩,?_⟩
    · simp [good] <;> decide
    · intro x hx; simp [ev,peak,hz]; grind
  have hr : Expansion 122 R := (h0.pow 12).mul (ht.pow 2)
  rw [Nat.add_comm]
  exact hl.mul (hr.pow n)

/- Homogeneous Horner evaluation includes both endpoints. -/
private def hor (u v : Rat) : List Nat → Rat
  | [] => 0
  | c::cs => c*u^cs.length + v*hor u v cs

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

private theorem horLt (u v : Rat) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v = 1)
    (cs ds : List Nat) (h : dominates cs ds = true) (hne : cs ≠ []) :
    hor u v ds < hor u v cs := by
  induction cs generalizing ds with
  | nil => contradiction
  | cons c cs ih =>
    cases ds with
    | nil => contradiction
    | cons e es =>
      simp only [dominates,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨hl,he⟩ := horLe u v hu hv cs es h.2
      rw [hor,hor,hl]
      have lt := Rat.natCast_lt_natCast.mpr h.1
      have le := Rat.mul_le_mul_of_nonneg_left he hv
      by_cases hp : 0 < u^cs.length
      · have := Rat.mul_lt_mul_of_pos_right lt hp
        grind
      have hn : cs ≠ [] := by intro eq; rw [eq,List.length_nil,Rat.pow_zero] at hp; grind
      have hv' : 0 < v := by
        have hzero : ¬ 0 < u := fun hpos => hp (Rat.pow_pos hpos)
        grind
      have := Rat.mul_lt_mul_of_pos_left (ih es h.2 hn) hv'
      have := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt lt) (Rat.pow_nonneg (n := cs.length) hu)
      grind

private theorem linearNE (a b k : Nat) (cs : List Nat) : linear a b k cs ≠ [] := by
  cases cs <;> simp [linear]

private def cert (W l r d a b c e f g : Nat) :=
  dominates (grow 1 1 (grow l r [d^10] 7) 10)
    (grow f g (grow c e (grow a b [W] 6) 7) 4)

private theorem horOne (d : Nat) (u v : Rat) : hor u v [d] = d := by
  simp [hor,Rat.add_zero]

private theorem useCert (W l r d a b c e f g : Nat) (hc : cert W l r d a b c e f g = true)
    (u v x y : Rat) (hd : 0 < (d : Rat)) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u+v = 1) (hw : l*u+r*v = d*x) (ha : a*u+b*v = d*(x-2))
    (hb : c*u+e*v = d*y) (hf : f*u+g*v = d*(4-x)) :
    (W:Rat)*((x-2)^6*y^7*(4-x)^4) < x^7 := by
  unfold cert at hc
  have he := horLt u v hu hv h _ _ hc (linearNE 1 1 0 (grow 1 1 (grow l r [d^10] 7) 9))
  simp only [horGrow,horOne,hw,ha,hb,hf,Rat.natCast_pow,Rat.natCast_ofNat,
    Rat.one_mul,h] at he
  apply Rat.lt_of_mul_lt_mul_left (c := (d:Rat)^17) _ (Rat.le_of_lt (Rat.pow_pos hd))
  rw [Lean.Grind.CommSemiring.mul_pow (d:Rat) x,
      Lean.Grind.CommSemiring.mul_pow (d:Rat) (x-2),
      Lean.Grind.CommSemiring.mul_pow (d:Rat) y,
      Lean.Grind.CommSemiring.mul_pow (d:Rat) (4-x)] at he
  grind

private theorem Ridentity (x : Rat) (hx : 0 < x) :
    x^7*R0 x = (x-2)^6*(x-3)^7*(4-x)^4 := by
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

private theorem sqPos (x : Rat) : 0 ≤ x^2 := by
  rcases Rat.le_total (a := 0) (b := x) with h|h
  · exact Rat.pow_nonneg h
  have := Rat.pow_nonneg (n := 2) (by grind : 0 ≤ -x)
  grind

private theorem joinEst (r z w b : Rat) (hw : 0 < w)
    (h : -1 ≤ w*r ∧ w*r ≤ 1) (g : -b ≤ 1000000*z ∧ 1000000*z ≤ b)
    (budget : (M7:Rat)*b^2 ≤ w^12*1000000^2) :
    0 ≤ (M7:Rat)*(r^12*z^2) ∧ (M7:Rat)*(r^12*z^2) ≤ 1 := by
  have hm : 0 ≤ (M7:Rat) := Rat.natCast_nonneg
  have hp : 0 ≤ r^12 := by
    have := Rat.pow_nonneg (n := 6) (sqPos r)
    grind
  have hz := sqPos z
  have hz' : (1000000*z)^2 ≤ b^2 := by
    have := Rat.mul_nonneg (by grind : 0 ≤ b-1000000*z) (by grind : 0 ≤ b+1000000*z)
    grind
  have he := (evenPower _ h.1 h.2 12 ⟨6,rfl⟩).2
  have bound := Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right he (sqPos (1000000*z)))
    (by rw [Rat.one_mul]; exact hz' : 1*(1000000*z)^2 ≤ b^2)
  have ht := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left bound hm) budget
  refine ⟨Rat.mul_nonneg hm (Rat.mul_nonneg hp hz),?_⟩
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos (Rat.pow_pos (n := 12) hw)
    (by decide : (0:Rat) < 1000000^2))
  rw [Lean.Grind.CommSemiring.mul_pow,Lean.Grind.CommSemiring.mul_pow] at ht
  grind

-- The polar form of x * peak x, with the denominator cleared.
private def polar (d l r : Rat) := 1000000*(42*d*(l+r)-14*l*r-120*d^2)
private abbrev Qcheck (d b l r : Rat) :=
  -(b*d*(l+r)) ≤ polar d l r ∧ polar d l r ≤ b*d*(l+r)

private theorem qEstimate (d b l r u v x : Rat) (hd : 0 < d) (hx : 0 < x)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v = 1) (he : l*u+r*v = d*x)
    (a : Qcheck d b l l) (c : Qcheck d b l r) (e : Qcheck d b r r) :
    -b ≤ 1000000*peak x ∧ 1000000*peak x ≤ b := by
  have combine (s t f g : Rat) (h : -t ≤ s ∧ s ≤ t) (k : 0 ≤ f) (hg : g = f*s) :
      -(f*t) ≤ g ∧ g ≤ f*t := by
    have := Rat.mul_le_mul_of_nonneg_left h.1 k
    have := Rat.mul_le_mul_of_nonneg_left h.2 k
    grind
  have h₁ := combine _ _ (u^2) _ a (sqPos _) rfl
  have h₂ := combine _ _ (2*u*v) _ c (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hu) hv) rfl
  have h₃ := combine _ _ (v^2) _ e (sqPos _) rfl
  have eq : u^2*polar d l l + 2*u*v*polar d l r + v^2*polar d r r =
      2*d^2*x*(1000000*peak x) := by
    unfold polar peak
    have h₁ := congrArg (fun t => t^2) he
    have h₂ := congrArg (fun t => t*(u+v)) he
    have h₃ := congrArg (fun t => t^2) hs
    grind
  have eq' : u^2*(b*d*(l+l)) + 2*u*v*(b*d*(l+r)) + v^2*(b*d*(r+r)) =
      2*d^2*x*b := by
    have := congrArg (fun t => b*d*t*(u+v)) he
    grind
  have pos := Rat.mul_pos (Rat.mul_pos (by decide : (0:Rat) < 2) (Rat.pow_pos (n := 2) hd)) hx
  exact ⟨Rat.le_of_mul_le_mul_left (by grind) pos,Rat.le_of_mul_le_mul_left (by grind) pos⟩

private def On (l r : Rat) : Prop :=
  ∀ x : Rat, l ≤ x → x ≤ r → 0 ≤ (M7:Rat)*R x ∧ (M7:Rat)*R x ≤ 1

private theorem splice {l m r : Rat} (a : On l m) (b : On m r) : On l r := by
  intro x hx hy
  exact (Rat.le_total (a := x) (b := m)).elim (a x hx) (fun h => b x h hy)

private theorem rEstimate (x y w : Rat) (hx : 0 < x) (hy : y = 3-x ∨ y = x-3)
    (hn : 0 ≤ y) (hw : 0 < w)
    (h : w*((x-2)^6*y^7*(4-x)^4) < x^7) :
    -1 ≤ w*R0 x ∧ w*R0 x ≤ 1 := by
  have hp : 0 < x^7 := Rat.pow_pos hx
  have even (a : Rat) (n : Nat) : 0 ≤ (a^2)^n := Rat.pow_nonneg (sqPos _)
  have ha : 0 ≤ (x-2)^6 := by have := even (x-2) 3; grind
  have hb : 0 ≤ (4-x)^4 := by have := even (4-x) 2; grind
  have hh := Rat.mul_nonneg (Rat.le_of_lt hw)
    (Rat.mul_nonneg (Rat.mul_nonneg ha (Rat.pow_nonneg (n := 7) hn)) hb)
  have e := Ridentity x hx
  have ht := congrArg (fun t => w*t) e
  rcases hy with hy|hy <;> subst y <;>
    exact ⟨Rat.le_of_mul_le_mul_left (by grind) hp,Rat.le_of_mul_le_mul_left (by grind) hp⟩

private theorem leaf (l r d W b a a' c c' f f' : Nat)
    (hc : cert W l r d a a' c c' f f' = true)
    (hd : 0 < (d:Rat) ∧ 0 < (W:Rat) ∧ (r:Rat) = l+1 ∧
      (a:Rat) = l-2*d ∧ (a':Rat) = r-2*d ∧
      (f:Rat) = 4*d-l ∧ (f':Rat) = 4*d-r ∧
      (((c:Rat) = 3*d-l ∧ (c':Rat) = 3*d-r) ∨ ((c:Rat) = l-3*d ∧ (c':Rat) = r-3*d)))
    (hq : Qcheck d b l l ∧ Qcheck d b l r ∧ Qcheck d b r r)
    (hb : M7*b^2 ≤ W^12*1000000^2) : On ((l:Rat)/d) ((r:Rat)/d) := by
  intro x hl hr
  obtain ⟨dp,wp,eq,ha,ha',hf,hf',side⟩ := hd
  let u := (r:Rat)-d*x
  let v := (d:Rat)*x-l
  have hu : 0 ≤ u := by
    have := Rat.mul_le_mul_of_nonneg_right hr (Rat.le_of_lt dp)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt dp)] at this
    unfold u; grind
  have hv : 0 ≤ v := by
    have := Rat.mul_le_mul_of_nonneg_right hl (Rat.le_of_lt dp)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt dp)] at this
    unfold v; grind
  have hs : u+v = 1 := by unfold u v; grind
  have he : l*u+r*v = d*x := by unfold u v; grind
  have hp : 0 < x := by
    have := Rat.natCast_nonneg (a := a)
    apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt dp)
    unfold v at hv; grind
  have hy : ∃ y : Rat, (y = 3-x ∨ y = x-3) ∧ c*u+c'*v = d*y := by
    rcases side with s|s
    · exact ⟨3-x,.inl rfl,by grind⟩
    · exact ⟨x-3,.inr rfl,by grind⟩
  obtain ⟨y,hy,ey⟩ := hy
  have yp : 0 ≤ y := by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := c)) hu
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := c')) hv
    exact Rat.le_of_mul_le_mul_left (by grind) dp
  have h := useCert _ _ _ _ _ _ _ _ _ _ hc u v x y dp hu hv hs he (by grind) ey (by grind)
  have ht := Rat.natCast_le_natCast.mpr hb
  simp only [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat] at ht
  exact joinEst _ _ _ _ wp (rEstimate x y W hp hy yp wp h)
    (qEstimate d b l r u v x dp hp hu hv hs he hq.1 hq.2.1 hq.2.2) ht

private theorem endpoints {l r a b : Rat} (h : On l r) (hl : l = a) (hr : r = b) :
    On a b := by rw [← hl,← hr]; exact h

private theorem arc0 : On 2 (9/4) :=
  endpoints (leaf 8 9 4 955116 2000000 0 1 4 3 8 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc1 : On (9/4) (73/32) :=
  endpoints (leaf 72 73 32 751206 416667 8 9 24 23 56 55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc2 : On (73/32) (37/16) :=
  endpoints (leaf 73 74 32 645042 270120 9 10 23 22 55 54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc3 : On (37/16) (19/8) :=
  endpoints (leaf 37 38 16 587632 133446 5 6 11 10 27 26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc4 : On (19/8) (305/128) :=
  endpoints (leaf 304 305 128 590043 139985 48 49 80 79 208 207 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc5 : On (305/128) (153/64) :=
  endpoints (leaf 305 306 128 593951 167586 49 50 79 78 207 206 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc6 : On (153/64) (613/256) :=
  endpoints (leaf 612 613 256 600065 181186 100 101 156 155 412 411 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc7 : On (613/256) (1227/512) :=
  endpoints (leaf 1226 1227 512 603956 187935 202 203 310 309 822 821 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc8 : On (1227/512) (307/128) :=
  endpoints (leaf 1227 1228 512 606112 194651 203 204 309 308 821 820 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc9 : On (307/128) (2457/1024) :=
  endpoints (leaf 2456 2457 1024 608410 197997 408 409 616 615 1640 1639 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc10 : On (2457/1024) (1229/512) :=
  endpoints (leaf 2457 2458 1024 609612 201334 409 410 615 614 1639 1638 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc11 : On (1229/512) (2459/1024) :=
  endpoints (leaf 2458 2459 1024 610851 204664 410 411 614 613 1638 1637 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc12 : On (2459/1024) (615/256) :=
  endpoints (leaf 2459 2460 1024 612125 207984 411 412 613 612 1637 1636 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc13 : On (615/256) (4921/2048) :=
  endpoints (leaf 4920 4921 2048 613435 209642 824 825 1224 1223 3272 3271 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc14 : On (4921/2048) (2461/1024) :=
  endpoints (leaf 4921 4922 2048 614104 211297 825 826 1223 1222 3271 3270 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc15 : On (2461/1024) (4923/2048) :=
  endpoints (leaf 4922 4923 2048 614781 212950 826 827 1222 1221 3270 3269 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc16 : On (4923/2048) (1231/512) :=
  endpoints (leaf 4923 4924 2048 615468 214601 827 828 1221 1220 3269 3268 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc17 : On (1231/512) (4925/2048) :=
  endpoints (leaf 4924 4925 2048 616164 216251 828 829 1220 1219 3268 3267 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc18 : On (4925/2048) (2463/1024) :=
  endpoints (leaf 4925 4926 2048 616869 217898 829 830 1219 1218 3267 3266 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc19 : On (2463/1024) (4927/2048) :=
  endpoints (leaf 4926 4927 2048 617584 219543 830 831 1218 1217 3266 3265 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc20 : On (4927/2048) (77/32) :=
  endpoints (leaf 4927 4928 2048 618307 221186 831 832 1217 1216 3265 3264 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc21 : On (77/32) (4929/2048) :=
  endpoints (leaf 4928 4929 2048 619040 222826 832 833 1216 1215 3264 3263 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc22 : On (4929/2048) (2465/1024) :=
  endpoints (leaf 4929 4930 2048 619782 224465 833 834 1215 1214 3263 3262 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc23 : On (2465/1024) (4931/2048) :=
  endpoints (leaf 4930 4931 2048 620533 226102 834 835 1214 1213 3262 3261 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc24 : On (4931/2048) (1233/512) :=
  endpoints (leaf 4931 4932 2048 621293 227737 835 836 1213 1212 3261 3260 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc25 : On (1233/512) (4933/2048) :=
  endpoints (leaf 4932 4933 2048 622063 229369 836 837 1212 1211 3260 3259 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc26 : On (4933/2048) (2467/1024) :=
  endpoints (leaf 4933 4934 2048 622842 231000 837 838 1211 1210 3259 3258 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc27 : On (2467/1024) (4935/2048) :=
  endpoints (leaf 4934 4935 2048 623630 232629 838 839 1210 1209 3258 3257 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc28 : On (4935/2048) (617/256) :=
  endpoints (leaf 4935 4936 2048 624428 234255 839 840 1209 1208 3257 3256 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc29 : On (617/256) (4937/2048) :=
  endpoints (leaf 4936 4937 2048 625235 235880 840 841 1208 1207 3256 3255 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc30 : On (4937/2048) (2469/1024) :=
  endpoints (leaf 4937 4938 2048 626052 237502 841 842 1207 1206 3255 3254 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc31 : On (2469/1024) (4939/2048) :=
  endpoints (leaf 4938 4939 2048 626878 239123 842 843 1206 1205 3254 3253 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc32 : On (4939/2048) (1235/512) :=
  endpoints (leaf 4939 4940 2048 627713 240741 843 844 1205 1204 3253 3252 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc33 : On (1235/512) (2471/1024) :=
  endpoints (leaf 2470 2471 1024 628558 243972 422 423 602 601 1626 1625 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc34 : On (2471/1024) (309/128) :=
  endpoints (leaf 2471 2472 1024 630277 247194 423 424 601 600 1625 1624 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc35 : On (309/128) (2473/1024) :=
  endpoints (leaf 2472 2473 1024 632034 250408 424 425 600 599 1624 1623 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc36 : On (2473/1024) (1237/512) :=
  endpoints (leaf 2473 2474 1024 633830 253615 425 426 599 598 1623 1622 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc37 : On (1237/512) (619/256) :=
  endpoints (leaf 1237 1238 512 635664 260003 213 214 299 298 811 810 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc38 : On (619/256) (1239/512) :=
  endpoints (leaf 1238 1239 512 639451 266359 214 215 298 297 810 809 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc39 : On (1239/512) (155/64) :=
  endpoints (leaf 1239 1240 512 643396 272682 215 216 297 296 809 808 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc40 : On (155/64) (621/256) :=
  endpoints (leaf 620 621 256 647502 285232 108 109 148 147 404 403 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc41 : On (621/256) (311/128) :=
  endpoints (leaf 621 622 256 656206 297654 109 110 147 146 403 402 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc42 : On (311/128) (39/16) :=
  endpoints (leaf 311 312 128 665582 322116 55 56 73 72 201 200 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc43 : On (39/16) (79/32) :=
  endpoints (leaf 78 79 32 686445 414953 14 15 18 17 50 49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc44 : On (79/32) (5/2) :=
  endpoints (leaf 79 80 32 802444 500000 15 16 17 16 49 48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc45 : On (5/2) 3 :=
  endpoints (leaf 5 6 2 987654 1090910 1 2 1 0 3 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc46 : On 3 (7/2) :=
  endpoints (leaf 6 7 2 1156801 1000000 2 3 0 1 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc47 : On (7/2) (57/16) :=
  endpoints (leaf 56 57 16 766644 357143 24 25 8 9 8 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc48 : On (57/16) (115/32) :=
  endpoints (leaf 114 115 32 666676 220395 50 51 18 19 14 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc49 : On (115/32) (29/8) :=
  endpoints (leaf 115 116 32 606388 148098 51 52 19 20 13 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc50 : On (29/8) (59/16) :=
  endpoints (leaf 58 59 16 574383 83687 26 27 10 11 6 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc51 : On (59/16) (237/64) :=
  endpoints (leaf 236 237 64 579899 124407 108 109 44 45 20 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc52 : On (237/64) (119/32) :=
  endpoints (leaf 237 238 64 592894 165704 109 110 45 46 19 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc53 : On (119/32) (239/64) :=
  endpoints (leaf 238 239 64 615300 207571 110 111 46 47 18 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc54 : On (239/64) (15/4) :=
  endpoints (leaf 239 240 64 648883 250000 111 112 47 48 17 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc55 : On (15/4) (61/16) :=
  endpoints (leaf 60 61 16 696308 425205 28 29 12 13 4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc56 : On (61/16) (31/8) :=
  endpoints (leaf 61 62 16 1142963 608871 29 30 13 14 3 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc57 : On (31/8) 4 :=
  endpoints (leaf 31 32 8 3149182 1000000 15 16 7 8 1 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private theorem Rsmall : On 2 4 :=
  splice (splice (splice arc0 (splice (splice (splice arc1 arc2) arc3) (splice (splice (splice (splice arc4 arc5) (splice (splice arc6 (splice arc7 arc8)) (splice (splice (splice arc9 arc10) (splice arc11 arc12)) (splice (splice (splice arc13 arc14) (splice arc15 arc16)) (splice (splice arc17 arc18) (splice arc19 arc20)))))) (splice (splice (splice (splice (splice (splice arc21 arc22) (splice arc23 arc24)) (splice (splice arc25 arc26) (splice arc27 arc28))) (splice (splice (splice arc29 arc30) (splice arc31 arc32)) (splice arc33 arc34))) (splice (splice (splice arc35 arc36) arc37) (splice arc38 arc39))) (splice (splice arc40 arc41) arc42))) (splice arc43 arc44)))) arc45)
    (splice arc46 (splice (splice (splice arc47 (splice arc48 arc49)) (splice arc50 (splice (splice arc51 arc52) (splice arc53 arc54)))) (splice (splice arc55 arc56) arc57)))

private theorem Fbound (n : Nat) (x : Rat) (hl : 2 ≤ x) (hr : x ≤ 4) :
    (x ≤ 3 → 0 ≤ sizeR n * F n x ∧ sizeR n * F n x ≤ 1) ∧
    (3 ≤ x → -1 ≤ sizeR n * F n x ∧ sizeR n * F n x ≤ 0) := by
  obtain ⟨a,b⟩ := Rsmall x hl hr
  have c := Rat.pow_nonneg (n := n) a
  have d := ratPowLe a b n
  rw [Lean.Grind.CommSemiring.mul_pow] at c d
  have one : (1:Rat)^n = 1 := Lean.Grind.Semiring.one_pow n
  rw [one] at d
  have h : (sizeR n : Rat)*F n x = (3-x)*((M7:Rat)^n*R x^n) := by
    unfold sizeR F
    rw [Rat.natCast_pow]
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


private theorem saddle (p : Terms) :
    (↑(coeff 0 p) : Rat) ≤ ev (-2) p ∧ (hasC p → 0 < coeff 0 p) := by
  induction p with
  | nil => simp [coeff,ev,hasC] <;> exact Rat.le_refl
  | cons t p ih =>
    obtain ⟨j,m⟩ := t
    obtain ⟨hu,hc⟩ := ih
    constructor
    · simp only [coeff,ev,Rat.natCast_add]
      by_cases e : j = 0
      · simp [e]; grind
      · have hp := Rat.mul_nonneg (Rat.natCast_nonneg (a := m))
          (Rat.zpow_nonneg (n := j) (by decide : (0:Rat) ≤ -(-2)))
        simp only [e,↓reduceIte,Rat.natCast_ofNat]; grind
    · rintro ⟨b,hb,h₁⟩
      rcases List.mem_cons.mp hb with he|he
      · cases he
        simp only [coeff,↓reduceIte]
        omega
      · exact Nat.add_pos_right _ (hc ⟨b,he,h₁⟩)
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


private theorem modelF (rev : Bool) (n : Nat) (hd : ∀ k, 0 < k → k ≤ 122*n+1 → k ∣ scaleM n) :
    ∃ C G V, 0 < C ∧ C ≤ mass n ∧ Model (scaleM n) C (kernelF rev n) G V := by
  obtain ⟨p,hp,h₁,h₂⟩ := expandF rev n
  obtain ⟨hc,he⟩ := saddle p
  obtain ⟨G,V,h⟩ := modelList _ _ hd p hp
  refine ⟨coeff 0 p,G,V,he h₁,?_,h.1,?_⟩
  · apply Rat.natCast_le_natCast.mp
    apply Rat.le_trans hc
    have atTwo : R (-2) = (↑Qmass : Rat) := by
      have h₀ : R0 (-2) = 3240000000 := by
        rw [R0,show cubic (-2) = 40 by unfold cubic; grind,show quad (-2) = 15 by unfold quad; grind]
        grind
      rw [R,h₀,show peak (-2) = 86 by unfold peak; grind]
      simp only [Qmass,Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat]
    rw [h₂ _ (by decide),kernelF,mass,Rat.natCast_mul,Rat.natCast_pow,atTwo]
    exact Rat.mul_le_mul_of_nonneg_right (by cases rev <;> simp only [Rat.natCast_ofNat] <;> grind)
      (Rat.pow_nonneg Rat.natCast_nonneg)
  · intro x y k hx hxy hk
    rw [← h₂ x (Rat.ne_of_gt hx)]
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

private def Oriented (M : Nat) (C : Rat) (f G V : Rat → Rat) : Prop :=
  (∀ v : Nat, 0 < v → v ∣ 12 → ∃ z : Int, (M:Rat)*G v = z) ∧
  ∀ x y k : Rat, 0 < x → x ≤ y → k*(y-x) = x →
    Within (k*(G y-G x) + C - f x) (V y-V x)


private theorem reverseModel {M C : Nat} {G V f : Rat → Rat} (hm : Model M C f G V) :
    Oriented M (-(C:Rat)) (fun x => -f x) (fun x => -G x) V := by
  constructor
  · intro v hv hd
    obtain ⟨z,hz⟩ := hm.1 v hv hd
    exact ⟨-z,by rw [Rat.intCast_neg]; grind⟩
  · intro x y k hx hy hk
    have h := hm.2 x y k hx hy hk
    unfold Within at *
    grind

private theorem mesh {M : Nat} {C : Rat} {G V f : Rat → Rat} (hm : Oriented M C f G V)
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

private theorem slab {M : Nat} {C : Rat} {G V f : Rat → Rat} (hm : Oriented M C f G V)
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


private def signedF (rev : Bool) (n : Nat) (x : Rat) :=
  if rev then -kernelF rev n x else kernelF rev n x

private theorem signedBound (rev : Bool) (n : Nat)
    (x : Rat) (hl : 2 ≤ x) (hr : x ≤ 4) :
    (x ≤ 3 → 0 ≤ sizeR n * signedF rev n x ∧ sizeR n * signedF rev n x ≤ 6) ∧
    (3 ≤ x → -6 ≤ sizeR n * signedF rev n x ∧ sizeR n * signedF rev n x ≤ 0) := by
  have h := Fbound n x hl hr
  cases rev
  · change (x ≤ 3 → 0 ≤ sizeR n * F n x ∧ sizeR n * F n x ≤ 6) ∧
      (3 ≤ x → -6 ≤ sizeR n * F n x ∧ sizeR n * F n x ≤ 0)
    grind
  · have hx : 0 < x := by grind
    have eq : x*(sizeR n * signedF true n x) = 12*(sizeR n * F n x) := by
      simp only [signedF,kernelF,F,↓reduceIte]
      grind
    constructor
    · intro ha
      have := h.1 ha
      exact ⟨Rat.le_of_mul_le_mul_left (by grind) hx,Rat.le_of_mul_le_mul_left (by grind) hx⟩
    · intro ha
      have := h.2 ha
      exact ⟨Rat.le_of_mul_le_mul_left (by grind) hx,Rat.le_of_mul_le_mul_left (by grind) hx⟩

private theorem makeSteps (rev : Bool) {M n : Nat} {C : Rat} {G V : Rat → Rat} (hm : Oriented M C (signedF rev n) G V)
    (δ : Rat) (hδ : 0 < δ) :
    ∃ N, 0 < N ∧ Steps N (M*C:Rat) (6*((M:Rat)/sizeR n)) δ := by
  let b := 6*((M:Rat)/sizeR n)
  have hp : 0 < (sizeR n:Rat) := Rat.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < M7))
  have hb : 0 ≤ b := Rat.mul_nonneg (by decide)
    (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hp)))
  have hbm : b*(sizeR n:Rat) = 6*M := by
    unfold b; rw [Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt hp)]
  have down : ∀ x : Rat, (2:Nat) ≤ x → x ≤ ((2:Nat):Rat)+1 → 0 ≤ M*signedF rev n x ∧ M*signedF rev n x ≤ b := by
    intro x hx hy
    obtain ⟨a,c⟩ := (signedBound rev n x (by grind) (by grind)).1 (by grind)
    have := Rat.mul_nonneg hb a
    have := Rat.mul_le_mul_of_nonneg_left c hb
    have := congrArg (fun z => z*signedF rev n x) hbm
    grind
  have up : ∀ x : Rat, (3:Nat) ≤ x → x ≤ ((3:Nat):Rat)+1 → -b ≤ M*signedF rev n x ∧ M*signedF rev n x ≤ 0 := by
    intro x hx hy
    obtain ⟨a,c⟩ := (signedBound rev n x (by grind) (by grind)).2 (by grind)
    have := Rat.mul_le_mul_of_nonneg_left a hb
    have := Rat.mul_le_mul_of_nonneg_left c hb
    have := congrArg (fun z => z*signedF rev n x) hbm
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


private theorem tailBudget (q : Nat) : (240*(122*q+1))^8 ≤ 2^(128+3*q) := by
  have first : ∀ i : Fin 101, (240*(122*i.val+1))^8 ≤ 2^(128+3*i.val) := by decide +kernel
  induction q with
  | zero => exact first ⟨0,by decide⟩
  | succ q ih =>
    by_cases h : q < 100
    · exact first ⟨q+1,by omega⟩
    have ratio : 12323^8 ≤ 8*12201^8 := Nat.le_of_lt (by decide +kernel)
    have a : 240*(122*(q+1)+1)*12201 ≤ 240*(122*q+1)*12323 := by
      rw [Nat.mul_assoc,Nat.mul_assoc,show 122*(q+1)+1 = 122*q+1+122 by omega,
        Nat.add_mul,show 12323 = 12201+122 by decide,Nat.mul_add (122*q+1) 12201]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
        (by rw [Nat.mul_comm 122]; exact Nat.mul_le_mul_right _ (by omega)) _)
    have g := Nat.pow_le_pow_left a 8
    rw [Nat.mul_pow,Nat.mul_pow (240*(122*q+1))] at g
    apply Nat.le_of_mul_le_mul_right _ (by decide +kernel : 0 < 12201^8)
    apply Nat.le_trans g
    apply Nat.le_trans (Nat.mul_le_mul ih ratio)
    rw [show 128+3*(q+1) = 128+3*q+3 by omega,Nat.pow_add 2 (128+3*q),Nat.mul_assoc]
    exact Nat.le_refl _

private theorem scaleFacts (q O : Nat) (hq : 1 ≤ q)
    (ho : O * (12*(122*q+1)) ≤ B_U7^q) :
    0 < scaleM q ∧ (∀ k, 0 < k → k ≤ 122*q+1 → k ∣ scaleM q) ∧
    12*O*scaleM q ≤ sizeR q ∧ 8*scaleM q*mass q ≤ 2^(583*q+16) := by
  have hd : lcmUpTo (122*q)^8 ≤ (2^1525)^q := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul]
    rw [show 1525*(q*2) = 25*(122*q) by omega]
    exact hanson_1806_all_N_bound _ (by omega)
  refine ⟨Nat.mul_pos (Nat.succ_pos _) (dPos _), ?_, ?_, ?_⟩
  · intro k hk hl
    unfold scaleM
    by_cases e : k = 122*q+1
    · rw [e]; exact Nat.dvd_mul_right _ _
    exact Nat.dvd_mul_left_of_dvd (clears hk (by omega)) _
  · apply (Nat.pow_le_pow_iff_left (by decide : 8 ≠ 0)).mp
    rw [scaleM,sizeR,show 12*O*((122*q+1)*lcmUpTo (122*q)) =
      O*(12*(122*q+1))*lcmUpTo (122*q) by ac_rfl,Nat.mul_pow,swapPow M7]
    apply Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left ho 8) hd)
    rw [swapPow B_U7,← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide +kernel) _
  · apply (Nat.pow_le_pow_iff_left (by decide : 8 ≠ 0)).mp
    rw [scaleM,mass,show 8*((122*q+1)*lcmUpTo (122*q))*(30*Qmass^q) =
      240*(122*q+1)*(lcmUpTo (122*q)*Qmass^q) by
        rw [show 240 = 8*30 by decide]; ac_rfl]
    rw [Nat.mul_pow,Nat.mul_pow (lcmUpTo _),swapPow Qmass]
    apply Nat.le_trans (Nat.mul_le_mul (tailBudget q) (Nat.mul_le_mul hd (Nat.le_refl _)))
    rw [← Nat.mul_pow]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (by decide +kernel : 2^1525*Qmass^8 ≤ 2^4661) q))
    rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem directedPath (L O n : Nat) (hL : O ≤ L) (hU : L ≤ 2*O)
    (hd : ∀ k, 0 < k → k ≤ 122*n+1 → k ∣ scaleM n)
    (P Q : Nat) (dir : (P = 2^L ∧ Q = 3^O) ∨ (P = 3^O ∧ Q = 2^L))
    (δ : Rat) (hδ : 0 < δ) :
    ∃ C N, 0 < C ∧ C ≤ mass n ∧ 0 < N ∧
      Near ((scaleM n:Rat)*C) (O*(-(6*((scaleM n:Rat)/sizeR n))-δ)) (O*δ) (N*Q) (N*P) := by
  rcases dir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨C,G,V,hC,hc,Hm⟩ := modelF false n hd
    obtain ⟨N,hN,Hs⟩ := makeSteps false (M := scaleM n) (C := C) (G := G) (V := V)
      (n := n) Hm δ hδ
    exact ⟨C,N,hC,hc,hN,path Hs L O N hL hU (Nat.le_refl _)⟩
  · obtain ⟨C,G,V,hC,hc,Hm⟩ := modelF true n hd
    obtain ⟨N,hN,Hs⟩ := makeSteps true (n := n) (reverseModel Hm) δ hδ
    obtain ⟨z,hz⟩ := path Hs L O N hL hU (Nat.le_refl _)
    exact ⟨C,N,hC,hc,hN,z,by grind⟩

private theorem gapCore (L O q P Q : Nat) (ho : 0 < O) (h : Q < P) (hQ : 0 < Q)
    (hL : O ≤ L) (hU : L ≤ 2*O)
    (dir : (P = 2^L ∧ Q = 3^O) ∨ (P = 3^O ∧ Q = 2^L))
    (hd₀ : 1 ≤ q) (cap : O * (12*(122*q+1)) ≤ B_U7^q) :
    P ≤ 2^(583*q+16)*(P-Q) := by
  let n := q
  let a := 583*q+16
  let A := 2^a
  obtain ⟨hm,hd,hb,hw⟩ := scaleFacts q O hd₀ cap
  have hP := Nat.lt_trans hQ h
  have hp' := Rat.natCast_pos.mpr hP
  have ho' := Rat.natCast_pos.mpr ho
  let δ : Rat := (4*P*O:Rat)⁻¹
  have hpos : 0 < (4*P*O:Rat) := Rat.mul_pos (Rat.mul_pos (by decide) hp') ho'
  have hδ : 4*(P:Rat)*(O*δ) = 1 := by
    rw [← Rat.mul_assoc]; exact Rat.mul_inv_cancel _ (Rat.ne_of_gt hpos)
  obtain ⟨C,N,hC,hc,hN,z,hz⟩ := directedPath L O n hL hU
    hd P Q dir δ (Rat.inv_pos.mpr hpos)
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
  have hs' : 0 < (sizeR n:Rat) := Rat.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < M7))
  have scale : 2*(O:Rat)*(6*((scaleM n:Rat)/sizeR n)) ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ hs'
    rw [Rat.mul_assoc,Rat.mul_assoc 6,Rat.div_mul_cancel (Rat.ne_of_gt hs'),Rat.one_mul]
    change (↑(12:Nat):Rat)*O*scaleM n ≤ sizeR n at hb'
    grind
  have hA : 2 ≤ A := Nat.pow_le_pow_right (i := 1) (by decide : 0 < 2) (by unfold a; omega)
  exact noInteger P Q A ((scaleM n:Rat)*C) _ δ O _ z
    (Rat.natCast_le_natCast.mpr (show 1 ≤ P from hP)) (Rat.natCast_pos.mpr hQ)
    (Rat.natCast_le_natCast.mpr hA) hw₀ (by change 8*((scaleM n:Rat)*C) ≤ (2^a:Nat); grind)
    scale hδ hf' hK hz

theorem r7_peak_killed_power_gap :
  ∀ (w : Word) (q : Nat),
    Valid w → w.length ≤ E w → D w ≠ 0 →
    1 ≤ q →
    w.length ≤ B_U7 ^ q / (12 * (122 * q + 1)) →
    M w ≤ 2 ^ (583 * q + 16) * (D w).natAbs
 := by
  intro w q hv hL hn hd cap
  have hc := (Nat.le_div_iff_mul_le (by omega : 0 < 12*(122*q+1))).mp cap
  have ho : 0 < w.length := List.length_pos_iff.mpr hv.1
  have eq : D w = (↑(2^E w : Nat):Int) - ↑(3^w.length : Nat) := by
    simp [D]
  rw [eq] at hn ⊢
  unfold M
  rcases Nat.lt_or_ge (3^w.length) (2^E w) with h|h
  · rw [Nat.max_eq_left (Nat.le_of_lt h),
      show ((↑(2^E w : Nat):Int)-↑(3^w.length : Nat)).natAbs = 2^E w-3^w.length by omega]
    by_cases ht : E w ≤ 2*w.length
    · exact gapCore _ _ q _ _ ho h (Nat.pow_pos (by decide)) hL ht (.inl ⟨rfl,rfl⟩) hd hc
    have big : 3^w.length*2 ≤ 2^E w := by
      apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _))
      rw [← Nat.pow_mul,← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (i := 1) (by decide : 0 < 2) (show 1 ≤ 583*q+16 by omega)))
    omega
  · have hh : 2^E w < 3^w.length := by omega
    rw [Nat.max_eq_right h,
      show ((↑(2^E w : Nat):Int)-↑(3^w.length : Nat)).natAbs = 3^w.length-2^E w by omega]
    have ht : E w ≤ 2*w.length := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      rw [Nat.pow_mul]; exact Nat.le_trans h (Nat.pow_le_pow_left (by decide) _)
    exact gapCore _ _ q _ _ ho hh (Nat.pow_pos (by decide)) hL ht (.inr ⟨rfl,rfl⟩) hd hc

private def Positive (w : Word) := ∀ e ∈ w, 0 < e

private theorem tailPos {e : Nat} {t : Word} (h : Positive (e :: t)) : Positive t :=
  fun a ha => h a (List.mem_cons_of_mem _ ha)

@[simp] private theorem lenRot (w : Word) (j : Nat) : (rot w j).length = w.length := by
  simp [rot]; omega

private theorem eCat (u v : Word) : E (u ++ v) = E u + E v := List.sum_append

@[simp] private theorem eRot (w : Word) (j : Nat) : E (rot w j) = E w := by
  rw [rot,eCat,Nat.add_comm,← eCat,List.take_append_drop]

private theorem posRot {w : Word} (p : Positive w) (j : Nat) : Positive (rot w j) := by
  intro a ha
  exact p a ((List.mem_append.mp ha).elim List.mem_of_mem_drop List.mem_of_mem_take)

private theorem bCat (u v : Word) : B (u ++ v) = 3^v.length * B u + 2^E u * B v := by
  induction u with
  | nil => simp [B,E]
  | cons a u ih =>
    rw [List.cons_append,B,B,ih,List.length_append,Nat.pow_add,
        show E (a::u) = a + E u from List.sum_cons,Nat.pow_add]
    grind

private theorem bPos {w : Word} (h : w ≠ []) : 0 < B w := by
  cases w with
  | nil => contradiction
  | cons a t => exact Nat.add_pos_left (Nat.pow_pos (by decide : 0 < 3)) _

private theorem walkEq {w : Word} {d : Int} {x y : Nat} (h : Walk d w x y) :
    (2:Int)^E w * y = 3^w.length * (x:Int) + d * B w := by
  induction w generalizing x with
  | nil => simp [Walk] at h; simp [h,B,E]
  | cons a t ih =>
    obtain ⟨z,_,hz,ht⟩ := h
    rw [show E (a::t) = a + E t from List.sum_cons, Int.pow_add,Int.mul_assoc,ih ht,
      List.length_cons,Int.pow_succ,B,Int.natCast_add,Int.natCast_mul,
      Int.natCast_pow,Int.natCast_pow]
    grind

private theorem walkCat (u v : Word) (d : Int) (x y : Nat) (hx : OddPos x) :
    Walk d (u++v) x y ↔ ∃ z, OddPos z ∧ Walk d u x z ∧ Walk d v z y := by
  induction u generalizing x with
  | nil =>
    simp only [List.nil_append,Walk]
    constructor
    · exact fun h => ⟨x,hx,rfl,h⟩
    · rintro ⟨z,_,rfl,h⟩; exact h
  | cons e u ih =>
    constructor
    · rintro ⟨a,ha,eq,h⟩
      obtain ⟨z,hz,hu,hv⟩ := (ih a ha).mp h
      exact ⟨z,hz,⟨a,ha,eq,hu⟩,hv⟩
    · rintro ⟨z,hz,⟨a,ha,eq,hu⟩,hv⟩
      exact ⟨a,ha,eq,(ih a ha).mpr ⟨z,hz,hu,hv⟩⟩

private theorem cycleEq {d : Int} {w : Word} {x : Nat} (h : Walk d w x x) :
    D w * x = d * B w := by
  rw [D,Int.sub_mul,walkEq h]; omega

private theorem cutDvd {w : Word} {d : Int} (cy : Cycle d w) (j : Nat) :
    D w ∣ d * B (rot w j) := by
  obtain ⟨_,x,hx,h⟩ := cy
  obtain ⟨z,hz,hu,hv⟩ := (walkCat (w.take j) (w.drop j) d x x hx).mp (by simpa)
  have hc : Walk d (rot w j) z z :=
    (walkCat _ _ _ _ _ hz).mpr ⟨x,hx,hv,hu⟩
  refine ⟨z,?_⟩
  simpa [D] using (cycleEq hc).symm

private theorem oddThree (n : Nat) : 3^n % 2 = 1 := by
  rw [Nat.pow_mod]; simp

private theorem evenTwo {n : Nat} (hn : 0 < n) : 2^n % 2 = 0 := by
  cases n with
  | zero => contradiction
  | succ n => rw [Nat.pow_succ,Nat.mul_mod_left]

private theorem gapOdd {w : Word} (h : Valid w) : (D w).natAbs % 2 = 1 := by
  have hp : 0 < E w := by
    obtain ⟨hne,p⟩ := h
    cases w with
    | nil => contradiction
    | cons a t => exact Nat.add_pos_left (p a (by simp)) _
  have he := evenTwo hp
  have ho := oddThree w.length
  rw [D,show (2:Int)^E w = ↑(2^E w : Nat) by rw [Int.natCast_pow]; rfl,
    show (3:Int)^w.length = ↑(3^w.length : Nat) by rw [Int.natCast_pow]; rfl]
  omega

private theorem copTwo {n : Nat} (h : n % 2 = 1) : Nat.Coprime n 2 := by
  show n.gcd 2 = 1
  rw [Nat.gcd_comm,Nat.gcd_rec,h]; decide

private theorem stripTwo {w : Word} (h : Valid w) (e : Nat) {z : Int}
    (hd : D w ∣ (2:Int)^e * z) : D w ∣ z := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_pow] at hd
  exact Int.natAbs_dvd_natAbs.mp (((copTwo (gapOdd h)).pow_right e).dvd_of_dvd_mul_left hd)

private theorem factor_collision_divisibility :
  ∀ (d : Int) (w v u₁ u₂ : Word) (i j : Nat), Cycle d w →
    i < w.length → j < w.length →
    rot w i = v ++ u₁ → rot w j = v ++ u₂ →
    D w ∣ d * ((B u₁ : Int) - (B u₂ : Int))
 := by
  intro d w v u₁ u₂ i j cy _ _ hi hj
  have hl : u₁.length = u₂.length := by
    have h₁ := congrArg List.length hi
    have h₂ := congrArg List.length hj
    simp only [lenRot,List.length_append] at h₁ h₂
    omega
  have hd := Int.dvd_sub (cutDvd cy i) (cutDvd cy j)
  rw [hi,hj,bCat,bCat,hl] at hd
  apply stripTwo cy.1 (E v)
  have eq : (2:Int)^E v * (d * ((B u₁ : Int) - B u₂)) =
      d * ↑(3^u₂.length * B v + 2^E v * B u₁ : Nat) -
      d * ↑(3^u₂.length * B v + 2^E v * B u₂ : Nat) := by
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
    grind
  rw [eq]; exact hd

-- Counting with multiplicities allowed in the covering list.
private theorem countCover {α : Type} [DecidableEq α] (f : Nat → α) (n : Nat)
    (xs : List α) (mem : ∀ i, i < n → f i ∈ xs)
    (inj : ∀ i j, i < n → j < n → f i = f j → i = j) : n ≤ xs.length := by
  induction n generalizing xs with
  | zero => omega
  | succ n ih =>
    have h := ih (xs.erase (f n)) (fun i hi =>
      (List.mem_erase_of_ne (show f i ≠ f n from fun e =>
        (Nat.ne_of_lt hi) (inj i n (by omega) (by omega) e))).mpr (mem i (by omega)))
      (fun i j hi hj => inj i j (by omega) (by omega))
    have hm := mem n (by omega)
    have hx : xs ≠ [] := by intro e; simp [e] at hm
    rw [List.length_erase_of_mem hm] at h
    have : 0 < xs.length := by cases xs <;> simp_all
    omega

private theorem summand {n r s L b : Nat} (hn : 0 < n) (hr : r ≤ n)
    (h : n*s ≤ L*r + n*b) :
    3^(n-r) * 2^s ≤ 2^b * max (2^L) (3^n) := by
  let m := max (2^L) (3^n)
  apply Nat.le_of_not_gt
  intro bad
  apply Nat.not_lt_of_ge _ (Nat.pow_lt_pow_left bad (Nat.ne_of_gt hn))
  calc
    (3^(n-r) * 2^s)^n = (3^n)^(n-r) * 2^(n*s) := by
      rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,
        Nat.mul_comm (n-r) n,Nat.mul_comm s n]
    _ ≤ m^(n-r) * 2^(L*r+n*b) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_max_right _ _) _)
        (Nat.pow_le_pow_right (by decide) h)
    _ = m^(n-r) * ((2^L)^r * (2^b)^n) := by
      rw [Nat.pow_add,Nat.pow_mul,Nat.mul_comm n b,Nat.pow_mul]
    _ ≤ m^(n-r) * (m^r * (2^b)^n) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_max_left _ _) _))
    _ = (2^b * m)^n := by
      rw [← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel hr,Nat.mul_pow,Nat.mul_comm]

private theorem prefixBound {w : Word} {b j : Nat} (bal : Balanced w b)
    (hj : j < w.length) (r : Nat) (hr : r ≤ w.length) :
    3^(w.length-r+1) * B ((rot w j).take r) ≤ r * 2^b * M w := by
  induction r with
  | zero => simp [B]
  | succ r ih =>
    have hlt : r < (rot w j).length := by rw [lenRot]; omega
    have h₁ := ih (by omega)
    have h₂ : 3^(w.length-r) * 2^E ((rot w j).take r) ≤ 2^b * M w :=
      summand (by omega) (by omega) (bal j r hj (by omega))
    rw [List.take_succ_eq_append_getElem hlt,bCat,show w.length-r.succ+1 = w.length-r by omega]
    simp only [List.length_cons,List.length_nil,B,Nat.pow_zero,Nat.mul_zero,
      Nat.add_zero,Nat.mul_one]
    rw [Nat.mul_add,← Nat.mul_assoc,← Nat.pow_succ,Nat.succ_mul,Nat.add_mul]
    exact Nat.add_le_add h₁ h₂

private theorem balanced_factor_collision_bound :
  ∀ (w : Word) (b k j : Nat), Valid w → Balanced w b →
    k ≤ w.length → j < w.length →
    3 ^ (k + 1) * B ((rot w j).take (w.length - k)) ≤
      (w.length - k) * 2 ^ b * M w
 := by
  intro w b k j _ bal hk hj
  have h := prefixBound bal hj (w.length-k) (by omega)
  rw [show w.length-(w.length-k) = k by omega] at h
  exact h

private theorem dropRot {w : Word} {i k : Nat} (hi : i < w.length) (hk : k ≤ w.length) :
    ∃ j, j < w.length ∧ (rot w i).drop k = (rot w j).take (w.length-k) := by
  by_cases h : i+k < w.length
  · refine ⟨i+k,h,?_⟩
    rw [rot,rot,List.drop_append_of_le_length (by rw [List.length_drop]; omega),
      List.drop_drop,List.take_append,
      List.take_of_length_le (l := w.drop (i+k)) (i := w.length-k) (by rw [List.length_drop]; omega),
      List.length_drop,List.take_take,Nat.min_eq_left (by omega),
      show w.length-k-(w.length-(i+k)) = i by omega]
  · let j := k - (w.length-i)
    have hj : j ≤ i := by unfold j; omega
    refine ⟨j,by omega,?_⟩
    rw [rot,rot,List.drop_append,List.drop_eq_nil_of_le (by rw [List.length_drop]; omega),
      List.nil_append,List.length_drop,List.drop_take,
      List.take_append_of_le_length (by rw [List.length_drop]; unfold j; omega),
      show i - (k-(w.length-i)) = w.length-k by omega]

-- At fixed length and total, each non-final letter is the valuation of a
-- nonzero multiple of the odd numerator of the remaining suffix.
private theorem oddB {w : Word} (p : Positive w) (h : w ≠ []) : B w % 2 = 1 := by
  cases w with
  | nil => contradiction
  | cons a t =>
    have he := evenTwo (p a (by simp))
    rw [B,Nat.add_mod,Nat.mul_mod,he,oddThree]; simp

private theorem valuationLe {a b u v : Nat} (hv : v%2 = 1)
    (h : 2^a * u = 2^b * v) : a ≤ b := by
  apply Nat.le_of_not_gt
  intro hlt
  rw [← Nat.sub_add_cancel (Nat.le_of_lt hlt),Nat.pow_add,Nat.mul_comm _ (2^b),
    Nat.mul_assoc] at h
  have e := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) h
  rw [← e,Nat.mul_mod,evenTwo (by omega)] at hv
  simp at hv

private theorem bInj {x y : Word} (px : Positive x) (py : Positive y)
    (hl : x.length = y.length) (he : E x = E y) (hb : B x = B y) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a x ih =>
    cases y with
    | nil => contradiction
    | cons b y =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      rw [B,B,hl] at hb
      have eq := Nat.add_left_cancel hb
      rw [show E (a::x) = a+E x from List.sum_cons,
        show E (b::y) = b+E y from List.sum_cons] at he
      by_cases hx : x = []
      · subst x
        have hy : y = [] := by cases y <;> simp_all
        subst y
        rw [show a=b by omega]
      have hy : y ≠ [] := by intro h; subst y; simp_all
      have ab := Nat.le_antisymm (valuationLe (oddB (tailPos py) hy) eq)
        (valuationLe (oddB (tailPos px) hx) eq.symm)
      subst b
      exact congrArg (List.cons a) (ih (tailPos px) (tailPos py) hl (Nat.add_left_cancel he)
        (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) eq))

private theorem nonzeroOffset {w : Word} {d : Int} (cy : Cycle d w) : d ≠ 0 := by
  intro e
  have h := gapOdd cy.1
  obtain ⟨_,x,hx,hw⟩ := cy
  have eq := cycleEq hw
  rw [e,Int.zero_mul,Int.mul_eq_zero] at eq
  have := hx.1
  omega

private theorem tailSize {w : Word} {d : Int} {b k K i : Nat} (cy : Cycle d w)
    (bal : Balanced w b) (hk : k ≤ w.length) (hi : i < w.length)
    (gap : M w ≤ 2^K * (D w).natAbs)
    (cut : d.natAbs * w.length * 2^(b+K) ≤ 3^(k+1)) :
    d.natAbs * B ((rot w i).drop k) ≤ (D w).natAbs := by
  obtain ⟨j,hj,e⟩ := dropRot hi hk
  rw [e]
  have h := balanced_factor_collision_bound w b k j cy.1 bal hk hj
  let u := (rot w j).take (w.length-k)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := k+1) (by decide : 0 < 3))
  calc
    3^(k+1) * (d.natAbs * B u) = d.natAbs * (3^(k+1) * B u) := by
      rw [← Nat.mul_assoc,Nat.mul_comm (3^(k+1)),Nat.mul_assoc]
    _ ≤ d.natAbs * ((w.length-k) * 2^b * M w) := Nat.mul_le_mul_left _ h
    _ ≤ d.natAbs * (w.length * 2^b * (2^K * (D w).natAbs)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) gap)
    _ = d.natAbs * w.length * 2^(b+K) * (D w).natAbs := by
      simp only [Nat.pow_add,Nat.mul_assoc]
    _ ≤ 3^(k+1) * (D w).natAbs := Nat.mul_le_mul_right _ cut

private theorem closeTails {d g : Int} {u v : Nat} (hd : d ≠ 0) (hu : 0 < u) (hv : 0 < v)
    (su : d.natAbs * u ≤ g.natAbs) (sv : d.natAbs * v ≤ g.natAbs)
    (div : g ∣ d * ((u:Int)-v)) : u = v := by
  have lt : (d * ((u:Int)-v)).natAbs < g.natAbs := by
    rw [Int.natAbs_mul]
    have pos := Int.natAbs_pos.mpr hd
    by_cases h : u ≤ v
    · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) pos) sv
    · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) pos) su
  have eq := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs div lt
  have := (Int.mul_eq_zero.mp eq).resolve_left hd
  omega

theorem positive_entropy_gap_bridge :
  ∀ (d : Int) (w : Word) (C lamNum lamDen b0 c0Num c0Den k K : Nat),
    Cycle d w → Primitive w →
    LogBalanced w b0 c0Num c0Den →
    ExpComplexity w C lamNum lamDen →
    1 ≤ k → k < w.length →
    M w ≤ 2 ^ K * (D w).natAbs →
    (d.natAbs * w.length * 2 ^ (b0 + K)) ^ c0Den * w.length ^ c0Num ≤
      3 ^ (c0Den * (k + 1)) →
    w.length * lamDen ^ k ≤ C * lamNum ^ k
 := by
  intro d w C num den b₀ α β k K cy prim logb exp hk hlt gap scale
  obtain ⟨hβ,b,bal,hb⟩ := logb
  have cut : d.natAbs * w.length * 2^(b+K) ≤ 3^(k+1) := by
    apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hβ)).mp
    rw [Nat.mul_comm β (k+1),Nat.pow_mul] at scale
    apply Nat.le_trans _ scale
    simp only [Nat.pow_add,Nat.mul_pow,← Nat.pow_mul]
    rw [Nat.mul_comm β b,Nat.mul_comm β b₀] at hb
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right (2^(K*β)) hb))
    exact Nat.le_of_eq (by ac_rfl)
  obtain ⟨vs,hle,mem⟩ := exp.2 k hk hlt
  apply Nat.le_trans _ hle
  apply Nat.mul_le_mul_right
  -- An equal factor forces equal tails, so the cover contains at least one entry per cut.
  apply countCover (fun i => (rot w i).take k) _ vs mem
  intro i j hi hj same
  let v := (rot w i).take k
  let x := (rot w i).drop k
  let y := (rot w j).drop k
  have a : rot w i = v ++ x := (List.take_append_drop _ _).symm
  have b' : rot w j = v ++ y := by
    unfold v y
    rw [same,List.take_append_drop]
  have dx : x ≠ [] := by
    intro e
    have h : x.length = w.length-k := by simp [x]
    rw [e,List.length_nil] at h; omega
  have dy : y ≠ [] := by
    intro e
    have h : y.length = w.length-k := by simp [y]
    rw [e,List.length_nil] at h; omega
  have eq := closeTails (nonzeroOffset cy) (bPos dx) (bPos dy)
    (tailSize cy bal (Nat.le_of_lt hlt) hi gap cut)
    (tailSize cy bal (Nat.le_of_lt hlt) hj gap cut)
    (factor_collision_divisibility d w v x y i j cy hi hj a b')
  have px : Positive x := fun e he => posRot cy.1.2 i e (List.mem_of_mem_drop he)
  have py : Positive y := fun e he => posRot cy.1.2 j e (List.mem_of_mem_drop he)
  have ex : E x = E y := by
    have e := (eRot w i).trans (eRot w j).symm
    rw [a,b',eCat,eCat] at e
    exact Nat.add_left_cancel e
  have xy := bInj px py (by simp [x,y]) ex eq
  exact prim i j hi hj (by rw [a,b',xy])

private theorem lengthLeSum (w : Word) (h : Positive w) : w.length ≤ E w := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons e w ih =>
    have := ih (tailPos h)
    have := h e (by simp)
    rw [List.length_cons,show E (e::w) = e+E w from List.sum_cons]
    omega

private def toll (c a q : Nat) := c*(a*q+1)
private theorem tollStep (c a q : Nat) : toll c a (q+1) = toll c a q + c*a := by
  unfold toll
  rw [Nat.mul_succ a q,show a*q+a+1 = a*q+1+a by omega,Nat.mul_add c (a*q+1)]

private theorem tollRatio {c a q x y : Nat} (hc : 0 < c)
    (h : x*toll c a (q+1) ≤ y*toll c a q) (i : Nat) :
    x*toll c a (q+i+1) ≤ y*toll c a (q+i) := by
  have le : x ≤ y := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < toll c a q from Nat.mul_pos hc (Nat.succ_pos _))
    apply Nat.le_trans _ h
    rw [tollStep]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [tollStep c a (q+i.succ),Nat.mul_add x]
    rw [show q+i.succ = q+i+1 from rfl,tollStep c a (q+i),Nat.mul_add y]
    rw [tollStep c a (q+i)] at ih
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ le)

private theorem stepOver {C p r k t b q x y : Nat} (hx : 0 < x) (hr : r ≤ p)
    (h : (C*p^k + r^k)*x ≤ b^q*r^k) (g : p^t*y ≤ b*r^t*x) :
    (C*p^(k+t) + r^(k+t))*y ≤ b^(q+1)*r^(k+t) := by
  rw [Nat.pow_add,Nat.pow_add,Nat.pow_succ]
  apply Nat.le_of_mul_le_mul_right _ hx
  calc
    _ ≤ (C*(p^k*p^t)+r^k*p^t)*y*x := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr t)) _))
    _ = ((C*p^k+r^k)*x)*(p^t*y) := by rw [← Nat.mul_assoc C,← Nat.add_mul]; ac_rfl
    _ ≤ (b^q*r^k)*(b*r^t*x) := Nat.mul_le_mul h g
    _ = _ := by ac_rfl

private theorem threshold {o b u s t q α β : Nat} (ho : o ≤ b^q) :
    (u*o*2^(t+(s*q)))^β * o^α ≤
      (u*2^t)^β * (2^(s*β)*b^(β+α))^q := by
  rw [Nat.pow_add,show u*o*(2^t*2^(s*q)) = (u*2^t)*2^(s*q)*o by ac_rfl,
    Nat.mul_pow,Nat.mul_assoc ((u*2^t*2^(s*q))^β),← Nat.pow_add o]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ho (β+α)))
  rw [Nat.mul_pow (u*2^t),swapPow b q, Nat.mul_pow (2^(s*β)),Nat.pow_mul 2 s q,
    Nat.pow_mul 2 s β,swapPow (2^s) q β,Nat.mul_assoc]
  exact Nat.le_refl _

theorem uniform_overlapping_chain_cutoff :
  ∀ (d : Int) (w : Word)
    (C lamNum lamDen b0 c0Num c0Den B_U aU cU kSlope kConst q0 kStart kNext dk : Nat),
    Cycle d w → Primitive w →
    LogBalanced w b0 c0Num c0Den →
    ExpComplexity w C lamNum lamDen →
    1 ≤ C → 0 < lamDen → lamDen < lamNum →
    0 < c0Den → 1 ≤ aU → 1 ≤ cU → 1 ≤ q0 → 1 ≤ kStart → 1 ≤ kNext → 1 ≤ dk →
    -- Universal power-gap boxes for all q ≥ q0:
    (∀ q : Nat, q0 ≤ q →
      w.length ≤ B_U ^ q / (cU * (aU * q + 1)) →
      M w ≤ 2 ^ (kSlope * q + kConst) * (D w).natAbs) →
    -- Growth of U(q) (ensuring U(q+1) ≥ 2 * U(q) and U(q0) > dk):
    4 * (cU * (aU * 2 + 1)) ≤ B_U →
    dk < B_U ^ q0 / (cU * (aU * q0 + 1)) →
    -- Threshold bounds at q0 and q0 + 1, plus +1 step increment dk:
    (d.natAbs * 2 ^ (b0 + kConst)) ^ c0Den *
      (2 ^ (kSlope * c0Den) * B_U ^ (c0Den + c0Num)) ^ q0 ≤
      3 ^ (c0Den * (kStart + 1)) →
    (d.natAbs * 2 ^ (b0 + kConst)) ^ c0Den *
      (2 ^ (kSlope * c0Den) * B_U ^ (c0Den + c0Num)) ^ (q0 + 1) ≤
      3 ^ (c0Den * (kNext + 1)) →
    2 ^ (kSlope * c0Den) * B_U ^ (c0Den + c0Num) ≤ 3 ^ (c0Den * dk) →
    -- Unfloored base overlap at q0 & monotonic +1 ratio step:
    kNext ≤ B_U ^ q0 / (cU * (aU * q0 + 1)) →
    (C * lamNum ^ kNext + lamDen ^ kNext) * (cU * (aU * q0 + 1)) ≤
      B_U ^ q0 * lamDen ^ kNext →
    lamNum ^ dk * (cU * (aU * (q0 + 1) + 1)) ≤
      B_U * lamDen ^ dk * (cU * (aU * q0 + 1)) →
    -- Unfloored effective period cutoff at q0:
    w.length ≤ kStart ∨ w.length * lamDen ^ kStart ≤ C * lamNum ^ kStart
 := by
  intro d w C p r b₀ α β b a c s t q₀ k₀ k₁ j cy pr bal exp _ hr hp _ ha hc hq hk₀ hk₁ hj
    gap big jump fit₀ fit₁ step size base ratio
  let U (q : Nat) := b^q / toll c a q
  let A := (d.natAbs*2^(b₀+t))^β
  let G := 2^(s*β)*b^(β+α)
  let Fits (q k : Nat) := A*G^q ≤ 3^(β*(k+1))
  have pos (q : Nat) : 0 < toll c a q := Nat.mul_pos hc (Nat.succ_pos _)
  have box (q k : Nat) (ql : q₀ ≤ q) (kl : 1 ≤ k) (fit : Fits q k)
      (inside : w.length ≤ U q) (long : k < w.length) :
      w.length*r^k ≤ C*p^k := by
    apply positive_entropy_gap_bridge d w C p r b₀ α β k (s*q+t) cy pr bal exp kl long
      (gap q ql inside)
    rw [show b₀+(s*q+t) = b₀+t+s*q by omega]
    exact Nat.le_trans (threshold (Nat.le_trans inside (Nat.div_le_self _ _))) fit
  have grow (q : Nat) (ql : q₀ ≤ q) : 2*U q ≤ U (q+1) := by
    have four : 4 ≤ b := Nat.le_trans (Nat.le_mul_of_pos_right 4 (pos 2)) big
    have ca : c*a ≤ toll c a q := Nat.mul_le_mul_left _ (Nat.le_trans
      (Nat.le_mul_of_pos_right a (by omega : 0 < q)) (Nat.le_add_right _ _))
    have le : 2*toll c a (q+1) ≤ toll c a q*b := by
      apply Nat.le_trans _ (Nat.mul_le_mul_left _ four)
      rw [tollStep]; omega
    apply (Nat.le_div_iff_mul_le (pos _)).mpr
    rw [Nat.pow_succ,show 2*U q*toll c a (q+1) = U q*(2*toll c a (q+1)) by ac_rfl]
    apply Nat.le_trans (Nat.mul_le_mul_left _ le)
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  by_cases short : w.length ≤ k₀
  · exact .inl short
  right
  by_cases start : w.length ≤ U q₀
  · exact box _ _ (Nat.le_refl _) hk₀ fit₀ start (by omega)
  have chain (i : Nat) :
      i < U (q₀+i) ∧ j < U (q₀+i) ∧ U (q₀+i) < w.length ∧
      ∃ k, 1 ≤ k ∧ k ≤ U (q₀+i) ∧ Fits (q₀+i+1) k ∧
      (C*p^k+r^k)*toll c a (q₀+i) ≤ b^(q₀+i)*r^k := by
    induction i with
    | zero =>
      change j < U q₀ at jump
      exact ⟨Nat.lt_trans (show 0 < j from hj) jump,jump,Nat.lt_of_not_ge start,k₁,hk₁,size,fit₁,base⟩
    | succ i ih =>
      obtain ⟨hi,ji,lo,k,kl,ku,f,h⟩ := ih
      let q := q₀+i
      have gr := grow (q₀+i) (by omega)
      have out : U (q₀+i+1) < w.length := by
        apply Nat.lt_of_not_ge
        intro hin
        have v := box (q₀+i+1) k (by omega) kl f hin (by omega)
        have lt : w.length+1 ≤ U (q₀+i) := by
          apply (Nat.le_div_iff_mul_le (pos _)).mpr
          apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := k) hr)
          rw [Nat.mul_right_comm (w.length+1),Nat.succ_mul]
          exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right v _)) h
        omega
      rw [show q₀+i.succ = q₀+i+1 from rfl]
      refine ⟨by omega,by omega,out,k+j,by omega,by omega,?_,?_⟩
      · change A*G^(q+1+1) ≤ 3^(β*(k+j+1))
        rw [Nat.pow_succ G,← Nat.mul_assoc,show k+j+1 = k+1+j by omega,
          Nat.mul_add β (k+1),Nat.pow_add 3]
        exact Nat.mul_le_mul f step
      · exact stepOver (pos _) (Nat.le_of_lt hp) h (tollRatio (q := q₀) (a := a) hc ratio i)
  obtain ⟨h,_,g,_⟩ := chain w.length
  omega

/-- Nontrivial Baker-free & PNT-free block-9 positive-entropy effective cutoff
    (`C = 36, lam = 1081/1000, b0 = 2, c0 = 0, |d| = 1`, `q0 = 862`, `k(q0) = 341325`,
    38,359-bit cutoff), covering ALL primitive circular words in `{(122)^3, (212)^3}*`. -/
theorem block9_positive_entropy_cutoff :
  ∀ w : Word,
    Cycle 1 w → Primitive w →
    Balanced w 2 →
    ExpComplexity w 36 1081 1000 →
    w.length * 1000 ^ 341325 ≤ 36 * 1081 ^ 341325
 := by
  intro w cy pr bal exp
  have logb : LogBalanced w 2 0 1 := ⟨by decide,2,bal,by simp⟩
  have dn : D w ≠ 0 := by
    have := gapOdd cy.1
    intro e; rw [e] at this; contradiction
  have gap (q : Nat) (hq : 862 ≤ q) :=
    r7_peak_killed_power_gap w q cy.1 (lengthLeSum w cy.1.2) dn (by omega)
  have h := uniform_overlapping_chain_cutoff 1 w 36 1081 1000 2 0 1 B_U7 122 12 583 16
    862 341325 341720 396 cy pr logb exp (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) gap
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact h.elim (fun le => Nat.le_trans (Nat.mul_le_mul_right _ le)
    (by decide +kernel : 341325*1000^341325 ≤ 36*1081^341325)) id

/-- Bonus critic lemma: every nonempty word over `{[1,2,2], [2,1,2]}` has no positive `3n+1` cycle
    (exact 3-step transition `32y = 27x + B`, `B ∈ {23, 29}`, forcing `x mod 32 ∈ {11, 25}`
    and max boundary `X ≤ 5 < 11`). -/
inductive Tile122_212 : Word → Prop
  | nil : Tile122_212 []
  | consA {w : Word} : Tile122_212 w → Tile122_212 (1 :: 2 :: 2 :: w)
  | consB {w : Word} : Tile122_212 w → Tile122_212 (2 :: 1 :: 2 :: w)

-- Each individual tile strictly decreases its boundary value, so no
-- choice of a maximum or cyclic reindexing is needed.
private theorem tileDrop {x y : Nat}
    (h : 32*y = 27*x+23 ∨ 32*y = 27*x+29) : y < x := by
  have res : x%32 = 11 ∨ x%32 = 25 := by omega
  omega

private theorem tileWalk {w : Word} (hw : Tile122_212 w) {x y : Nat} (h : Walk 1 w x y) :
    y < x ∨ (w = [] ∧ x = y) := by
  induction hw generalizing x with
  | nil => exact .inr ⟨rfl,h⟩
  | consA _ ih =>
    obtain ⟨a,_,ha,b,_,hb,z,_,hz,rest⟩ := h
    have tr : 32*z = 27*x+23 := by
      simp only [Int.reducePow] at ha hb hz
      omega
    have := tileDrop (.inl tr)
    have := ih rest
    left; omega
  | consB _ ih =>
    obtain ⟨a,_,ha,b,_,hb,z,_,hz,rest⟩ := h
    have tr : 32*z = 27*x+29 := by
      simp only [Int.reducePow] at ha hb hz
      omega
    have := tileDrop (.inr tr)
    have := ih rest
    left; omega

theorem no_tile122_212_cycle :
    ∀ w : Word, Tile122_212 w → w ≠ [] → ¬ Cycle 1 w := by
  rintro w hw ne ⟨_,x,_,h⟩
  exact (tileWalk hw h).elim (Nat.lt_irrefl x) (fun e => ne e.1)

/-- Block-9 generators `(122)^3` and `(212)^3` for the positive-entropy subshift
    `{(122)^3, (212)^3}*` (`h_top = 1/9 ≈ 0.1111` bits/odd-step). -/
def block9A : Word := [1, 2, 2, 1, 2, 2, 1, 2, 2]
def block9B : Word := [2, 1, 2, 2, 1, 2, 2, 1, 2]

/-- Membership in the block-9 language `{(122)^3, (212)^3}*`. -/
inductive Block9Word : Word → Prop
  | nil : Block9Word []
  | consA {w : Word} : Block9Word w → Block9Word (block9A ++ w)
  | consB {w : Word} : Block9Word w → Block9Word (block9B ++ w)

private theorem blockCat {u v : Word} (hu : Block9Word u) (hv : Block9Word v) :
    Block9Word (u++v) := by
  induction hu with
  | nil => exact hv
  | consA _ ih => rw [List.append_assoc]; exact .consA ih
  | consB _ ih => rw [List.append_assoc]; exact .consB ih

private theorem doubleCut (w : Word) (j r : Nat) (hj : j ≤ w.length) (hr : r ≤ w.length) :
    (rot w j).take r = ((w++w).drop j).take r := by
  rw [List.drop_append_of_le_length hj,rot,List.take_append,List.take_append,
    List.take_take,List.length_drop,Nat.min_eq_left (by omega)]

private def discrepancy (w : Word) : Prop :=
  3*E w = 5*w.length ∧ ∀ i, i ≤ w.length →
    5*i ≤ 3*E (w.take i)+2 ∧ 3*E (w.take i) ≤ 5*i+1

private theorem prependBlock (u w : Word) (hw : discrepancy w)
    (len : u.length = 9) (tot : E u = 15)
    (part : ∀ i : Fin 10, 5*i.val ≤ 3*E (u.take i.val)+2 ∧ 3*E (u.take i.val) ≤ 5*i.val+1) :
    discrepancy (u++w) := by
  obtain ⟨a,b⟩ := hw
  constructor
  · rw [eCat,List.length_append,len,tot]; omega
  intro i hi
  rw [List.length_append,len] at hi
  by_cases h : i ≤ 9
  · rw [List.take_append_of_le_length (by omega)]
    exact part ⟨i,by omega⟩
  have := b (i-9) (by omega)
  rw [List.take_append,List.take_of_length_le (by omega),eCat,len,tot]
  omega

private theorem blockDiscrepancy {w : Word} (hw : Block9Word w) : discrepancy w := by
  induction hw with
  | nil => simp [discrepancy,E]
  | consA _ ih => exact prependBlock _ _ ih rfl rfl (by decide +kernel)
  | consB _ ih => exact prependBlock _ _ ih rfl rfl (by decide +kernel)

private theorem blockBalance {w : Word} (hw : Block9Word w) : Balanced w 2 := by
  intro j r hj hr
  have h := (blockDiscrepancy (blockCat hw hw)).2
  have a := (h j (by rw [List.length_append]; omega)).1
  have b := (h (j+r) (by rw [List.length_append]; omega)).2
  rw [List.take_add,eCat] at b
  rw [doubleCut w j r (by omega) hr]
  have small : 3*E (((w++w).drop j).take r) ≤ 5*r+3 := by omega
  have h₁ := Nat.mul_le_mul_left w.length small
  have h₂ := congrArg (fun x => x*r) (blockDiscrepancy hw).1
  simp only [Nat.mul_add,← Nat.mul_assoc] at h₁ h₂
  rw [Nat.mul_comm w.length 3,Nat.mul_comm w.length 5] at h₁
  simp only [Nat.mul_assoc] at h₁ h₂
  omega

private theorem dropNine {w : Word} (hw : Block9Word w) : Block9Word (w.drop 9) := by
  cases hw with
  | nil => exact .nil
  | consA h => exact h
  | consB h => exact h

private theorem aligned {w : Word} (hw : Block9Word w) (i : Nat) :
    Block9Word (w.drop (9*i)) := by
  induction i with
  | zero => simpa
  | succ i ih => rw [Nat.mul_succ,← List.drop_drop]; exact dropNine ih

private def blocks : Nat → List Word
  | 0 => [[]]
  | n+1 => (blocks n).map (block9A ++ ·) ++ (blocks n).map (block9B ++ ·)

private theorem blockCount (n : Nat) : (blocks n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [blocks,List.length_append,List.length_map,ih,Nat.pow_succ]; omega

private theorem matchBlock {u v w : Word} (len : u.length = 9) (r : Nat)
    (h : v.take (r-9) = w.take (r-9)) :
    (u++v).take r = (u++w).take r := by
  rw [List.take_append,List.take_append,len,h]

private theorem blockCover {w : Word} (hw : Block9Word w) (n r : Nat)
    (hr : r ≤ 9*n) (hl : r ≤ w.length) :
    ∃ v ∈ blocks n, v.take r = w.take r := by
  induction n generalizing w r with
  | zero =>
    have e : r = 0 := by omega
    exact ⟨[],by simp [blocks],by simp [e]⟩
  | succ n ih =>
    cases hw with
    | nil =>
      have e : r = 0 := by simpa using hl
      obtain ⟨v,hv,_⟩ := ih Block9Word.nil 0 (Nat.zero_le _) (Nat.zero_le _)
      exact ⟨block9A++v,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨v,hv,rfl⟩)),by simp [e]⟩
    | @consA w h =>
      rw [List.length_append,show block9A.length = 9 from rfl] at hl
      obtain ⟨v,hv,e⟩ := ih h (r-9) (by omega) (by omega)
      exact ⟨block9A++v,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨v,hv,rfl⟩)),
        matchBlock rfl r e⟩
    | @consB w h =>
      rw [List.length_append,show block9B.length = 9 from rfl] at hl
      obtain ⟨v,hv,e⟩ := ih h (r-9) (by omega) (by omega)
      exact ⟨block9B++v,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨v,hv,rfl⟩)),
        matchBlock rfl r e⟩

private def windows (k : Nat) : List Word :=
  (List.range 9).flatMap fun j => (blocks (k/9+2)).map fun v => (v.drop j).take k

private theorem windowCount (k : Nat) : (windows k).length = 36*2^(k/9) := by
  rw [windows,List.length_flatMap]
  simp only [List.length_map,blockCount]
  rw [show (fun _ : Nat => 2^(k/9+2)) = Function.const Nat (2^(k/9+2)) from rfl,
    List.map_const,List.sum_replicate_nat,List.length_range,Nat.pow_add]
  omega

private theorem windowSize (k : Nat) : (windows k).length*1000^k ≤ 36*1081^k := by
  let n := k/9
  let i := k%9
  have e : k = 9*n+i := (Nat.div_add_mod _ _).symm
  have step := Nat.pow_le_pow_left (by decide +kernel : 2*1000^9 ≤ 1081^9) n
  rw [Nat.mul_pow] at step
  rw [windowCount]
  change 36*2^n*1000^k ≤ 36*1081^k
  rw [e,Nat.pow_add,Nat.pow_add,Nat.pow_mul,Nat.pow_mul]
  exact Nat.le_trans (Nat.le_of_eq (show _ = 36*(2^n*(1000^9)^n*1000^i) by ac_rfl))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul step (Nat.pow_le_pow_left (by decide) _)))

/-- Combinatorial inclusion: every nonempty word in `{(122)^3, (212)^3}*` satisfies
    `Balanced w 2` (in fact `Balanced w 1`) and `ExpComplexity w 36 1081 1000`
    (since `2 * 1000^9 < 1081^9`). -/
theorem block9_language_inclusion :
  ∀ w : Word, Block9Word w → w ≠ [] →
    Balanced w 2 ∧ ExpComplexity w 36 1081 1000
 := by
  intro w hw _
  refine ⟨blockBalance hw,by decide,?_⟩
  intro k _ hk
  refine ⟨windows k,windowSize k,?_⟩
  intro j hj
  let i := j%9
  let n := j/9
  have e : 9*n+i = j := Nat.div_add_mod _ _
  have small : i < 9 := Nat.mod_lt _ (by decide)
  obtain ⟨v,hv,he⟩ := blockCover (aligned (blockCat hw hw) n) (k/9+2) (i+k)
    (by omega) (by rw [List.length_drop,List.length_append]; omega)
  refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr small,List.mem_map.mpr ⟨v,hv,?_⟩⟩
  rw [List.take_drop,he,List.drop_take,show i+k-i = k by omega,List.drop_drop,e,
    doubleCut w j k (by omega) (by omega)]

end SturmianCollision
