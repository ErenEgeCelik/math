-- Campaign #35 (collatz_unbalanced_raney_qr7).
import Init

-- Chebyshev power-gap proof from Campaign #31 (collatz_crit_slope_cheb30).
namespace CritSlopeCheb30

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1000000

private abbrev Word := List Nat

private def Valid (w : Word) : Prop := w ≠ [] ∧ ∀ e ∈ w, 0 < e

private def E (w : Word) : Nat := w.sum

private def D (w : Word) : Int := (2 : Int) ^ E w - (3 : Int) ^ w.length

private def M (w : Word) : Nat := max (2 ^ E w) (3 ^ w.length)

private def lcmUpTo : Nat → Nat
  | 0 => 1
  | n + 1 => Nat.lcm (lcmUpTo n) (n + 1)

/-- Exact Chebyshev `M = 30` constant `C_30 = 2^14 * 3^9 * 5^5 = 1,007,769,600,000`. -/
private def C30 : Nat := 2 ^ 14 * 3 ^ 9 * 5 ^ 5

/-- Exact Chebyshev `M = 30` periodic floor function `phi30(y) ∈ {0, 1}`. -/
private def phi30 (y : Nat) : Nat := y + y / 30 - (y / 2 + y / 3 + y / 5)

/-- Exact factorial in pure `Init`. -/
private def fac : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fac n

private def num30 (m : Nat) : Nat := fac (30 * m) * fac m
private def denom30 (m : Nat) : Nat := fac (15 * m) * fac (10 * m) * fac (6 * m)

/-- Exact integer capacity base for `R_7(x)` stacked onto Chebyshev `M = 30 k = 10` (`1243/800`). -/
private def B_U7_cheb : Nat := 54911453939138

private def linear (a b : Nat) : Nat → List Nat → List Nat
  | k, [] => [k]
  | k, c :: cs => (a * c + k) :: linear a b (b * c) cs

private def evalN (x : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => c + x * evalN x cs

private theorem evalLin (a b x : Nat) (cs : List Nat) (k : Nat) :
    evalN x (linear a b k cs) = k + (a + b * x) * evalN x cs := by
  induction cs generalizing k with
  | nil => simp [linear, evalN]
  | cons c cs ih => rw [linear, evalN, ih, evalN]; grind

private def factors (a : Nat) (cs : List Nat) : Nat → List Nat
  | 0 => cs
  | k + 1 => linear (k + 1) a 0 (factors a cs k)

private theorem blockFac (a x : Nat) (cs : List Nat) (i : Nat) :
    evalN x (factors a cs i) * fac (a * x) = fac (a * x + i) * evalN x cs := by
  induction i with
  | zero => simp [factors, Nat.mul_comm]
  | succ i ih =>
      rw [factors, evalLin, Nat.zero_add, Nat.mul_assoc, ih, ← Nat.add_assoc, fac]
      rw [show i + 1 + a * x = a * x + i + 1 by omega, Nat.mul_assoc]

private def majorizes : List Nat → List Nat → Bool
  | [], [] => true
  | c :: cs, d :: ds => decide (d ≤ c) && majorizes cs ds
  | _, _ => false

private theorem evalLe (x : Nat) (cs ds : List Nat) (h : majorizes cs ds = true) :
    evalN x ds ≤ evalN x cs := by
  induction cs generalizing ds with
  | nil => cases ds <;> simp_all [majorizes, evalN]
  | cons c cs ih =>
      cases ds with
      | nil => contradiction
      | cons e es =>
          simp only [majorizes, Bool.and_eq_true, decide_eq_true_eq] at h
          exact Nat.add_le_add h.1 (Nat.mul_le_mul_left x (ih es h.2))

private def upper30P : List Nat := factors 15 (factors 10 (factors 6 [C30] 6) 10) 15
private def lower30P : List Nat := factors 30 [1, 1] 30
private def lower30ShiftP : List Nat := linear 1 1 0 lower30P
private def upper30TimesKP : List Nat := 0 :: upper30P

private theorem upper30Cert : majorizes upper30P lower30P = true := by decide +kernel
private theorem lower30ExactCert : majorizes lower30ShiftP upper30TimesKP = true := by decide +kernel

private theorem cheb30_phi_and_layer (m k v : Nat) (hk : 7 * k ≤ m) (hv : 0 < v) :
    phi30 (30 * m / v) ≤ 1 ∧
    (if v ≤ 30 * m then 1 else 0) + (15 * m / v + 10 * m / v + 6 * m / v) + (30 * k / v + k / v) ≤
    (30 * m / v + m / v) + (15 * k / v + 10 * k / v + 6 * k / v) +
      (if v ≤ 5 * m then 1 else 0) + (if v ≤ 3 * m then 1 else 0) := by
  have hphi (y : Nat) : y / 2 + y / 3 + y / 5 ≤ y + y / 30 ∧ phi30 y ≤ 1 := by
    have tab : ∀ j : Fin 30, j.val / 2 + j.val / 3 + j.val / 5 ≤ j.val ∧
        j.val ≤ j.val / 2 + j.val / 3 + j.val / 5 + 1 := by decide +kernel
    have := tab ⟨y % 30, by omega⟩
    unfold phi30; dsimp only at this; omega
  have heq (n a b : Nat) (e : 30 * n = a * b) (ha : 0 < a) : 30 * n / v / a = b / v := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm v a, ← Nat.div_div_eq_div_mul, e,
      Nat.mul_div_cancel_left _ ha]
  have hsum (n : Nat) : 30 * n / v + n / v = 15 * n / v + 10 * n / v + 6 * n / v + phi30 (30 * n / v) := by
    rw [← heq n 2 (15 * n) (by omega) (by decide), ← heq n 3 (10 * n) (by omega) (by decide),
        ← heq n 5 (6 * n) (by omega) (by decide), ← heq n 30 n rfl (by decide)]
    exact (Nat.add_sub_of_le (hphi _).1).symm
  refine ⟨(hphi _).2, ?_⟩
  have hm := hsum m
  have hkv := hsum k
  have hpm := (hphi (30 * m / v)).2
  have hpk := (hphi (30 * k / v)).2
  have tab10 : ∀ i : Fin 10, 1 ≤ i.val → i.val ≠ 6 → phi30 i.val = 1 := by decide
  by_cases h3 : v ≤ 3 * m
  · rw [ite_eq_left (show v ≤ 30 * m by omega), ite_eq_left (show v ≤ 5 * m by omega), ite_eq_left h3]; omega
  rw [ite_eq_right h3]
  have hlt10 : 30 * m / v < 10 := (Nat.div_lt_iff_lt_mul hv).mpr (by omega)
  by_cases h30k : v ≤ 30 * k
  · have hge7 : 7 ≤ 30 * m / v := (Nat.le_div_iff_mul_le hv).mpr (by omega)
    have h1 := tab10 ⟨30 * m / v, hlt10⟩ (by dsimp; omega) (by dsimp; omega)
    dsimp only at h1
    rw [ite_eq_left (show v ≤ 30 * m by omega), ite_eq_left (show v ≤ 5 * m by omega)]; omega
  have hpk0 : phi30 (30 * k / v) = 0 := by
    rw [Nat.div_eq_of_lt (show 30 * k < v by omega)]; decide
  by_cases h5 : v ≤ 5 * m
  · rw [ite_eq_left (show v ≤ 30 * m by omega), ite_eq_left h5]; omega
  rw [ite_eq_right h5]
  by_cases h30m : v ≤ 30 * m
  · have hge1 : 1 ≤ 30 * m / v := Nat.div_pos h30m hv
    have hlt6 : 30 * m / v < 6 := (Nat.div_lt_iff_lt_mul hv).mpr (by omega)
    have h1 := tab10 ⟨30 * m / v, hlt10⟩ hge1 (by dsimp; omega)
    dsimp only at h1
    rw [ite_eq_left h30m]; omega
  rw [ite_eq_right h30m]; omega

private theorem cheb30_lo (m : Nat) : evalN m lower30P * num30 m = num30 (m + 1) := by
  unfold num30 lower30P
  rw [← Nat.mul_assoc, blockFac 30 m [1, 1] 30, Nat.mul_assoc]
  have h1 : evalN m [1, 1] = m + 1 := by simp [evalN, Nat.add_comm]
  rw [h1, ← Nat.mul_succ 30 m]
  rfl

private theorem evalN_singleton (x c : Nat) : evalN x [c] = c := by
  simp [evalN]

private theorem three_block_eq (m : Nat) (P1 P2 P3 : List Nat)
    (h1 : evalN m P1 * fac (15 * m) = fac (15 * m + 15) * evalN m P2)
    (h2 : evalN m P2 * fac (10 * m) = fac (10 * m + 10) * evalN m P3)
    (h3 : evalN m P3 * fac (6 * m) = fac (6 * m + 6) * C30) :
    evalN m P1 * denom30 m = denom30 (m + 1) * C30 := by
  unfold denom30
  calc evalN m P1 * (fac (15 * m) * fac (10 * m) * fac (6 * m))
      = ((evalN m P1 * fac (15 * m)) * fac (10 * m)) * fac (6 * m) := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    _ = ((fac (15 * m + 15) * evalN m P2) * fac (10 * m)) * fac (6 * m) := by rw [h1]
    _ = (fac (15 * m + 15) * (evalN m P2 * fac (10 * m))) * fac (6 * m) := by
          rw [Nat.mul_assoc (fac (15 * m + 15))]
    _ = (fac (15 * m + 15) * (fac (10 * m + 10) * evalN m P3)) * fac (6 * m) := by rw [h2]
    _ = (fac (15 * m + 15) * fac (10 * m + 10)) * (evalN m P3 * fac (6 * m)) := by
          rw [← Nat.mul_assoc (fac (15 * m + 15)), Nat.mul_assoc]
    _ = (fac (15 * m + 15) * fac (10 * m + 10)) * (fac (6 * m + 6) * C30) := by rw [h3]
    _ = fac (15 * (m + 1)) * fac (10 * (m + 1)) * fac (6 * (m + 1)) * C30 := by
          rw [← Nat.mul_succ 15 m, ← Nat.mul_succ 10 m, ← Nat.mul_succ 6 m, ← Nat.mul_assoc]

private theorem cheb30_up (m : Nat) : evalN m upper30P * denom30 m = denom30 (m + 1) * C30 :=
  three_block_eq m upper30P (factors 10 (factors 6 [C30] 6) 10) (factors 6 [C30] 6)
    (blockFac 15 m (factors 10 (factors 6 [C30] 6) 10) 15)
    (blockFac 10 m (factors 6 [C30] 6) 10)
    ((blockFac 6 m [C30] 6).trans (congrArg (fac (6 * m + 6) * ·) (evalN_singleton m C30)))

private theorem cheb30_ratio_upper (m : Nat) : num30 m ≤ denom30 m * C30 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
      rw [← cheb30_lo m]
      apply Nat.le_trans (Nat.mul_le_mul (evalLe m _ _ upper30Cert) ih)
      rw [← Nat.mul_assoc, cheb30_up m, Nat.pow_succ, Nat.mul_assoc,
          Nat.mul_comm C30 (C30 ^ m), ← Nat.mul_assoc]
      exact Nat.le_refl _

private theorem cheb30_ratio_lower_base : denom30 1 * C30 ^ 1 ≤ 13 * 1 * num30 1 := by
  decide +kernel

private theorem cheb30_ratio_lower_exact (k : Nat) (hk : 1 ≤ k) :
    denom30 k * C30 ^ k ≤ 13 * k * num30 k := by
  induction k with
  | zero => omega
  | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; exact cheb30_ratio_lower_base
      have hm1 : 1 ≤ m := by omega
      have hpoly := evalLe m lower30ShiftP upper30TimesKP lower30ExactCert
      have hlhs : evalN m lower30ShiftP = (m + 1) * evalN m lower30P := by
        unfold lower30ShiftP; rw [evalLin, Nat.zero_add, Nat.one_mul, Nat.add_comm 1 m]
      have hrhs : evalN m upper30TimesKP = m * evalN m upper30P := by
        simp [upper30TimesKP, evalN]
      rw [hlhs, hrhs] at hpoly
      have hstep := Nat.mul_le_mul hpoly (ih hm1)
      have hL : m * evalN m upper30P * (denom30 m * C30 ^ m) =
          m * (denom30 (m + 1) * C30 ^ (m + 1)) := by
        rw [Nat.mul_assoc m, ← Nat.mul_assoc (evalN m upper30P), cheb30_up m,
            Nat.mul_assoc (denom30 (m + 1)), Nat.mul_comm C30 (C30 ^ m), ← Nat.pow_succ]
      have hR : (m + 1) * evalN m lower30P * (13 * m * num30 m) =
          m * (13 * (m + 1) * num30 (m + 1)) := by
        rw [← cheb30_lo m]
        have hmul (a b c d e : Nat) : a * b * (c * d * e) = d * (c * a * (b * e)) := by ac_rfl
        exact hmul (m + 1) (evalN m lower30P) 13 m (num30 m)
      rw [hL, hR] at hstep
      exact Nat.le_of_mul_le_mul_left hstep hm1

-- ============================================================================
-- Prime-Valuation `packed` + Finite Base `smallLCM` (`N ≤ 18,000`) + 2-Stage Bootstrap
-- ============================================================================

private theorem facSucc (i : Nat) : fac (i + 1) = (i + 1) * fac i := rfl

private theorem facPos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

private def Prime (p : Nat) := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private theorem primeDvd (n : Nat) (hn : 1 < n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : Prime n
    · exact ⟨n, h, Nat.dvd_refl _⟩
    apply Classical.byContradiction
    intro fail
    apply h
    refine ⟨hn, fun d hd => ?_⟩
    have h₁ := Nat.le_of_dvd (by omega : 0 < n) hd
    have h₂ : d ≠ 0 := by intro he; rw [he, Nat.zero_dvd] at hd; omega
    by_cases hh : 1 < d ∧ d < n
    · obtain ⟨p, hp, hpd⟩ := ih d hh.2 hh.1
      exact False.elim (fail ⟨p, hp, Nat.dvd_trans hpd hd⟩)
    omega

private theorem stripP {p : Nat} (hp : Prime p) (n : Nat) (hn : 0 < n) :
    ∃ r t, n = p ^ r * t ∧ Nat.Coprime p t := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : p ∣ n
    · obtain ⟨r, t, e, c⟩ := ih (n / p) (Nat.div_lt_self hn hp.1)
        (Nat.div_pos (Nat.le_of_dvd hn h) (by have := hp.1; omega))
      refine ⟨r + 1, t, ?_, c⟩
      calc
        n = p * (n / p) := (Nat.mul_div_cancel' h).symm
        _ = _ := by rw [e, Nat.pow_succ]; ac_rfl
    · refine ⟨0, n, by simp, ?_⟩
      rcases hp.2 _ (Nat.gcd_dvd_left p n) with he | he
      · exact he
      · exact False.elim (h (he ▸ Nat.gcd_dvd_right p n))

private theorem byPowers {n z : Nat} (hn : 0 < n)
    (h : ∀ p r, Prime p → p ^ r ∣ n → p ^ r ∣ z) : n ∣ z := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : n = 1
    · simp [he]
    obtain ⟨p, hp, hd⟩ := primeDvd n (by omega)
    obtain ⟨r, t, eq, c⟩ := stripP hp n hn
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
      h q i hq (Nat.dvd_trans hqi (eq.symm ▸ Nat.dvd_mul_left t (p ^ r) : t ∣ n)))
    have hd' : p ^ r ∣ n := ⟨t, eq⟩
    rw [eq]
    exact (c.pow_left r).mul_dvd_of_dvd_of_dvd (h p r hp hd') ht'

private def valF (p n : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => valF p n i + n / p ^ (i + 1)

private theorem valStep {n p r t : Nat} (hp : Prime p)
    (he : n + 1 = p ^ r * t) (hc : Nat.Coprime p t) (i : Nat) :
    valF p (n + 1) i = valF p n i + min i r := by
  induction i with
  | zero => simp [valF]
  | succ i ih =>
    simp only [valF, ih, Nat.succ_div]
    have hh : p ^ (i + 1) ∣ n + 1 ↔ i + 1 ≤ r := by
      rw [he, ← Nat.pow_dvd_pow_iff_le_right hp.1]
      exact ⟨(hc.pow_left _).dvd_of_dvd_mul_right, fun h => Nat.dvd_mul_right_of_dvd h _⟩
    split <;> omega

private theorem valFac {p : Nat} (hp : Prime p) (n i : Nat) (h : n ≤ i) :
    ∃ t, fac n = p ^ (valF p n i) * t ∧ Nat.Coprime p t := by
  induction n with
  | zero =>
    have h₀ : valF p 0 i = 0 := by induction i <;> simp_all [valF]
    exact ⟨1, by simp [fac, h₀], Nat.coprime_one_right _⟩
  | succ n ih =>
    obtain ⟨a, ha, ca⟩ := ih (by omega)
    obtain ⟨r, b, hb, cb⟩ := stripP hp (n + 1) (Nat.succ_pos _)
    have hr : r ≤ i := by
      have h₁ := Nat.le_of_dvd (Nat.succ_pos n) (show p ^ r ∣ n + 1 from ⟨b, hb⟩)
      have h₂ : 2 ^ r ≤ p ^ r := Nat.pow_le_pow_left hp.1 r
      have h₃ : r < 2 ^ r := Nat.lt_two_pow_self
      omega
    refine ⟨a * b, ?_, ca.mul_right cb⟩
    rw [valStep hp hb cb, Nat.min_eq_right hr, Nat.pow_add, facSucc, ha]
    rw [hb]
    ac_rfl

private def cost (p m i : Nat) :=
  valF p (15 * m) i + valF p (10 * m) i + valF p (6 * m) i

private def gain (p m i : Nat) := valF p (30 * m) i + valF p m i

private theorem dPos (i : Nat) : 0 < lcmUpTo i := by
  induction i with
  | zero => decide
  | succ i ih => exact Nat.lcm_pos ih (Nat.succ_pos _)

private theorem clears {i k : Nat} (hk : 0 < k) (hle : k ≤ i) : k ∣ lcmUpTo i := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases he : k = i + 1
    · rw [he]; exact Nat.dvd_lcm_right _ _
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

private theorem leastD {z i : Nat} (h : ∀ k, 0 < k → k ≤ i → k ∣ z) : lcmUpTo i ∣ z := by
  induction i with
  | zero => exact Nat.one_dvd _
  | succ i ih =>
    exact Nat.lcm_dvd (ih (fun k hk hl => h k hk (by omega))) (h _ (by omega) (by omega))

private def Val (p n e : Nat) := ∃ t, n = p ^ e * t ∧ Nat.Coprime p t

private theorem Val.mul {p m n a b : Nat} (h : Val p m a) (g : Val p n b) :
    Val p (m * n) (a + b) := by
  obtain ⟨s, hs, cs⟩ := h
  obtain ⟨t, ht, ct⟩ := g
  exact ⟨s * t, by rw [hs, ht, Nat.pow_add]; ac_rfl, cs.mul_right ct⟩

private theorem Val.compare {p m n a b r : Nat} (h : Val p m a) (g : Val p n b)
    (le : a ≤ b) (hd : p ^ r ∣ m) : p ^ r ∣ n := by
  obtain ⟨s, hs, cs⟩ := h
  obtain ⟨t, ht, _⟩ := g
  rw [hs] at hd
  exact Nat.dvd_trans ((cs.pow_left r).dvd_of_dvd_mul_right hd)
    (Nat.dvd_trans (Nat.pow_dvd_pow _ le) ⟨t, ht⟩)

private def hits (p n : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => hits p n i + (if p ^ (i + 1) ≤ n then 1 else 0)

private theorem valD {p : Nat} (hp : Prime p) (n i : Nat) (hn : 0 < n) (hi : n ≤ i) :
    Val p (lcmUpTo n) (hits p n i) := by
  obtain ⟨b, f, hb, cb⟩ := stripP hp (lcmUpTo n) (dPos _)
  have hpos : 0 < p := Nat.lt_trans (by decide) hp.1
  have hpr : p ^ b ≤ n := by
    apply Nat.le_of_not_lt
    intro h
    have hb0 : b ≠ 0 := by intro e; simp [e] at h; omega
    have bad : lcmUpTo n ∣ p ^ (b - 1) * f := by
      apply leastD
      intro k hk hkm
      obtain ⟨j, t, he, ct⟩ := stripP hp k hk
      have hj : j < b := Nat.lt_of_not_ge (fun g =>
        Nat.not_le_of_gt h (Nat.le_trans (Nat.pow_le_pow_right hpos g)
          (Nat.le_trans (Nat.le_of_dvd hk (show p ^ j ∣ k from ⟨t, he⟩)) hkm)))
      have htk := Nat.dvd_trans (show t ∣ k by rw [he]; exact Nat.dvd_mul_left _ _) (clears hk hkm)
      rw [hb] at htk
      rw [he]
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega))
        ((ct.symm.pow_right b).dvd_of_dvd_mul_left htk)
    have ht := dPos n
    rw [hb] at bad ht
    exact Nat.not_le_of_gt (Nat.pow_lt_pow_right hp.1 (show b - 1 < b by omega))
      (Nat.le_of_dvd (Nat.pow_pos hpos) (Nat.dvd_of_mul_dvd_mul_right
        (Nat.pos_of_mul_pos_left ht) bad))
  have hr : b ≤ n := by
    have := Nat.lt_two_pow_self (n := b)
    have h₂ : 2 ^ b ≤ p ^ b := Nat.pow_le_pow_left hp.1 b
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
        have : ¬ j + 1 ≤ b := fun e => h (Nat.le_trans (Nat.pow_le_pow_right hpos e) hpr)
        omega
  rw [eq, Nat.min_eq_right (by omega)]
  exact ⟨f, hb, cb⟩

private theorem pairVal {p : Nat} (hp : Prime p) (m i : Nat) (hi : 30 * m ≤ i) :
    Val p (num30 m) (gain p m i) ∧ Val p (denom30 m) (cost p m i) := by
  have h (a : Nat) (ha : a ≤ i) : Val p (fac a) (valF p a i) := valFac hp a i ha
  exact ⟨(h _ hi).mul (h _ (by omega)),
    ((h _ (by omega)).mul (h _ (by omega))).mul (h _ (by omega))⟩

private theorem denomPos (m : Nat) : 0 < denom30 m :=
  Nat.mul_pos (Nat.mul_pos (facPos _) (facPos _)) (facPos _)

private theorem numPos (m : Nat) : 0 < num30 m := Nat.mul_pos (facPos _) (facPos _)

private theorem packed (m k : Nat) (hm : 0 < m) (hk : 7 * k ≤ m) :
    lcmUpTo (30 * m) * denom30 m * num30 k ≤ num30 m * denom30 k * lcmUpTo (5 * m) * lcmUpTo (3 * m) := by
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (numPos _) (denomPos _))
    (dPos _)) (dPos _))
  apply byPowers (Nat.mul_pos (Nat.mul_pos (dPos _) (denomPos _)) (numPos _))
  intro p r hp hd
  have h (i : Nat) : hits p (30 * m) i + cost p m i + gain p k i ≤
      gain p m i + cost p k i + hits p (5 * m) i + hits p (3 * m) i := by
    unfold cost gain
    induction i with
    | zero => simp [hits, valF]
    | succ i ih =>
      have := (cheb30_phi_and_layer m k (p ^ (i + 1)) hk
        (Nat.pow_pos (Nat.lt_trans (by decide) hp.1))).2
      simp only [hits, valF]
      omega
  obtain ⟨a, b⟩ := pairVal hp m (30 * m) (by omega)
  obtain ⟨c, d⟩ := pairVal hp k (30 * m) (by omega)
  have hv (n : Nat) (hn : 0 < n) (hl : n ≤ 30 * m) := valD hp n (30 * m) hn hl
  exact (((hv (30 * m) (by omega) (by omega)).mul b).mul c).compare
    (((a.mul d).mul (hv (5 * m) (by omega) (by omega))).mul (hv (3 * m) (by omega) (by omega)))
    (h _) hd

private theorem dMono {i j : Nat} (h : i ≤ j) : lcmUpTo i ≤ lcmUpTo j :=
  Nat.le_of_dvd (dPos _) (leastD (fun _ hk hl => clears hk (Nat.le_trans hl h)))

private theorem swapPow (a b c : Nat) : (a ^ b) ^ c = (a ^ c) ^ b := by
  rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]

private def chunk (i a : Nat) : Nat → Nat
  | 0 => a
  | k + 1 => Nat.lcm (chunk i a k) (i + k + 1)

private def checks (i a step : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let b := chunk i a step
    decide (b * b ≤ 2 ^ (3 * (i + 1))) && checks (i + step) b step k

private theorem early : checks 0 1 1 700 = true := by decide +kernel
private theorem later : checks 700 (lcmUpTo 700) 20 865 = true := by decide +kernel

private theorem checked (i s k n : Nat) (h : checks i (lcmUpTo i) s k = true)
    (hl : i < n) (hu : n ≤ i + s * k) : lcmUpTo n ^ 2 ≤ 2 ^ (3 * n) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    have eq (j : Nat) : chunk i (lcmUpTo i) j = lcmUpTo (i + j) := by
      induction j with
      | zero => rfl
      | succ j hj => rw [chunk, hj, ← Nat.add_assoc, lcmUpTo]
    simp only [checks, eq, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases he : n ≤ i + s
    · rw [Nat.pow_two]
      exact Nat.le_trans (Nat.mul_le_mul (dMono he) (dMono he))
        (Nat.le_trans h.1 (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [Nat.mul_succ] at hu
    exact ih _ h.2 (by omega) (by omega)

private theorem smallLCM (n : Nat) (hn : 0 < n) (hu : n ≤ 18000) :
    lcmUpTo n ^ 2 ≤ 2 ^ (3 * n) := by
  by_cases h : n ≤ 700
  · exact checked 0 1 700 n early hn h
  exact checked 700 20 865 n later (by omega) hu

private theorem recurrence30 (m k : Nat) (hm : 0 < m) (hk : 7 * k ≤ m) (hk1 : 1 ≤ k) :
    lcmUpTo (30 * m) ≤ 13 * k * C30 ^ (m - k) * lcmUpTo (5 * m) * lcmUpTo (3 * m) := by
  have hCpos : 0 < C30 ^ k := Nat.pow_pos (by decide : 0 < C30)
  apply Nat.le_of_mul_le_mul_right _ hCpos
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (denomPos m) (numPos k))
  have h1 := packed m k hm hk
  have h2 := cheb30_ratio_upper m
  have h3 := cheb30_ratio_lower_exact k hk1
  have hkm : m - k + k = m := by omega
  have hpow : C30 ^ m = C30 ^ (m - k) * C30 ^ k := by
    rw [← Nat.pow_add, hkm]
  calc
    lcmUpTo (30 * m) * C30 ^ k * (denom30 m * num30 k)
        = lcmUpTo (30 * m) * denom30 m * num30 k * C30 ^ k := by ac_rfl
    _ ≤ num30 m * denom30 k * lcmUpTo (5 * m) * lcmUpTo (3 * m) * C30 ^ k :=
        Nat.mul_le_mul_right _ h1
    _ = num30 m * (denom30 k * C30 ^ k) * lcmUpTo (5 * m) * lcmUpTo (3 * m) := by ac_rfl
    _ ≤ (denom30 m * C30 ^ m) * (13 * k * num30 k) * lcmUpTo (5 * m) * lcmUpTo (3 * m) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul h2 h3))
    _ = 13 * k * C30 ^ m * lcmUpTo (5 * m) * lcmUpTo (3 * m) * (denom30 m * num30 k) := by ac_rfl
    _ = 13 * k * C30 ^ (m - k) * lcmUpTo (5 * m) * lcmUpTo (3 * m) * C30 ^ k * (denom30 m * num30 k) := by
        rw [hpow]; ac_rfl

private theorem rec7 (m : Nat) (hm : 7 ≤ m) :
    lcmUpTo (30 * m) ^ 7 ≤
      (2 * m) ^ 7 * C30 ^ (6 * m + 6) * lcmUpTo (5 * m) ^ 7 * lcmUpTo (3 * m) ^ 7 := by
  let k := m / 7
  have hk1 : 1 ≤ k := by unfold k; omega
  have hk : 7 * k ≤ m := by unfold k; omega
  have h13 : 13 * k ≤ 2 * m := by unfold k; omega
  have hmk : 7 * (m - k) ≤ 6 * m + 6 := by unfold k; omega
  have h := Nat.pow_le_pow_left (recurrence30 m k (by omega) hk hk1) 7
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul] at h
  have hC : C30 ^ ((m - k) * 7) ≤ C30 ^ (6 * m + 6) :=
    Nat.pow_le_pow_right (by decide : 0 < C30) (by omega)
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (Nat.pow_le_pow_left h13 7) hC)))

private theorem c30_1600 : C30 ^ 1600 ≤ 2 ^ 63799 := by decide +kernel

private theorem c30_4800 : C30 ^ 4800 ≤ 2 ^ 191397 := by
  have h := Nat.pow_le_pow_left c30_1600 3
  simp only [← Nat.pow_mul] at h
  exact h

private theorem c30_1200 : C30 ^ 1200 ≤ 2 ^ 47850 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  rw [← Nat.pow_mul, ← Nat.pow_mul]
  exact Nat.le_trans c30_4800 (Nat.pow_le_pow_right (by decide) (by decide))

private theorem step21601 : 21602 ^ 224 ≤ 2 * 21601 ^ 224 := by decide +kernel

private theorem pow5600_bound (m : Nat) (hm : 21601 ≤ m) :
    (2 * m) ^ 5600 * 2 ^ (191397 + 252329) ≤ 2 ^ (25 * m) := by
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases hbase : m = 21600
      · subst hbase
        have h1 : (2 * 21601) ^ 5600 ≤ (2 ^ 16) ^ 5600 :=
          Nat.pow_le_pow_left (by decide : 2 * 21601 ≤ 2 ^ 16) 5600
        rw [← Nat.pow_mul] at h1
        apply Nat.le_trans (Nat.mul_le_mul_right _ h1)
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) (by decide)
      · have hm' : 21601 ≤ m := by omega
        have hmul : (m + 1) * 21601 ≤ m * 21602 := by omega
        have h224 : (m + 1) ^ 224 ≤ 2 * m ^ 224 := by
          apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 224) (by decide : 0 < 21601))
          calc (m + 1) ^ 224 * 21601 ^ 224
              = ((m + 1) * 21601) ^ 224 := (Nat.mul_pow ..).symm
            _ ≤ (m * 21602) ^ 224 := Nat.pow_le_pow_left hmul 224
            _ = m ^ 224 * 21602 ^ 224 := Nat.mul_pow ..
            _ ≤ m ^ 224 * (2 * 21601 ^ 224) := Nat.mul_le_mul_left _ step21601
            _ = 2 * m ^ 224 * 21601 ^ 224 := by ac_rfl
        have h5600 : (m + 1) ^ 5600 ≤ 2 ^ 25 * m ^ 5600 := by
          have h := Nat.pow_le_pow_left h224 25
          rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h
          exact h
        have h2m : (2 * (m + 1)) ^ 5600 ≤ 2 ^ 25 * (2 * m) ^ 5600 := by
          rw [Nat.mul_pow, Nat.mul_pow]
          calc 2 ^ 5600 * (m + 1) ^ 5600
              ≤ 2 ^ 5600 * (2 ^ 25 * m ^ 5600) := Nat.mul_le_mul_left _ h5600
            _ = 2 ^ 25 * (2 ^ 5600 * m ^ 5600) := by ac_rfl
        calc (2 * (m + 1)) ^ 5600 * 2 ^ (191397 + 252329)
            ≤ 2 ^ 25 * (2 * m) ^ 5600 * 2 ^ (191397 + 252329) := Nat.mul_le_mul_right _ h2m
          _ = 2 ^ 25 * ((2 * m) ^ 5600 * 2 ^ (191397 + 252329)) := Nat.mul_assoc ..
          _ ≤ 2 ^ 25 * 2 ^ (25 * m) := Nat.mul_le_mul_left _ (ih hm')
          _ = 2 ^ (25 * (m + 1)) := by rw [← Nat.pow_add]; congr 1; omega

-- Stage 1: bridge N ≤ 18,000 (rate 3/2) to N ≤ 108,000 (rate 309/200)
private theorem stage1_108k (n : Nat) (hn : 1 ≤ n) (hu : n ≤ 108000) :
    lcmUpTo n ^ 200 ≤ 2 ^ (309 * n) := by
  by_cases h18 : n ≤ 18000
  · rw [show lcmUpTo n ^ 200 = (lcmUpTo n ^ 2) ^ 100 by rw [← Nat.pow_mul]]
    apply Nat.le_trans (Nat.pow_le_pow_left (smallLCM n hn h18) 100)
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let m := (n + 29) / 30
  have hm_lo : 601 ≤ m := by unfold m; omega
  have hm_hi : m ≤ 3600 := by unfold m; omega
  have hnm : n ≤ 30 * m ∧ 30 * m ≤ n + 29 := by unfold m; omega
  have h5 : lcmUpTo (5 * m) ^ 2 ≤ 2 ^ (3 * (5 * m)) := smallLCM (5 * m) (by omega) (by omega)
  have h3 : lcmUpTo (3 * m) ^ 2 ≤ 2 ^ (3 * (3 * m)) := smallLCM (3 * m) (by omega) (by omega)
  apply (Nat.pow_le_pow_iff_left (by decide : 7 ≠ 0)).mp
  rw [← Nat.pow_mul, ← Nat.pow_mul]
  have hrec := Nat.pow_le_pow_left (rec7 m (by omega)) 200
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
      ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hrec
  have hM : (2 * m) ^ (7 * 200) ≤ 2 ^ (13 * 1400) := by
    rw [show 7 * 200 = 1400 by decide, Nat.pow_mul]
    exact Nat.pow_le_pow_left (by omega : 2 * m ≤ 2 ^ 13) 1400
  have hC : C30 ^ ((6 * m + 6) * 200) ≤ 2 ^ (47850 * (m + 1)) := by
    rw [show (6 * m + 6) * 200 = 1200 * (m + 1) by omega, Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left c30_1200 (m + 1)
  have h5p : lcmUpTo (5 * m) ^ (7 * 200) ≤ 2 ^ (3 * (5 * m) * 700) := by
    rw [show 7 * 200 = 2 * 700 by decide, Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left h5 700
  have h3p : lcmUpTo (3 * m) ^ (7 * 200) ≤ 2 ^ (3 * (3 * m) * 700) := by
    rw [show 7 * 200 = 2 * 700 by decide, Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left h3 700
  calc lcmUpTo n ^ (200 * 7)
      ≤ lcmUpTo (30 * m) ^ (7 * 200) := Nat.pow_le_pow_left (dMono hnm.1) 1400
    _ ≤ (2 * m) ^ (7 * 200) * C30 ^ ((6 * m + 6) * 200) *
          lcmUpTo (5 * m) ^ (7 * 200) * lcmUpTo (3 * m) ^ (7 * 200) := hrec
    _ ≤ 2 ^ (13 * 1400) * 2 ^ (47850 * (m + 1)) *
          2 ^ (3 * (5 * m) * 700) * 2 ^ (3 * (3 * m) * 700) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM hC) h5p) h3p
    _ = 2 ^ (13 * 1400 + 47850 * (m + 1) + 3 * (5 * m) * 700 + 3 * (3 * m) * 700) := by
        simp only [← Nat.pow_add]
    _ ≤ 2 ^ (309 * n * 7) := Nat.pow_le_pow_right (by decide) (by omega)

-- Stage 2: bridge N ≤ 108,000 (rate 309/200) to N ≤ 648,000 (rate 1243/800)
private theorem stage2_648k (n : Nat) (hn : 1 ≤ n) (hu : n ≤ 648000) :
    lcmUpTo n ^ 800 ≤ 2 ^ (1243 * n) := by
  by_cases h108 : n ≤ 108000
  · rw [show lcmUpTo n ^ 800 = (lcmUpTo n ^ 200) ^ 4 by rw [← Nat.pow_mul]]
    apply Nat.le_trans (Nat.pow_le_pow_left (stage1_108k n hn h108) 4)
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let m := (n + 29) / 30
  have hm_lo : 3601 ≤ m := by unfold m; omega
  have hm_hi : m ≤ 21600 := by unfold m; omega
  have hnm : n ≤ 30 * m ∧ 30 * m ≤ n + 29 := by unfold m; omega
  have h5 : lcmUpTo (5 * m) ^ 200 ≤ 2 ^ (309 * (5 * m)) := stage1_108k (5 * m) (by omega) (by omega)
  have h3 : lcmUpTo (3 * m) ^ 200 ≤ 2 ^ (309 * (3 * m)) := stage1_108k (3 * m) (by omega) (by omega)
  apply (Nat.pow_le_pow_iff_left (by decide : 7 ≠ 0)).mp
  rw [← Nat.pow_mul, ← Nat.pow_mul]
  have hrec := Nat.pow_le_pow_left (rec7 m (by omega)) 800
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
      ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hrec
  have hM : (2 * m) ^ (7 * 800) ≤ 2 ^ (16 * 5600) := by
    rw [show 7 * 800 = 5600 by decide, Nat.pow_mul]
    exact Nat.pow_le_pow_left (by omega : 2 * m ≤ 2 ^ 16) 5600
  have hC : C30 ^ ((6 * m + 6) * 800) ≤ 2 ^ (191397 * (m + 1)) := by
    rw [show (6 * m + 6) * 800 = 4800 * (m + 1) by omega, Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left c30_4800 (m + 1)
  have h5p : lcmUpTo (5 * m) ^ (7 * 800) ≤ 2 ^ (309 * (5 * m) * 28) := by
    rw [show 7 * 800 = 200 * 28 by decide, Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left h5 28
  have h3p : lcmUpTo (3 * m) ^ (7 * 800) ≤ 2 ^ (309 * (3 * m) * 28) := by
    rw [show 7 * 800 = 200 * 28 by decide, Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left h3 28
  calc lcmUpTo n ^ (800 * 7)
      ≤ lcmUpTo (30 * m) ^ (7 * 800) := Nat.pow_le_pow_left (dMono hnm.1) 5600
    _ ≤ (2 * m) ^ (7 * 800) * C30 ^ ((6 * m + 6) * 800) *
          lcmUpTo (5 * m) ^ (7 * 800) * lcmUpTo (3 * m) ^ (7 * 800) := hrec
    _ ≤ 2 ^ (16 * 5600) * 2 ^ (191397 * (m + 1)) *
          2 ^ (309 * (5 * m) * 28) * 2 ^ (309 * (3 * m) * 28) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM hC) h5p) h3p
    _ = 2 ^ (16 * 5600 + 191397 * (m + 1) + 309 * (5 * m) * 28 + 309 * (3 * m) * 28) := by
        simp only [← Nat.pow_add]
    _ ≤ 2 ^ (1243 * n * 7) := Nat.pow_le_pow_right (by decide) (by omega)

-- Stage 3: strong induction for all N > 648,000 -> cheb30_k10_all_N_1243_800
private theorem cheb30_k10_all_N_1243_800 :
    ∀ N : Nat, 1 ≤ N → lcmUpTo N ^ 800 ≤ 2 ^ (1243 * N) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h648 : n ≤ 648000
    · exact stage2_648k n hn h648
    let m := (n + 29) / 30
    have hm_lo : 21601 ≤ m := by unfold m; omega
    have hnm : n ≤ 30 * m ∧ 30 * m ≤ n + 29 := by unfold m; omega
    have h5 : lcmUpTo (5 * m) ^ 800 ≤ 2 ^ (1243 * (5 * m)) := ih (5 * m) (by omega) (by omega)
    have h3 : lcmUpTo (3 * m) ^ 800 ≤ 2 ^ (1243 * (3 * m)) := ih (3 * m) (by omega) (by omega)
    apply (Nat.pow_le_pow_iff_left (by decide : 7 ≠ 0)).mp
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 252329) (by decide : 0 < 2))
    have hrec := Nat.pow_le_pow_left (rec7 m (by omega)) 800
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
        ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hrec
    have hC : C30 ^ ((6 * m + 6) * 800) ≤ 2 ^ (191397 * m) * 2 ^ 191397 := by
      rw [show (6 * m + 6) * 800 = 4800 * m + 4800 by omega, Nat.pow_add, Nat.pow_mul, Nat.pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left c30_4800 m) c30_4800
    have h5p : lcmUpTo (5 * m) ^ (7 * 800) ≤ 2 ^ (1243 * (5 * m) * 7) := by
      rw [show 7 * 800 = 800 * 7 by decide, Nat.pow_mul, Nat.pow_mul]
      exact Nat.pow_le_pow_left h5 7
    have h3p : lcmUpTo (3 * m) ^ (7 * 800) ≤ 2 ^ (1243 * (3 * m) * 7) := by
      rw [show 7 * 800 = 800 * 7 by decide, Nat.pow_mul, Nat.pow_mul]
      exact Nat.pow_le_pow_left h3 7
    have htail := pow5600_bound m hm_lo
    rw [Nat.pow_add] at htail
    calc lcmUpTo n ^ (800 * 7) * 2 ^ 252329
        ≤ lcmUpTo (30 * m) ^ (7 * 800) * 2 ^ 252329 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (dMono hnm.1) 5600)
      _ ≤ (2 * m) ^ (7 * 800) * C30 ^ ((6 * m + 6) * 800) *
            lcmUpTo (5 * m) ^ (7 * 800) * lcmUpTo (3 * m) ^ (7 * 800) * 2 ^ 252329 :=
          Nat.mul_le_mul_right _ hrec
      _ ≤ (2 * m) ^ 5600 * (2 ^ (191397 * m) * 2 ^ 191397) *
            2 ^ (1243 * (5 * m) * 7) * 2 ^ (1243 * (3 * m) * 7) * 2 ^ 252329 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl _) hC) h5p) h3p)
      _ = ((2 * m) ^ 5600 * (2 ^ 191397 * 2 ^ 252329)) *
            (2 ^ (191397 * m) * 2 ^ (1243 * (5 * m) * 7) * 2 ^ (1243 * (3 * m) * 7)) := by ac_rfl
      _ ≤ 2 ^ (25 * m) * (2 ^ (191397 * m) * 2 ^ (1243 * (5 * m) * 7) * 2 ^ (1243 * (3 * m) * 7)) :=
          Nat.mul_le_mul_right _ htail
      _ = 2 ^ (25 * m + (191397 * m + 1243 * (5 * m) * 7 + 1243 * (3 * m) * 7)) := by
          simp only [← Nat.pow_add]
      _ ≤ 2 ^ (1243 * n * 7 + 252329) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2 ^ (1243 * n * 7) * 2 ^ 252329 := Nat.pow_add ..

-- ============================================================================
-- Peak-Killing Kernel `R_7(x)` Stacked onto Chebyshev `M = 30 k = 10` (`1243/800`)
-- ============================================================================

private def scaleM (n : Nat) := (122 * n + 1) * lcmUpTo (122 * n)
private def M7 : Nat := 147 * 2 ^ 228
private abbrev Qmass : Nat := 3240000000 ^ 12 * 86 ^ 2
private def sizeR (n : Nat) := M7 ^ n
private def mass (n : Nat) := 30 * Qmass ^ n
private abbrev Terms := List (Int × Nat)

private def good (D : Nat) (p : Terms) : Prop :=
  ∀ t ∈ p, t.1.natAbs ≤ D ∧ 12 ^ (-t.1).toNat ∣ t.2

private def hasC (p : Terms) := ∃ m, (0, m) ∈ p ∧ 0 < m
private def ev (x : Rat) : Terms → Rat
  | [] => 0
  | t :: p => t.2 * (-x) ^ t.1 + ev x p

private def timesT (t : Int × Nat) (p : Terms) : Terms :=
  p.map (fun s => (t.1 + s.1, t.2 * s.2))
private def times (p q : Terms) : Terms := p.flatMap (fun t => timesT t q)

private theorem timesMem {p q : Terms} {t : Int × Nat} : t ∈ times p q ↔
    ∃ u ∈ p, ∃ v ∈ q, (u.1 + v.1, u.2 * v.2) = t := by
  simp [times, timesT]

private theorem timesGood {p q : Terms} {a b : Nat} (hp : good a p) (hq : good b q) :
    good (a + b) (times p q) := by
  intro t ht
  obtain ⟨u, hu, v, hv, rfl⟩ := timesMem.mp ht
  obtain ⟨h₁, h₂⟩ := hp u hu
  obtain ⟨h₃, h₄⟩ := hq v hv
  refine ⟨Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add h₁ h₃), ?_⟩
  have h := Nat.mul_dvd_mul h₂ h₄
  rw [← Nat.pow_add] at h
  exact Nat.dvd_trans (Nat.pow_dvd_pow 12 (by dsimp; omega)) h

private theorem timesC {p q : Terms} (hp : hasC p) (hq : hasC q) : hasC (times p q) := by
  obtain ⟨m, hm, h₁⟩ := hp
  obtain ⟨n, hn, h₂⟩ := hq
  exact ⟨m * n, timesMem.mpr ⟨_, hm, _, hn, rfl⟩, Nat.mul_pos h₁ h₂⟩

private theorem timesEv (p q : Terms) (x : Rat) (hx : x ≠ 0) :
    ev x (times p q) = ev x p * ev x q := by
  have ap (s t : Terms) : ev x (s ++ t) = ev x s + ev x t := by
    induction s <;> simp_all [ev, Rat.add_assoc, Rat.zero_add]
  have mt (u : Int × Nat) : ev x (timesT u q) = u.2 * (-x) ^ u.1 * ev x q := by
    induction q with
    | nil => simp [timesT, ev]
    | cons t q ih =>
      change (↑(u.2 * t.2) : Rat) * (-x) ^ (u.1 + t.1) + ev x (timesT u q) = _
      rw [ih, Rat.natCast_mul, Rat.zpow_add (by grind : -x ≠ 0), ev]
      grind
  induction p with
  | nil => simp [times, ev]
  | cons t p ih =>
    change ev x (timesT t q ++ times p q) = _
    rw [ap, mt, ih, ev, Rat.add_mul]

private def Expansion (D : Nat) (f : Rat → Rat) : Prop :=
  ∃ p, good D p ∧ hasC p ∧ ∀ x, x ≠ 0 → ev x p = f x

private theorem Expansion.mul {D E : Nat} {f g : Rat → Rat}
    (hf : Expansion D f) (hg : Expansion E g) :
    Expansion (D + E) (fun x => f x * g x) := by
  obtain ⟨p, hp, cp, ep⟩ := hf
  obtain ⟨q, hq, cq, eq⟩ := hg
  refine ⟨times p q, timesGood hp hq, timesC cp cq, fun x hx => ?_⟩
  rw [timesEv _ _ _ hx, ep x hx, eq x hx]

private theorem Expansion.pow {D : Nat} {f : Rat → Rat}
    (hf : Expansion D f) (n : Nat) : Expansion (D * n) (fun x => (f x) ^ n) := by
  induction n with
  | zero =>
    refine ⟨[(0, 1)], ?_, ⟨1, by simp, by decide⟩, ?_⟩
    · simp [good]
    · intro x _; simp [ev, Rat.add_zero]
  | succ n ih =>
    rw [Nat.mul_succ]
    simp only [Rat.pow_succ]
    exact ih.mul hf

private def quad (x : Rat) := 7 - x - 12 / x
private def cubic (x : Rat) := 16 - 7 * x + x ^ 2 - 12 / x
private def R0 (x : Rat) := cubic x ^ 3 * quad x ^ 4
private def peak (x : Rat) := 42 - 7 * x - 60 / x
private def R (x : Rat) := R0 x ^ 12 * peak x ^ 2
private def F (n : Nat) (x : Rat) := (3 - x) * R x ^ n

private def kernelF (rev : Bool) (n : Nat) (x : Rat) :=
  (if rev then 12 - 36 / x else 3 - x) * R x ^ n

private theorem expandF (rev : Bool) (n : Nat) : Expansion (122 * n + 1) (kernelF rev n) := by
  have hz (x : Rat) : (-x) ^ (-1 : Int) = -(x⁻¹) := by
    rw [Rat.zpow_neg, Rat.zpow_one]
    grind
  have hl : Expansion 1 (fun x => if rev then 12 - 36 / x else 3 - x) := by
    cases rev
    · refine ⟨[(0, 3), (1, 1)], ?_, ⟨3, by simp, by decide⟩, ?_⟩
      · simp [good]
      · intro x hx; simp [ev]; grind
    · refine ⟨[(0, 12), (-1, 36)], ?_, ⟨12, by simp, by decide⟩, ?_⟩
      · simp [good] <;> decide
      · intro x hx; simp [ev, hz]; grind
  have hq : Expansion 1 quad := by
    refine ⟨[(0, 7), (1, 1), (-1, 12)], ?_, ⟨7, by simp, by decide⟩, ?_⟩
    · simp [good]
    · intro x hx; simp [ev, quad, hz]; grind
  have hc : Expansion 2 cubic := by
    refine ⟨[(0, 16), (1, 7), (2, 1), (-1, 12)], ?_, ⟨16, by simp, by decide⟩, ?_⟩
    · simp [good]
    · intro x hx
      have h₂ : (-x) ^ (2 : Int) = (-x) ^ 2 := rfl
      simp [ev, cubic, hz, h₂]; grind
  have h0 : Expansion 10 R0 := (hc.pow 3).mul (hq.pow 4)
  have ht : Expansion 1 peak := by
    refine ⟨[(0, 42), (1, 7), (-1, 60)], ?_, ⟨42, by simp, by decide⟩, ?_⟩
    · simp [good] <;> decide
    · intro x hx; simp [ev, peak, hz]; grind
  have hr : Expansion 122 R := (h0.pow 12).mul (ht.pow 2)
  rw [Nat.add_comm]
  exact hl.mul (hr.pow n)

private def hor (u v : Rat) : List Nat → Rat
  | [] => 0
  | c :: cs => c * u ^ cs.length + v * hor u v cs

private def grow (a b : Nat) (cs : List Nat) : Nat → List Nat
  | 0 => cs
  | n + 1 => linear a b 0 (grow a b cs n)

private theorem horLinear (a b : Nat) (u v : Rat) (cs : List Nat) (k : Nat) :
    hor u v (linear a b k cs) = k * u ^ cs.length + (a * u + b * v) * hor u v cs := by
  have len (ts : List Nat) (m : Nat) : (linear a b m ts).length = ts.length + 1 := by
    induction ts generalizing m <;> simp_all [linear]
  induction cs generalizing k with
  | nil => simp [linear, hor, Rat.add_zero]
  | cons c cs ih =>
    rw [linear, hor, len, ih, hor, List.length_cons, Rat.pow_succ, Rat.natCast_add,
      Rat.natCast_mul, Rat.natCast_mul]
    grind

private theorem horGrow (a b : Nat) (u v : Rat) (cs : List Nat) (n : Nat) :
    hor u v (grow a b cs n) = (a * u + b * v) ^ n * hor u v cs := by
  induction n with
  | zero => simp [grow]
  | succ n ih =>
    rw [grow, horLinear, ih, Rat.pow_succ]
    grind

private def dominates : List Nat → List Nat → Bool
  | [], [] => true
  | c :: cs, d :: ds => decide (d < c) && dominates cs ds
  | _, _ => false

private theorem horLe (u v : Rat) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (cs ds : List Nat) (h : dominates cs ds = true) :
    ds.length = cs.length ∧ hor u v ds ≤ hor u v cs := by
  induction cs generalizing ds with
  | nil => cases ds <;> simp_all [dominates, hor]
  | cons c cs ih =>
    cases ds with
    | nil => contradiction
    | cons e es =>
      simp only [dominates, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hl, he⟩ := ih es h.2
      refine ⟨by simp [hl], ?_⟩
      rw [hor, hor, hl]
      have := Rat.mul_le_mul_of_nonneg_left he hv
      have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (Nat.le_of_lt h.1))
        (Rat.pow_nonneg (n := cs.length) hu)
      grind

private theorem horLt (u v : Rat) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    (cs ds : List Nat) (h : dominates cs ds = true) (hne : cs ≠ []) :
    hor u v ds < hor u v cs := by
  induction cs generalizing ds with
  | nil => contradiction
  | cons c cs ih =>
    cases ds with
    | nil => contradiction
    | cons e es =>
      simp only [dominates, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hl, he⟩ := horLe u v hu hv cs es h.2
      rw [hor, hor, hl]
      have lt := Rat.natCast_lt_natCast.mpr h.1
      have le := Rat.mul_le_mul_of_nonneg_left he hv
      by_cases hp : 0 < u ^ cs.length
      · have := Rat.mul_lt_mul_of_pos_right lt hp
        grind
      have hn : cs ≠ [] := by intro eq; rw [eq, List.length_nil, Rat.pow_zero] at hp; grind
      have hv' : 0 < v := by
        have hzero : ¬ 0 < u := fun hpos => hp (Rat.pow_pos hpos)
        grind
      have := Rat.mul_lt_mul_of_pos_left (ih es h.2 hn) hv'
      have := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt lt) (Rat.pow_nonneg (n := cs.length) hu)
      grind

private theorem linearNE (a b k : Nat) (cs : List Nat) : linear a b k cs ≠ [] := by
  cases cs <;> simp [linear]

private def cert (W l r d a b c e f g : Nat) :=
  dominates (grow 1 1 (grow l r [d ^ 10] 7) 10)
    (grow f g (grow c e (grow a b [W] 6) 7) 4)

private theorem horOne (d : Nat) (u v : Rat) : hor u v [d] = d := by
  simp [hor, Rat.add_zero]

private theorem useCert (W l r d a b c e f g : Nat) (hc : cert W l r d a b c e f g = true)
    (u v x y : Rat) (hd : 0 < (d : Rat)) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u + v = 1) (hw : l * u + r * v = d * x) (ha : a * u + b * v = d * (x - 2))
    (hb : c * u + e * v = d * y) (hf : f * u + g * v = d * (4 - x)) :
    (W : Rat) * ((x - 2) ^ 6 * y ^ 7 * (4 - x) ^ 4) < x ^ 7 := by
  unfold cert at hc
  have he := horLt u v hu hv h _ _ hc (linearNE 1 1 0 (grow 1 1 (grow l r [d ^ 10] 7) 9))
  simp only [horGrow, horOne, hw, ha, hb, hf, Rat.natCast_pow, Rat.natCast_ofNat,
    Rat.one_mul, h] at he
  apply Rat.lt_of_mul_lt_mul_left (c := (d : Rat) ^ 17) _ (Rat.le_of_lt (Rat.pow_pos hd))
  rw [Lean.Grind.CommSemiring.mul_pow (d : Rat) x,
      Lean.Grind.CommSemiring.mul_pow (d : Rat) (x - 2),
      Lean.Grind.CommSemiring.mul_pow (d : Rat) y,
      Lean.Grind.CommSemiring.mul_pow (d : Rat) (4 - x)] at he
  grind

private theorem Ridentity (x : Rat) (hx : 0 < x) :
    x ^ 7 * R0 x = (x - 2) ^ 6 * (x - 3) ^ 7 * (4 - x) ^ 4 := by
  have h : x * cubic x = (x - 2) ^ 2 * (x - 3) := by unfold cubic; grind
  have g : x * quad x = (x - 3) * (4 - x) := by unfold quad; grind
  have aux (a b c d e : Rat) (hp : x * a = b ^ 2 * c) (hq : x * d = c * e) :
      x ^ 7 * (a ^ 3 * d ^ 4) = b ^ 6 * c ^ 7 * e ^ 4 := by
    calc
      _ = (x * a) ^ 3 * (x * d) ^ 4 := by grind
      _ = _ := by rw [hp, hq]; grind
  exact aux _ _ _ _ _ h g

private theorem ratPowLe {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) (n : Nat) : x ^ n ≤ y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih hx)
      (Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (Rat.le_trans hx h)))

private theorem evenPower (r : Rat) (a : -1 ≤ r) (b : r ≤ 1) (n : Nat)
    (he : ∃ k, n = 2 * k) : 0 ≤ r ^ n ∧ r ^ n ≤ 1 := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero => simp; decide
  | succ k ih =>
    rw [Nat.mul_succ, Lean.Grind.Semiring.pow_add]
    have h : 0 ≤ r ^ 2 := by
      rcases Rat.le_total (a := 0) (b := r) with hr | hr
      · exact Rat.pow_nonneg hr
      · have := Rat.mul_nonneg (by grind : 0 ≤ -r) (by grind : 0 ≤ -r)
        grind
    have := Rat.mul_nonneg (by grind : 0 ≤ 1 - r) (by grind : 0 ≤ 1 + r)
    exact ⟨Rat.mul_nonneg ih.1 h, Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
      (by grind : r ^ 2 ≤ 1) ih.1) (by grind)⟩

private theorem sqPos (x : Rat) : 0 ≤ x ^ 2 := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.pow_nonneg h
  have := Rat.pow_nonneg (n := 2) (by grind : 0 ≤ -x)
  grind

private theorem joinEst (r z w b : Rat) (hw : 0 < w)
    (h : -1 ≤ w * r ∧ w * r ≤ 1) (g : -b ≤ 1000000 * z ∧ 1000000 * z ≤ b)
    (budget : (M7 : Rat) * b ^ 2 ≤ w ^ 12 * 1000000 ^ 2) :
    0 ≤ (M7 : Rat) * (r ^ 12 * z ^ 2) ∧ (M7 : Rat) * (r ^ 12 * z ^ 2) ≤ 1 := by
  have hm : 0 ≤ (M7 : Rat) := Rat.natCast_nonneg
  have hp : 0 ≤ r ^ 12 := by
    have := Rat.pow_nonneg (n := 6) (sqPos r)
    grind
  have hz := sqPos z
  have hz' : (1000000 * z) ^ 2 ≤ b ^ 2 := by
    have := Rat.mul_nonneg (by grind : 0 ≤ b - 1000000 * z) (by grind : 0 ≤ b + 1000000 * z)
    grind
  have he := (evenPower _ h.1 h.2 12 ⟨6, rfl⟩).2
  have bound := Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right he (sqPos (1000000 * z)))
    (by rw [Rat.one_mul]; exact hz' : 1 * (1000000 * z) ^ 2 ≤ b ^ 2)
  have ht := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left bound hm) budget
  refine ⟨Rat.mul_nonneg hm (Rat.mul_nonneg hp hz), ?_⟩
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos (Rat.pow_pos (n := 12) hw)
    (by decide : (0 : Rat) < 1000000 ^ 2))
  rw [Lean.Grind.CommSemiring.mul_pow, Lean.Grind.CommSemiring.mul_pow] at ht
  grind

private def polar (d l r : Rat) := 1000000 * (42 * d * (l + r) - 14 * l * r - 120 * d ^ 2)
private abbrev Qcheck (d b l r : Rat) :=
  -(b * d * (l + r)) ≤ polar d l r ∧ polar d l r ≤ b * d * (l + r)

private theorem qEstimate (d b l r u v x : Rat) (hd : 0 < d) (hx : 0 < x)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1) (he : l * u + r * v = d * x)
    (a : Qcheck d b l l) (c : Qcheck d b l r) (e : Qcheck d b r r) :
    -b ≤ 1000000 * peak x ∧ 1000000 * peak x ≤ b := by
  have combine (s t f g : Rat) (h : -t ≤ s ∧ s ≤ t) (k : 0 ≤ f) (hg : g = f * s) :
      -(f * t) ≤ g ∧ g ≤ f * t := by
    have := Rat.mul_le_mul_of_nonneg_left h.1 k
    have := Rat.mul_le_mul_of_nonneg_left h.2 k
    grind
  have h₁ := combine _ _ (u ^ 2) _ a (sqPos _) rfl
  have h₂ := combine _ _ (2 * u * v) _ c (Rat.mul_nonneg (Rat.mul_nonneg (by decide) hu) hv) rfl
  have h₃ := combine _ _ (v ^ 2) _ e (sqPos _) rfl
  have eq : u ^ 2 * polar d l l + 2 * u * v * polar d l r + v ^ 2 * polar d r r =
      2 * d ^ 2 * x * (1000000 * peak x) := by
    unfold polar peak
    have h₁ := congrArg (fun t => t ^ 2) he
    have h₂ := congrArg (fun t => t * (u + v)) he
    have h₃ := congrArg (fun t => t ^ 2) hs
    grind
  have eq' : u ^ 2 * (b * d * (l + l)) + 2 * u * v * (b * d * (l + r)) + v ^ 2 * (b * d * (r + r)) =
      2 * d ^ 2 * x * b := by
    have := congrArg (fun t => b * d * t * (u + v)) he
    grind
  have pos := Rat.mul_pos (Rat.mul_pos (by decide : (0 : Rat) < 2) (Rat.pow_pos (n := 2) hd)) hx
  exact ⟨Rat.le_of_mul_le_mul_left (by grind) pos, Rat.le_of_mul_le_mul_left (by grind) pos⟩

private def On (l r : Rat) : Prop :=
  ∀ x : Rat, l ≤ x → x ≤ r → 0 ≤ (M7 : Rat) * R x ∧ (M7 : Rat) * R x ≤ 1

private theorem splice {l m r : Rat} (a : On l m) (b : On m r) : On l r := by
  intro x hx hy
  exact (Rat.le_total (a := x) (b := m)).elim (a x hx) (fun h => b x h hy)

private theorem rEstimate (x y w : Rat) (hx : 0 < x) (hy : y = 3 - x ∨ y = x - 3)
    (hn : 0 ≤ y) (hw : 0 < w)
    (h : w * ((x - 2) ^ 6 * y ^ 7 * (4 - x) ^ 4) < x ^ 7) :
    -1 ≤ w * R0 x ∧ w * R0 x ≤ 1 := by
  have hp : 0 < x ^ 7 := Rat.pow_pos hx
  have even (a : Rat) (n : Nat) : 0 ≤ (a ^ 2) ^ n := Rat.pow_nonneg (sqPos _)
  have ha : 0 ≤ (x - 2) ^ 6 := by have := even (x - 2) 3; grind
  have hb : 0 ≤ (4 - x) ^ 4 := by have := even (4 - x) 2; grind
  have hh := Rat.mul_nonneg (Rat.le_of_lt hw)
    (Rat.mul_nonneg (Rat.mul_nonneg ha (Rat.pow_nonneg (n := 7) hn)) hb)
  have e := Ridentity x hx
  have ht := congrArg (fun t => w * t) e
  rcases hy with hy | hy <;> subst y <;>
    exact ⟨Rat.le_of_mul_le_mul_left (by grind) hp, Rat.le_of_mul_le_mul_left (by grind) hp⟩

private theorem leaf (l r d W b a a' c c' f f' : Nat)
    (hc : cert W l r d a a' c c' f f' = true)
    (hd : 0 < (d : Rat) ∧ 0 < (W : Rat) ∧ (r : Rat) = l + 1 ∧
      (a : Rat) = l - 2 * d ∧ (a' : Rat) = r - 2 * d ∧
      (f : Rat) = 4 * d - l ∧ (f' : Rat) = 4 * d - r ∧
      (((c : Rat) = 3 * d - l ∧ (c' : Rat) = 3 * d - r) ∨ ((c : Rat) = l - 3 * d ∧ (c' : Rat) = r - 3 * d)))
    (hq : Qcheck d b l l ∧ Qcheck d b l r ∧ Qcheck d b r r)
    (hb : M7 * b ^ 2 ≤ W ^ 12 * 1000000 ^ 2) : On ((l : Rat) / d) ((r : Rat) / d) := by
  intro x hl hr
  obtain ⟨dp, wp, eq, ha, ha', hf, hf', side⟩ := hd
  let u := (r : Rat) - d * x
  let v := (d : Rat) * x - l
  have hu : 0 ≤ u := by
    have := Rat.mul_le_mul_of_nonneg_right hr (Rat.le_of_lt dp)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt dp)] at this
    unfold u; grind
  have hv : 0 ≤ v := by
    have := Rat.mul_le_mul_of_nonneg_right hl (Rat.le_of_lt dp)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt dp)] at this
    unfold v; grind
  have hs : u + v = 1 := by unfold u v; grind
  have he : l * u + r * v = d * x := by unfold u v; grind
  have hp : 0 < x := by
    have := Rat.natCast_nonneg (a := a)
    apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt dp)
    unfold v at hv; grind
  have hy : ∃ y : Rat, (y = 3 - x ∨ y = x - 3) ∧ c * u + c' * v = d * y := by
    rcases side with s | s
    · exact ⟨3 - x, .inl rfl, by grind⟩
    · exact ⟨x - 3, .inr rfl, by grind⟩
  obtain ⟨y, hy, ey⟩ := hy
  have yp : 0 ≤ y := by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := c)) hu
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := c')) hv
    exact Rat.le_of_mul_le_mul_left (by grind) dp
  have h := useCert _ _ _ _ _ _ _ _ _ _ hc u v x y dp hu hv hs he (by grind) ey (by grind)
  have ht := Rat.natCast_le_natCast.mpr hb
  simp only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] at ht
  exact joinEst _ _ _ _ wp (rEstimate x y W hp hy yp wp h)
    (qEstimate d b l r u v x dp hp hu hv hs he hq.1 hq.2.1 hq.2.2) ht

private theorem endpoints {l r a b : Rat} (h : On l r) (hl : l = a) (hr : r = b) :
    On a b := by rw [← hl, ← hr]; exact h

private theorem arc0 : On 2 (9 / 4) :=
  endpoints (leaf 8 9 4 955116 2000000 0 1 4 3 8 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc1 : On (9 / 4) (73 / 32) :=
  endpoints (leaf 72 73 32 751206 416667 8 9 24 23 56 55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc2 : On (73 / 32) (37 / 16) :=
  endpoints (leaf 73 74 32 645042 270120 9 10 23 22 55 54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc3 : On (37 / 16) (19 / 8) :=
  endpoints (leaf 37 38 16 587632 133446 5 6 11 10 27 26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc4 : On (19 / 8) (305 / 128) :=
  endpoints (leaf 304 305 128 590043 139985 48 49 80 79 208 207 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc5 : On (305 / 128) (153 / 64) :=
  endpoints (leaf 305 306 128 593951 167586 49 50 79 78 207 206 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc6 : On (153 / 64) (613 / 256) :=
  endpoints (leaf 612 613 256 600065 181186 100 101 156 155 412 411 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc7 : On (613 / 256) (1227 / 512) :=
  endpoints (leaf 1226 1227 512 603956 187935 202 203 310 309 822 821 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc8 : On (1227 / 512) (307 / 128) :=
  endpoints (leaf 1227 1228 512 606112 194651 203 204 309 308 821 820 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc9 : On (307 / 128) (2457 / 1024) :=
  endpoints (leaf 2456 2457 1024 608410 197997 408 409 616 615 1640 1639 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc10 : On (2457 / 1024) (1229 / 512) :=
  endpoints (leaf 2457 2458 1024 609612 201334 409 410 615 614 1639 1638 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc11 : On (1229 / 512) (2459 / 1024) :=
  endpoints (leaf 2458 2459 1024 610851 204664 410 411 614 613 1638 1637 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc12 : On (2459 / 1024) (615 / 256) :=
  endpoints (leaf 2459 2460 1024 612125 207984 411 412 613 612 1637 1636 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc13 : On (615 / 256) (4921 / 2048) :=
  endpoints (leaf 4920 4921 2048 613435 209642 824 825 1224 1223 3272 3271 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc14 : On (4921 / 2048) (2461 / 1024) :=
  endpoints (leaf 4921 4922 2048 614104 211297 825 826 1223 1222 3271 3270 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc15 : On (2461 / 1024) (4923 / 2048) :=
  endpoints (leaf 4922 4923 2048 614781 212950 826 827 1222 1221 3270 3269 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc16 : On (4923 / 2048) (1231 / 512) :=
  endpoints (leaf 4923 4924 2048 615468 214601 827 828 1221 1220 3269 3268 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc17 : On (1231 / 512) (4925 / 2048) :=
  endpoints (leaf 4924 4925 2048 616164 216251 828 829 1220 1219 3268 3267 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc18 : On (4925 / 2048) (2463 / 1024) :=
  endpoints (leaf 4925 4926 2048 616869 217898 829 830 1219 1218 3267 3266 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc19 : On (2463 / 1024) (4927 / 2048) :=
  endpoints (leaf 4926 4927 2048 617584 219543 830 831 1218 1217 3266 3265 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc20 : On (4927 / 2048) (77 / 32) :=
  endpoints (leaf 4927 4928 2048 618307 221186 831 832 1217 1216 3265 3264 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc21 : On (77 / 32) (4929 / 2048) :=
  endpoints (leaf 4928 4929 2048 619040 222826 832 833 1216 1215 3264 3263 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc22 : On (4929 / 2048) (2465 / 1024) :=
  endpoints (leaf 4929 4930 2048 619782 224465 833 834 1215 1214 3263 3262 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc23 : On (2465 / 1024) (4931 / 2048) :=
  endpoints (leaf 4930 4931 2048 620533 226102 834 835 1214 1213 3262 3261 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc24 : On (4931 / 2048) (1233 / 512) :=
  endpoints (leaf 4931 4932 2048 621293 227737 835 836 1213 1212 3261 3260 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc25 : On (1233 / 512) (4933 / 2048) :=
  endpoints (leaf 4932 4933 2048 622063 229369 836 837 1212 1211 3260 3259 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc26 : On (4933 / 2048) (2467 / 1024) :=
  endpoints (leaf 4933 4934 2048 622842 231000 837 838 1211 1210 3259 3258 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc27 : On (2467 / 1024) (4935 / 2048) :=
  endpoints (leaf 4934 4935 2048 623630 232629 838 839 1210 1209 3258 3257 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc28 : On (4935 / 2048) (617 / 256) :=
  endpoints (leaf 4935 4936 2048 624428 234255 839 840 1209 1208 3257 3256 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc29 : On (617 / 256) (4937 / 2048) :=
  endpoints (leaf 4936 4937 2048 625235 235880 840 841 1208 1207 3256 3255 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc30 : On (4937 / 2048) (2469 / 1024) :=
  endpoints (leaf 4937 4938 2048 626052 237502 841 842 1207 1206 3255 3254 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc31 : On (2469 / 1024) (4939 / 2048) :=
  endpoints (leaf 4938 4939 2048 626878 239123 842 843 1206 1205 3254 3253 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc32 : On (4939 / 2048) (1235 / 512) :=
  endpoints (leaf 4939 4940 2048 627713 240741 843 844 1205 1204 3253 3252 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc33 : On (1235 / 512) (2471 / 1024) :=
  endpoints (leaf 2470 2471 1024 628558 243972 422 423 602 601 1626 1625 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc34 : On (2471 / 1024) (309 / 128) :=
  endpoints (leaf 2471 2472 1024 630277 247194 423 424 601 600 1625 1624 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc35 : On (309 / 128) (2473 / 1024) :=
  endpoints (leaf 2472 2473 1024 632034 250408 424 425 600 599 1624 1623 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc36 : On (2473 / 1024) (1237 / 512) :=
  endpoints (leaf 2473 2474 1024 633830 253615 425 426 599 598 1623 1622 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc37 : On (1237 / 512) (619 / 256) :=
  endpoints (leaf 1237 1238 512 635664 260003 213 214 299 298 811 810 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc38 : On (619 / 256) (1239 / 512) :=
  endpoints (leaf 1238 1239 512 639451 266359 214 215 298 297 810 809 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc39 : On (1239 / 512) (155 / 64) :=
  endpoints (leaf 1239 1240 512 643396 272682 215 216 297 296 809 808 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc40 : On (155 / 64) (621 / 256) :=
  endpoints (leaf 620 621 256 647502 285232 108 109 148 147 404 403 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc41 : On (621 / 256) (311 / 128) :=
  endpoints (leaf 621 622 256 656206 297654 109 110 147 146 403 402 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc42 : On (311 / 128) (39 / 16) :=
  endpoints (leaf 311 312 128 665582 322116 55 56 73 72 201 200 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc43 : On (39 / 16) (79 / 32) :=
  endpoints (leaf 78 79 32 686445 414953 14 15 18 17 50 49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc44 : On (79 / 32) (5 / 2) :=
  endpoints (leaf 79 80 32 802444 500000 15 16 17 16 49 48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc45 : On (5 / 2) 3 :=
  endpoints (leaf 5 6 2 987654 1090910 1 2 1 0 3 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc46 : On 3 (7 / 2) :=
  endpoints (leaf 6 7 2 1156801 1000000 2 3 0 1 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc47 : On (7 / 2) (57 / 16) :=
  endpoints (leaf 56 57 16 766644 357143 24 25 8 9 8 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc48 : On (57 / 16) (115 / 32) :=
  endpoints (leaf 114 115 32 666676 220395 50 51 18 19 14 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc49 : On (115 / 32) (29 / 8) :=
  endpoints (leaf 115 116 32 606388 148098 51 52 19 20 13 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc50 : On (29 / 8) (59 / 16) :=
  endpoints (leaf 58 59 16 574383 83687 26 27 10 11 6 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc51 : On (59 / 16) (237 / 64) :=
  endpoints (leaf 236 237 64 579899 124407 108 109 44 45 20 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc52 : On (237 / 64) (119 / 32) :=
  endpoints (leaf 237 238 64 592894 165704 109 110 45 46 19 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc53 : On (119 / 32) (239 / 64) :=
  endpoints (leaf 238 239 64 615300 207571 110 111 46 47 18 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc54 : On (239 / 64) (15 / 4) :=
  endpoints (leaf 239 240 64 648883 250000 111 112 47 48 17 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc55 : On (15 / 4) (61 / 16) :=
  endpoints (leaf 60 61 16 696308 425205 28 29 12 13 4 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc56 : On (61 / 16) (31 / 8) :=
  endpoints (leaf 61 62 16 1142963 608871 29 30 13 14 3 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
private theorem arc57 : On (31 / 8) 4 :=
  endpoints (leaf 31 32 8 3149182 1000000 15 16 7 8 1 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private theorem Rsmall : On 2 4 :=
  splice (splice (splice arc0 (splice (splice (splice arc1 arc2) arc3) (splice (splice (splice (splice arc4 arc5) (splice (splice arc6 (splice arc7 arc8)) (splice (splice (splice arc9 arc10) (splice arc11 arc12)) (splice (splice (splice arc13 arc14) (splice arc15 arc16)) (splice (splice arc17 arc18) (splice arc19 arc20)))))) (splice (splice (splice (splice (splice (splice arc21 arc22) (splice arc23 arc24)) (splice (splice arc25 arc26) (splice arc27 arc28))) (splice (splice (splice arc29 arc30) (splice arc31 arc32)) (splice arc33 arc34))) (splice (splice (splice arc35 arc36) arc37) (splice arc38 arc39))) (splice (splice arc40 arc41) arc42))) (splice arc43 arc44)))) arc45)
    (splice arc46 (splice (splice (splice arc47 (splice arc48 arc49)) (splice arc50 (splice (splice arc51 arc52) (splice arc53 arc54)))) (splice (splice arc55 arc56) arc57)))

private theorem Fbound (n : Nat) (x : Rat) (hl : 2 ≤ x) (hr : x ≤ 4) :
    (x ≤ 3 → 0 ≤ sizeR n * F n x ∧ sizeR n * F n x ≤ 1) ∧
    (3 ≤ x → -1 ≤ sizeR n * F n x ∧ sizeR n * F n x ≤ 0) := by
  obtain ⟨a, b⟩ := Rsmall x hl hr
  have c := Rat.pow_nonneg (n := n) a
  have d := ratPowLe a b n
  rw [Lean.Grind.CommSemiring.mul_pow] at c d
  have one : (1 : Rat) ^ n = 1 := Lean.Grind.Semiring.one_pow n
  rw [one] at d
  have h : (sizeR n : Rat) * F n x = (3 - x) * ((M7 : Rat) ^ n * R x ^ n) := by
    unfold sizeR F
    rw [Rat.natCast_pow]
    grind
  rw [h]
  constructor
  · intro hx
    exact ⟨Rat.mul_nonneg (by grind) c,
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left d (by grind)) (by grind)⟩
  · intro hx
    have := Rat.mul_nonneg (by grind : 0 ≤ x - 3) c
    have := Rat.mul_le_mul_of_nonneg_left d (by grind : 0 ≤ x - 3)
    grind

private def Within (e b : Rat) : Prop := -b ≤ e ∧ e ≤ b

private theorem Within.add {e b f c : Rat} (h : Within e b) (g : Within f c) :
    Within (e + f) (b + c) := by unfold Within at *; grind

private theorem Within.scale {e b : Rat} (h : Within e b) (z : Rat) :
    Within (z * e) (z.abs * b) := by
  unfold Within at *
  rcases Rat.le_total (a := 0) (b := z) with hz | hz
  · rw [Rat.abs_of_nonneg hz]
    have := Rat.mul_le_mul_of_nonneg_left h.1 hz
    have := Rat.mul_le_mul_of_nonneg_left h.2 hz
    grind
  · rw [Rat.abs_of_nonpos hz]
    have := Rat.mul_le_mul_of_nonneg_left h.1 (by grind : 0 ≤ -z)
    have := Rat.mul_le_mul_of_nonneg_left h.2 (by grind : 0 ≤ -z)
    grind

private theorem secant (x y k : Rat) (hx : 0 < x) (hxy : x ≤ y)
    (he : k * (y - x) = x) (i : Nat) :
    i * x ^ i ≤ k * (y ^ i - x ^ i) ∧ k * (y ^ i - x ^ i) ≤ i * y ^ i := by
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
    have eq := congrArg (fun z => z * y ^ i) he
    rw [Rat.natCast_add, Rat.pow_succ, Rat.pow_succ]
    grind

private theorem monomial (j : Int) (hj : j ≠ 0) :
    ∃ V : Rat → Rat, ∀ x y k : Rat, 0 < x → x ≤ y → k * (y - x) = x →
      Within (k * (y ^ j / j - x ^ j / j) - x ^ j) (V y - V x) := by
  let i := j.natAbs
  have hi : 0 < (i : Rat) := Rat.natCast_pos.mpr (Int.natAbs_pos.mpr hj)
  rcases Int.natAbs_eq j with e | e
  · refine ⟨fun x => x ^ i, fun x y k hx hxy he => ?_⟩
    have hh := secant x y k hx hxy he i
    rw [show j = (i : Int) from e, Rat.zpow_natCast, Rat.zpow_natCast, Rat.intCast_natCast]
    have h₁ : x ^ i ≤ k * (y ^ i / i - x ^ i / i) := Rat.le_of_mul_le_mul_left (by grind) hi
    have h₂ : k * (y ^ i / i - x ^ i / i) ≤ y ^ i := Rat.le_of_mul_le_mul_left (by grind) hi
    unfold Within; grind
  · refine ⟨fun x => -((x ^ i : Rat)⁻¹), fun x y k hx hxy he => ?_⟩
    have hh := secant x y k hx hxy he i
    rw [show j = -(i : Int) from e, Rat.zpow_neg, Rat.zpow_neg, Rat.zpow_natCast,
      Rat.zpow_natCast, Rat.intCast_neg, Rat.intCast_natCast]
    have hp : 0 < x ^ i := Rat.pow_pos hx
    have hq : 0 < y ^ i := Rat.pow_pos (by grind)
    have hpq := Rat.mul_pos (Rat.mul_pos hi hp) hq
    have h₁ : (y ^ i)⁻¹ ≤ k * ((y ^ i)⁻¹ / (-↑i) - (x ^ i)⁻¹ / (-↑i)) :=
      Rat.le_of_mul_le_mul_left (by grind) hpq
    have h₂ : k * ((y ^ i)⁻¹ / (-↑i) - (x ^ i)⁻¹ / (-↑i)) ≤ (x ^ i)⁻¹ :=
      Rat.le_of_mul_le_mul_left (by grind) hpq
    unfold Within; grind

private theorem monSign (m : Nat) (j : Int) :
    ∃ z : Rat, ∀ x : Rat, m * (-x) ^ j = z * x ^ j := by
  obtain ⟨i, e | e⟩ : ∃ i : Nat, j = (i : Int) ∨ j = -(i : Int) := ⟨_, Int.natAbs_eq j⟩
  · refine ⟨m * (-1 : Rat) ^ i, fun x => ?_⟩
    have h : (-x) ^ i = (-1 : Rat) ^ i * x ^ i := by
      rw [← Lean.Grind.CommSemiring.mul_pow]; congr 1; grind
    rw [e, Rat.zpow_natCast, Rat.zpow_natCast, h]
    grind
  · refine ⟨m * ((-1 : Rat) ^ i)⁻¹, fun x => ?_⟩
    have h : (-x) ^ i = (-1 : Rat) ^ i * x ^ i := by
      rw [← Lean.Grind.CommSemiring.mul_pow]; congr 1; grind
    rw [e, Rat.zpow_neg, Rat.zpow_neg, Rat.zpow_natCast, Rat.zpow_natCast, h, Rat.inv_mul_rev]
    grind

private theorem integralMon (j : Int) (m v : Nat)
    (hm : 12 ^ (-j).toNat ∣ m) (hv : 0 < v) (hd : v ∣ 12) :
    ∃ z : Int, (m : Rat) * (-(v : Rat)) ^ j = z := by
  obtain ⟨i, e | e⟩ : ∃ i : Nat, j = (i : Int) ∨ j = -(i : Int) := ⟨_, Int.natAbs_eq j⟩
  · refine ⟨(m : Int) * (-(v : Int)) ^ i, ?_⟩
    rw [e, Rat.zpow_natCast, Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_neg,
      Rat.intCast_natCast, Rat.intCast_natCast]
  · rw [e, Int.neg_neg, Int.toNat_natCast] at hm
    have he : (-(v : Int)) ^ i ∣ (m : Int) := by
      apply Int.dvd_trans _ (Int.natCast_dvd_natCast.mpr hm)
      rw [Int.natCast_pow]
      obtain ⟨q, hq⟩ := Int.neg_dvd.mpr (Int.natCast_dvd_natCast.mpr hd)
      rw [hq, Int.mul_pow]
      exact ⟨_, rfl⟩
    obtain ⟨z, hz⟩ := he
    have he' := congrArg (fun t : Int => (t : Rat)) hz
    simp only [Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_neg, Rat.intCast_natCast] at he'
    have hpos : ((-(v : Rat)) ^ i : Rat) ≠ 0 := by
      have hv' := Rat.natCast_pos.mpr hv
      have h₁ := Rat.pow_pos (n := i) hv'
      have heq : (-(v : Rat)) ^ i * (-(v : Rat)) ^ i = ((v : Rat) ^ i) * ((v : Rat) ^ i) := by
        rw [← Lean.Grind.CommSemiring.mul_pow, ← Lean.Grind.CommSemiring.mul_pow]
        congr 1; grind
      have := Rat.mul_pos h₁ h₁
      grind
    refine ⟨z, ?_⟩
    rw [e, Rat.zpow_neg, Rat.zpow_natCast, he']
    grind

private def Model (M C : Nat) (f G V : Rat → Rat) : Prop :=
  (∀ v : Nat, 0 < v → v ∣ 12 → ∃ z : Int, (M : Rat) * G v = z) ∧
  ∀ x y k : Rat, 0 < x → x ≤ y → k * (y - x) = x →
    Within (k * (G y - G x) + C - f x) (V y - V x)

private theorem modelAtom (M m : Nat) (j : Int) (hj : j ≠ 0)
    (hd : j.natAbs ∣ M) (hm : 12 ^ (-j).toNat ∣ m) :
    ∃ G V, Model M 0 (fun x => m * (-x) ^ j) G V := by
  obtain ⟨V, hV⟩ := monomial j hj
  obtain ⟨z, hz⟩ := monSign m j
  refine ⟨fun x => m * (-x) ^ j / j, fun x => z.abs * V x, ?_, ?_⟩
  · intro v hv hdiv
    obtain ⟨b, hb⟩ := integralMon j m v hm hv hdiv
    obtain ⟨a, ha⟩ := Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr hd)
    have hr := congrArg (fun t : Int => (t : Rat)) ha
    rw [Rat.intCast_natCast, Rat.intCast_mul] at hr
    have hn : (j : Rat) ≠ 0 := fun h => hj (Rat.intCast_eq_zero_iff.mp h)
    refine ⟨a * b, ?_⟩
    dsimp only
    rw [hb, hr, Rat.intCast_mul]
    grind
  · intro x y k hx hxy he
    have hw := (hV x y k hx hxy he).scale z
    dsimp only
    rw [hz y, hz x]
    unfold Within at *
    grind

private theorem modelSum {M C D : Nat} {f g G H V W : Rat → Rat}
    (ha : Model M C f G V) (hb : Model M D g H W) :
    Model M (C + D) (fun x => f x + g x) (fun x => G x + H x) (fun x => V x + W x) := by
  constructor
  · intro v hv hd
    obtain ⟨a, ea⟩ := ha.1 v hv hd
    obtain ⟨b, eb⟩ := hb.1 v hv hd
    exact ⟨a + b, by rw [Rat.intCast_add]; grind⟩
  · intro x y k hx hxy he
    have ht := (ha.2 x y k hx hxy he).add (hb.2 x y k hx hxy he)
    rw [Rat.natCast_add]
    unfold Within at *
    grind

private def coeff (j : Int) : Terms → Nat
  | [] => 0
  | t :: ts => (if t.1 = j then t.2 else 0) + coeff j ts

private theorem saddle (p : Terms) :
    (↑(coeff 0 p) : Rat) ≤ ev (-2) p ∧ (hasC p → 0 < coeff 0 p) := by
  induction p with
  | nil => simp [coeff, ev, hasC] <;> exact Rat.le_refl
  | cons t p ih =>
    obtain ⟨j, m⟩ := t
    obtain ⟨hu, hc⟩ := ih
    constructor
    · simp only [coeff, ev, Rat.natCast_add]
      by_cases e : j = 0
      · simp [e]; grind
      · have hp := Rat.mul_nonneg (Rat.natCast_nonneg (a := m))
          (Rat.zpow_nonneg (n := j) (by decide : (0 : Rat) ≤ -(-2)))
        simp only [e, ↓reduceIte, Rat.natCast_ofNat]; grind
    · rintro ⟨b, hb, h₁⟩
      rcases List.mem_cons.mp hb with he | he
      · cases he
        simp only [coeff, ↓reduceIte]
        omega
      · exact Nat.add_pos_right _ (hc ⟨b, he, h₁⟩)

private theorem modelList (D M : Nat) (hd : ∀ k, 0 < k → k ≤ D → k ∣ M)
    (p : Terms) (hp : good D p) :
    ∃ G V, Model M (coeff 0 p) (fun x => ev x p) G V := by
  induction p with
  | nil =>
    refine ⟨fun _ => 0, fun _ => 0, ?_, ?_⟩
    · intro v _ _; exact ⟨0, by simp⟩
    · intro x y k _ _ _; simp [ev, coeff, Within]; grind
  | cons t p ih =>
    obtain ⟨j, m⟩ := t
    have hg : j.natAbs ≤ D ∧ 12 ^ (-j).toNat ∣ m := hp (j, m) (by simp)
    obtain ⟨G, V, hM⟩ := ih (fun s hs => hp s (by simp [hs]))
    by_cases hj : j = 0
    · subst j
      have hc : Model M m (fun x => m * (-x) ^ (0 : Int)) (fun _ => 0) (fun _ => 0) := by
        constructor
        · intro v _ _; exact ⟨0, by simp⟩
        · intro x y k _ _ _; simp [Within]; grind
      exact ⟨_, _, modelSum hc hM⟩
    · obtain ⟨A, B, hA⟩ := modelAtom M m j hj (hd _ (Int.natAbs_pos.mpr hj) hg.1) hg.2
      simp only [coeff, hj, ↓reduceIte]
      exact ⟨_, _, modelSum hA hM⟩

private theorem modelF (rev : Bool) (n : Nat) (hd : ∀ k, 0 < k → k ≤ 122 * n + 1 → k ∣ scaleM n) :
    ∃ C G V, 0 < C ∧ C ≤ mass n ∧ Model (scaleM n) C (kernelF rev n) G V := by
  obtain ⟨p, hp, h₁, h₂⟩ := expandF rev n
  obtain ⟨hc, he⟩ := saddle p
  obtain ⟨G, V, h⟩ := modelList _ _ hd p hp
  refine ⟨coeff 0 p, G, V, he h₁, ?_, h.1, ?_⟩
  · apply Rat.natCast_le_natCast.mp
    apply Rat.le_trans hc
    have atTwo : R (-2) = (↑Qmass : Rat) := by
      have h₀ : R0 (-2) = 3240000000 := by
        rw [R0, show cubic (-2) = 40 by unfold cubic; grind, show quad (-2) = 15 by unfold quad; grind]
        grind
      rw [R, h₀, show peak (-2) = 86 by unfold peak; grind]
      simp only [Qmass, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat]
    rw [h₂ _ (by decide), kernelF, mass, Rat.natCast_mul, Rat.natCast_pow, atTwo]
    exact Rat.mul_le_mul_of_nonneg_right (by cases rev <;> simp only [Rat.natCast_ofNat] <;> grind)
      (Rat.pow_nonneg Rat.natCast_nonneg)
  · intro x y k hx hxy hk
    rw [← h₂ x (Rat.ne_of_gt hx)]
    exact h.2 x y k hx hxy hk

private def H : Nat → Rat
  | 0 => 0
  | k + 1 => H k + (k : Rat)⁻¹

private theorem telescope (T V : Nat → Rat) (l r : Rat) (a b : Nat) (hab : a ≤ b)
    (h : ∀ k, a ≤ k → k < b →
      l - (V (k + 1) - V k) ≤ T (k + 1) - T k ∧ T (k + 1) - T k ≤ r + (V (k + 1) - V k)) :
    (b - a : Rat) * l - (V b - V a) ≤ T b - T a ∧ T b - T a ≤ (b - a : Rat) * r + (V b - V a) := by
  induction b with
  | zero => have he : a = 0 := by omega
            subst a; grind
  | succ b ih =>
    by_cases he : a = b + 1
    · subst a; grind
    have := ih (by omega) (fun k hk hk' => h k hk (by omega))
    have := h b (by omega) (by omega)
    rw [Rat.natCast_add]
    grind

private theorem drift (k s m g f c v l r : Rat) (hs : 0 < s) (hk : s ≤ k) (hm : 0 ≤ m)
    (hl : l ≤ 0) (hr : 0 ≤ r) (hf : l ≤ m * f ∧ m * f ≤ r)
    (hv : Within (k * g + c - f) v) :
    l - m * v ≤ s * (m * g + m * c * k⁻¹) ∧ s * (m * g + m * c * k⁻¹) ≤ r + m * v := by
  unfold Within at hv
  have h₁ := Rat.mul_le_mul_of_nonneg_left hv.1 hm
  have h₂ := Rat.mul_le_mul_of_nonneg_left hv.2 hm
  have hp : 0 < k := by grind
  have iden : k * (m * g + m * c * k⁻¹) = m * (k * g + c) := by
    have eq : k * (m * c * k⁻¹) = m * c := by
      rw [Rat.mul_comm k, Rat.mul_assoc, Rat.inv_mul_cancel k (Rat.ne_of_gt hp), Rat.mul_one]
    rw [Rat.mul_add, eq]
    grind
  have hh : l - m * v ≤ k * (m * g + m * c * k⁻¹) ∧ k * (m * g + m * c * k⁻¹) ≤ r + m * v := by
    rw [iden]; grind
  have h₃ := Rat.mul_nonneg hm (by grind : 0 ≤ v)
  rcases Rat.le_total (a := m * g + m * c * k⁻¹) (b := 0) with h | h
  · have := Rat.mul_le_mul_of_nonneg_right hk (by grind : 0 ≤ -(m * g + m * c * k⁻¹))
    have := Rat.mul_nonneg (Rat.le_of_lt hs) (by grind : 0 ≤ -(m * g + m * c * k⁻¹))
    grind
  · have := Rat.mul_le_mul_of_nonneg_right hk h
    have := Rat.mul_nonneg (Rat.le_of_lt hs) h
    grind

private theorem gridPoint (a s k : Nat) (ha : 1 ≤ a) (hs : 0 < s)
    (hk : a * s ≤ k) (hu : k < (a + 1) * s) :
    s ≤ k ∧ (a : Rat) ≤ (k : Rat) / s ∧ (k : Rat) / s ≤ a + 1 ∧
    (k : Rat) * (((↑(k + 1) : Rat) / s) - (k : Rat) / s) = (k : Rat) / s := by
  have hs' := Rat.natCast_pos.mpr hs
  have h₁ := Rat.natCast_le_natCast.mpr hk
  have h₂ := Rat.natCast_lt_natCast.mpr hu
  rw [Rat.natCast_mul] at h₁
  rw [Rat.natCast_mul, Rat.natCast_add] at h₂
  refine ⟨Nat.le_trans (Nat.le_mul_of_pos_left s ha) hk, ?_, ?_, ?_⟩
  · exact Rat.le_of_mul_le_mul_right (by grind) hs'
  · apply Rat.le_of_mul_le_mul_right _ hs'
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hs')]
    exact Rat.le_of_lt h₂
  · rw [Rat.natCast_add]; grind

private def Oriented (M : Nat) (C : Rat) (f G V : Rat → Rat) : Prop :=
  (∀ v : Nat, 0 < v → v ∣ 12 → ∃ z : Int, (M : Rat) * G v = z) ∧
  ∀ x y k : Rat, 0 < x → x ≤ y → k * (y - x) = x →
    Within (k * (G y - G x) + C - f x) (V y - V x)

private theorem reverseModel {M C : Nat} {G V f : Rat → Rat} (hm : Model M C f G V) :
    Oriented M (-(C : Rat)) (fun x => -f x) (fun x => -G x) V := by
  constructor
  · intro v hv hd
    obtain ⟨z, hz⟩ := hm.1 v hv hd
    exact ⟨-z, by rw [Rat.intCast_neg]; grind⟩
  · intro x y k hx hy hk
    have h := hm.2 x y k hx hy hk
    unfold Within at *
    grind

private theorem mesh {M : Nat} {C : Rat} {G V f : Rat → Rat} (hm : Oriented M C f G V)
    (a s : Nat) (ha : 1 ≤ a) (hs : 0 < s) (l r : Rat) (hl : l ≤ 0) (hr : 0 ≤ r)
    (hf : ∀ x : Rat, a ≤ x → x ≤ a + 1 → l ≤ M * f x ∧ M * f x ≤ r) :
    (s : Rat) * l - M * (V (a + 1) - V a) ≤
      (s : Rat) * (M * C * (H ((a + 1) * s) - H (a * s)) + M * (G (a + 1) - G a)) ∧
    (s : Rat) * (M * C * (H ((a + 1) * s) - H (a * s)) + M * (G (a + 1) - G a)) ≤
      (s : Rat) * r + M * (V (a + 1) - V a) := by
  let T (k : Nat) := (s : Rat) * (M * C * H k + M * G ((k : Rat) / s))
  let W (k : Nat) := (M : Rat) * V ((k : Rat) / s)
  have hs' := Rat.natCast_pos.mpr hs
  have ha' := Rat.natCast_pos.mpr ha
  have hstep (k : Nat) (hk : a * s ≤ k) (hu : k < (a + 1) * s) :
      l - (W (k + 1) - W k) ≤ T (k + 1) - T k ∧ T (k + 1) - T k ≤ r + (W (k + 1) - W k) := by
    obtain ⟨hks, hx, hy, he⟩ := gridPoint a s k ha hs hk hu
    have hxy : (k : Rat) / s ≤ (↑(k + 1) : Rat) / s := by
      rw [Rat.natCast_add]
      exact Rat.le_of_mul_le_mul_right (by grind) hs'
    have hv := hm.2 _ _ _ (by grind : (0 : Rat) < (k : Rat) / s) hxy he
    have h := drift _ _ _ _ _ _ _ _ _ hs' (Rat.natCast_le_natCast.mpr hks)
      Rat.natCast_nonneg hl hr (hf _ hx hy) hv
    unfold W T
    rw [H]
    grind
  have h := telescope T W l r (a * s) ((a + 1) * s) (Nat.mul_le_mul_right _ (by omega)) hstep
  unfold T W at h
  have hs₀ := Rat.ne_of_gt hs'
  simp only [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat, Rat.mul_div_cancel hs₀] at h
  grind

private theorem fineEnough (a δ : Rat) (hδ : 0 < δ) :
    ∃ N : Nat, 0 < N ∧ ∀ s : Nat, N ≤ s → a ≤ s * δ := by
  refine ⟨(a / δ).ceil.toNat + 1, Nat.succ_pos _, fun s hs => ?_⟩
  have hc : (a / δ).ceil ≤ (s : Int) := by omega
  have h := Rat.le_trans Rat.le_ceil (Rat.intCast_le_intCast.mpr hc)
  rw [Rat.intCast_natCast] at h
  have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hδ)
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt hδ)] at this

private def Near (W l r : Rat) (p q : Nat) : Prop :=
  ∃ z : Int, l ≤ W * (H q - H p) + z ∧ W * (H q - H p) + z ≤ r

private theorem slab {M : Nat} {C : Rat} {G V f : Rat → Rat} (hm : Oriented M C f G V)
    (a : Nat) (ha : 1 ≤ a) (h₁ : a ∣ 12) (h₂ : a + 1 ∣ 12)
    (l r δ : Rat) (hl : l ≤ 0) (hr : 0 ≤ r) (hδ : 0 < δ)
    (hf : ∀ x : Rat, a ≤ x → x ≤ a + 1 → l ≤ M * f x ∧ M * f x ≤ r) :
    ∃ N : Nat, 0 < N ∧ ∀ s, N ≤ s → Near (M * C : Rat) (l - δ) (r + δ) (a * s) ((a + 1) * s) := by
  obtain ⟨N, hN, hn⟩ := fineEnough (M * (V (a + 1) - V a)) δ hδ
  obtain ⟨b, hb⟩ := hm.1 _ ha h₁
  obtain ⟨c, hc⟩ := hm.1 (a + 1) (Nat.succ_pos _) h₂
  rw [Rat.natCast_add] at hc
  refine ⟨N, hN, fun s hs => ⟨c - b, ?_⟩⟩
  have hp := Nat.lt_of_lt_of_le hN hs
  have he := mesh hm a s ha hp l r hl hr hf
  have hv := hn s hs
  have hs' := Rat.natCast_pos.mpr hp
  have hx : (M : Rat) * (G (a + 1) - G a) = ((c - b : Int) : Rat) := by
    rw [Rat.intCast_sub]
    change (M : Rat) * G ((a : Rat) + 1) = c at hc
    grind
  rw [hx] at he
  exact ⟨Rat.le_of_mul_le_mul_left (by grind) hs', Rat.le_of_mul_le_mul_left (by grind) hs'⟩

private def Steps (N : Nat) (W b δ : Rat) :=
  ∀ s : Nat, N ≤ s → ∀ v : Nat, v = 2 ∨ v = 4 → Near W (-b - δ) δ (3 * s) (v * s)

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
    have eq : x * (sizeR n * signedF true n x) = 12 * (sizeR n * F n x) := by
      simp only [signedF, kernelF, F, ↓reduceIte]
      grind
    constructor
    · intro ha
      have := h.1 ha
      exact ⟨Rat.le_of_mul_le_mul_left (by grind) hx, Rat.le_of_mul_le_mul_left (by grind) hx⟩
    · intro ha
      have := h.2 ha
      exact ⟨Rat.le_of_mul_le_mul_left (by grind) hx, Rat.le_of_mul_le_mul_left (by grind) hx⟩

private theorem makeSteps (rev : Bool) {M n : Nat} {C : Rat} {G V : Rat → Rat}
    (hm : Oriented M C (signedF rev n) G V) (δ : Rat) (hδ : 0 < δ) :
    ∃ N, 0 < N ∧ Steps N (M * C : Rat) (6 * ((M : Rat) / sizeR n)) δ := by
  let b := 6 * ((M : Rat) / sizeR n)
  have hp : 0 < (sizeR n : Rat) := Rat.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < M7))
  have hb : 0 ≤ b := Rat.mul_nonneg (by decide)
    (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hp)))
  have hbm : b * (sizeR n : Rat) = 6 * M := by
    unfold b; rw [Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hp)]
  have down : ∀ x : Rat, (2 : Nat) ≤ x → x ≤ ((2 : Nat) : Rat) + 1 →
      0 ≤ M * signedF rev n x ∧ M * signedF rev n x ≤ b := by
    intro x hx hy
    obtain ⟨a, c⟩ := (signedBound rev n x (by grind) (by grind)).1 (by grind)
    have := Rat.mul_nonneg hb a
    have := Rat.mul_le_mul_of_nonneg_left c hb
    have := congrArg (fun z => z * signedF rev n x) hbm
    grind
  have up : ∀ x : Rat, (3 : Nat) ≤ x → x ≤ ((3 : Nat) : Rat) + 1 →
      -b ≤ M * signedF rev n x ∧ M * signedF rev n x ≤ 0 := by
    intro x hx hy
    obtain ⟨a, c⟩ := (signedBound rev n x (by grind) (by grind)).2 (by grind)
    have := Rat.mul_le_mul_of_nonneg_left a hb
    have := Rat.mul_le_mul_of_nonneg_left c hb
    have := congrArg (fun z => z * signedF rev n x) hbm
    grind
  obtain ⟨A, hA, ha⟩ := slab hm 2 (by decide) (by decide) (by decide) 0 b δ
    Rat.le_refl hb hδ down
  obtain ⟨B, hB, hb'⟩ := slab hm 3 (by decide) (by decide) (by decide) (-b) 0 δ
    (by grind) Rat.le_refl hδ up
  refine ⟨A + B, by omega, ?_⟩
  intro s hs v hv
  rcases hv with hv | hv <;> subst v
  · obtain ⟨z, hz⟩ := ha s (by omega)
    refine ⟨-z, ?_⟩
    change -(b : Rat) - δ ≤ _ ∧ _ ≤ δ
    rw [Rat.intCast_neg]
    change 0 - δ ≤ (M * C : Rat) * (H (3 * s) - H (2 * s)) + z ∧
      (M * C : Rat) * (H (3 * s) - H (2 * s)) + z ≤ b + δ at hz
    grind
  · simpa only [Rat.zero_add] using hb' s (by omega)

private theorem Near.join {W l r l' r' : Rat} {x y z : Nat}
    (h : Near W l r x y) (g : Near W l' r' y z) :
    Near W (l + l') (r + r') x z := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := g
  exact ⟨a + b, by rw [Rat.intCast_add]; grind⟩

private theorem path {N : Nat} {W b δ : Rat} (h : Steps N W b δ)
    (L O S : Nat) (h₁ : O ≤ L) (h₂ : L ≤ 2 * O) (hS : N ≤ S) :
    Near W (O * (-b - δ)) (O * δ) (S * 3 ^ O) (S * 2 ^ L) := by
  induction O generalizing L S with
  | zero =>
    have : L = 0 := by omega
    subst L
    exact ⟨0, by simp [Rat.add_zero]; grind⟩
  | succ O ih =>
    have hn := Nat.le_trans hS (Nat.le_mul_of_pos_right S (Nat.pow_pos (n := O) (by decide : 0 < 3)))
    rw [Rat.natCast_add, Rat.add_mul, Rat.add_mul, Nat.pow_succ,
      show S * (3 ^ O * 3) = 3 * (S * 3 ^ O) by ac_rfl]
    change Near W (O * (-b - δ) + 1 * (-b - δ)) (O * δ + 1 * δ) _ _
    rw [Rat.one_mul, Rat.one_mul, Rat.add_comm ((O : Rat) * _), Rat.add_comm ((O : Rat) * δ)]
    by_cases hl : L ≤ 2 * O + 1
    · have ht := ih (L - 1) (S * 2) (by omega) (by omega) (by omega)
      have he : S * 2 * 2 ^ (L - 1) = S * 2 ^ L := by
        rw [Nat.mul_assoc, Nat.mul_comm 2, ← Nat.pow_succ, show (L - 1).succ = L by omega]
      rw [he, show S * 2 * 3 ^ O = 2 * (S * 3 ^ O) by ac_rfl] at ht
      exact (h _ hn 2 (.inl rfl)).join ht
    · have ht := ih (L - 2) (S * 4) (by omega) (by omega) (by omega)
      have he : S * 4 * 2 ^ (L - 2) = S * 2 ^ L := by
        rw [Nat.mul_assoc, Nat.mul_comm 4, show 4 = 2 ^ 2 by decide, ← Nat.pow_add,
          Nat.sub_add_cancel (by omega)]
      rw [he, show S * 4 * 3 ^ O = 4 * (S * 3 ^ O) by ac_rfl] at ht
      exact (h _ hn 4 (.inr rfl)).join ht

private theorem harmonic (N Q P : Nat) (hn : 0 < N) (hq : 0 < Q) (h : Q < P) :
    1 ≤ (P : Rat) * (H (N * P) - H (N * Q)) ∧ (Q : Rat) * (H (N * P) - H (N * Q)) ≤ (P : Rat) - Q := by
  have h₁ := Rat.natCast_pos.mpr hn
  have h₂ := Rat.natCast_pos.mpr hq
  have h₃ := Rat.natCast_lt_natCast.mpr h
  have ht : (Q : Rat) + 1 ≤ P := by
    have := Rat.natCast_le_natCast.mpr (show Q + 1 ≤ P from h)
    rw [Rat.natCast_add] at this; exact this
  have ha := Rat.natCast_pos.mpr (Nat.mul_pos hn hq)
  have hb := Rat.natCast_pos.mpr (Nat.mul_pos hn (Nat.lt_trans hq h))
  have aux (x y : Rat) (hx : 0 < x) (hy : x ≤ y) : y⁻¹ ≤ x⁻¹ := by
    have hxy := Rat.mul_pos hx (by grind : 0 < y)
    exact Rat.le_of_mul_le_mul_right (by grind) hxy
  have he := telescope H (fun _ => 0) ((↑(N * P) : Rat)⁻¹) ((↑(N * Q) : Rat)⁻¹)
    (N * Q) (N * P) (Nat.mul_le_mul_left _ (Nat.le_of_lt h)) (by
      intro k hk hkp
      have hk' := Rat.natCast_le_natCast.mpr hk
      have hl := aux _ _ (by grind : (0 : Rat) < k)
        (Rat.natCast_le_natCast.mpr (Nat.le_of_lt hkp))
      have hu := aux _ _ ha hk'
      rw [H]
      grind)
  have hl := Rat.mul_le_mul_of_nonneg_left he.1 (Rat.le_of_lt hb)
  have hu := Rat.mul_le_mul_of_nonneg_left he.2 (Rat.le_of_lt ha)
  have hlow : ((↑(N * P) : Rat) - (↑(N * Q) : Rat)) ≤ (↑(N * P) : Rat) * (H (N * P) - H (N * Q)) := by grind
  have hupp : (↑(N * Q) : Rat) * (H (N * P) - H (N * Q)) ≤ ((↑(N * P) : Rat) - (↑(N * Q) : Rat)) := by grind
  rw [Rat.natCast_mul, Rat.natCast_mul] at hlow hupp
  have hres : (P : Rat) - Q ≤ (P : Rat) * (H (N * P) - H (N * Q)) :=
    Rat.le_of_mul_le_mul_left (by grind) h₁
  exact ⟨by grind, Rat.le_of_mul_le_mul_left (by grind) h₁⟩

private theorem noInteger (P Q A W b δ O K : Rat) (z : Int)
    (hp : 1 ≤ P) (hq : 0 < Q) (ha : 2 ≤ A) (hw : 1 ≤ W) (hW : 8 * W ≤ A)
    (hb : 2 * O * b ≤ 1) (hδ : 4 * P * (O * δ) = 1)
    (hf : A * (P - Q) < P) (hk : 1 ≤ P * K ∧ Q * K ≤ P - Q)
    (hz : O * (-b - δ) ≤ W * K + z ∧ W * K + z ≤ O * δ) : False := by
  have h₁ : 0 < P := by grind
  have h₂ : 0 < K := by
    apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt h₁)
    grind
  have h₃ := Rat.mul_le_mul_of_nonneg_right hw (Rat.le_of_lt h₂)
  have h₄ := Rat.mul_le_mul_of_nonneg_left h₃ (Rat.le_of_lt h₁)
  have h₅ : 0 ≤ P - Q := by
    have := Rat.mul_pos hq h₂
    grind
  have h₆ := Rat.mul_le_mul_of_nonneg_right ha h₅
  have h₇ := Rat.mul_le_mul_of_nonneg_left hk.2 (by grind : 0 ≤ A)
  have h₈ := Rat.mul_le_mul_of_nonneg_right hW (Rat.mul_nonneg (Rat.le_of_lt hq) (Rat.le_of_lt h₂))
  have h₉ : 4 * W * K < 1 := Rat.lt_of_mul_lt_mul_left (by grind) (Rat.le_of_lt hq)
  have h₁₀ : 4 * (O * δ) ≤ 1 := Rat.le_of_mul_le_mul_left (by grind) h₁
  by_cases e : 0 ≤ z
  · have hz₀ := Rat.intCast_nonneg.mpr e
    have := Rat.mul_le_mul_of_nonneg_left (by grind : W * K ≤ O * δ) (Rat.le_of_lt h₁)
    grind
  · have := Rat.intCast_le_intCast.mpr (show z ≤ -1 by omega)
    rw [Rat.intCast_neg, Rat.intCast_one] at this
    grind

private theorem tailBudgetCheb (q : Nat) : (240 * (122 * q + 1)) ^ 400 ≤ 2 ^ (6400 + 187 * q) := by
  have first : ∀ i : Fin 6, (240 * (122 * i.val + 1)) ^ 400 ≤ 2 ^ (6400 + 187 * i.val) := by
    decide +kernel
  induction q with
  | zero => exact first ⟨0, by decide⟩
  | succ q ih =>
    by_cases h : q < 5
    · exact first ⟨q + 1, by omega⟩
    have hq5 : 5 ≤ q := Nat.le_of_not_lt h
    have ratio : 733 ^ 400 ≤ 2 ^ 187 * 611 ^ 400 := by decide +kernel
    have a : 240 * (122 * (q + 1) + 1) * 611 ≤ 240 * (122 * q + 1) * 733 := by
      clear first ih ratio; omega
    have g := Nat.pow_le_pow_left a 400
    rw [Nat.mul_pow, Nat.mul_pow (240 * (122 * q + 1))] at g
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 400) (by decide : 0 < 611))
    apply Nat.le_trans g
    apply Nat.le_trans (Nat.mul_le_mul ih ratio)
    rw [show 6400 + 187 * (q + 1) = 6400 + 187 * q + 187 by clear first ih ratio g a; omega,
        Nat.pow_add 2 (6400 + 187 * q), Nat.mul_assoc]
    exact Nat.le_refl _

private theorem scaleFactsCheb (q O : Nat) (hq : 1 ≤ q)
    (ho : O * (12 * (122 * q + 1)) ≤ B_U7_cheb ^ q) :
    0 < scaleM q ∧ (∀ k, 0 < k → k ≤ 122 * q + 1 → k ∣ scaleM q) ∧
    12 * O * scaleM q ≤ sizeR q ∧ 8 * scaleM q * mass q ≤ 2 ^ (582 * q + 16) := by
  have hd : lcmUpTo (122 * q) ^ 400 ≤ (2 ^ 75823) ^ q := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
    rw [show 75823 * (q * 2) = 1243 * (122 * q) by omega]
    exact cheb30_k10_all_N_1243_800 _ (by omega)
  refine ⟨Nat.mul_pos (Nat.succ_pos _) (dPos _), ?_, ?_, ?_⟩
  · intro k hk hl
    unfold scaleM
    by_cases e : k = 122 * q + 1
    · rw [e]; exact Nat.dvd_mul_right _ _
    exact Nat.dvd_mul_left_of_dvd (clears hk (by omega)) _
  · apply (Nat.pow_le_pow_iff_left (by decide : 400 ≠ 0)).mp
    rw [scaleM, sizeR, show 12 * O * ((122 * q + 1) * lcmUpTo (122 * q)) =
      O * (12 * (122 * q + 1)) * lcmUpTo (122 * q) by ac_rfl, Nat.mul_pow, swapPow M7]
    apply Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left ho 400) hd)
    rw [swapPow B_U7_cheb, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide +kernel : B_U7_cheb ^ 400 * 2 ^ 75823 ≤ M7 ^ 400) _
  · apply (Nat.pow_le_pow_iff_left (by decide : 400 ≠ 0)).mp
    rw [scaleM, mass, show 8 * ((122 * q + 1) * lcmUpTo (122 * q)) * (30 * Qmass ^ q) =
      240 * (122 * q + 1) * (lcmUpTo (122 * q) * Qmass ^ q) by
        rw [show 240 = 8 * 30 by decide]; ac_rfl]
    rw [Nat.mul_pow, Nat.mul_pow (lcmUpTo _), swapPow Qmass]
    apply Nat.le_trans (Nat.mul_le_mul (tailBudgetCheb q) (Nat.mul_le_mul hd (Nat.le_refl _)))
    rw [← Nat.mul_pow]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (by decide +kernel : 2 ^ 75823 * Qmass ^ 400 ≤ 2 ^ 232613) q))
    rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem directedPath (L O n : Nat) (hL : O ≤ L) (hU : L ≤ 2 * O)
    (hd : ∀ k, 0 < k → k ≤ 122 * n + 1 → k ∣ scaleM n)
    (P Q : Nat) (dir : (P = 2 ^ L ∧ Q = 3 ^ O) ∨ (P = 3 ^ O ∧ Q = 2 ^ L))
    (δ : Rat) (hδ : 0 < δ) :
    ∃ C N, 0 < C ∧ C ≤ mass n ∧ 0 < N ∧
      Near ((scaleM n : Rat) * C) (O * (-(6 * ((scaleM n : Rat) / sizeR n)) - δ)) (O * δ) (N * Q) (N * P) := by
  rcases dir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨C, G, V, hC, hc, Hm⟩ := modelF false n hd
    obtain ⟨N, hN, Hs⟩ := makeSteps false (M := scaleM n) (C := C) (G := G) (V := V)
      (n := n) Hm δ hδ
    exact ⟨C, N, hC, hc, hN, path Hs L O N hL hU (Nat.le_refl _)⟩
  · obtain ⟨C, G, V, hC, hc, Hm⟩ := modelF true n hd
    obtain ⟨N, hN, Hs⟩ := makeSteps true (n := n) (reverseModel Hm) δ hδ
    obtain ⟨z, hz⟩ := path Hs L O N hL hU (Nat.le_refl _)
    exact ⟨C, N, hC, hc, hN, z, by grind⟩

private theorem gapCoreCheb (L O q P Q : Nat) (ho : 0 < O) (h : Q < P) (hQ : 0 < Q)
    (hL : O ≤ L) (hU : L ≤ 2 * O)
    (dir : (P = 2 ^ L ∧ Q = 3 ^ O) ∨ (P = 3 ^ O ∧ Q = 2 ^ L))
    (hd₀ : 1 ≤ q) (cap : O * (12 * (122 * q + 1)) ≤ B_U7_cheb ^ q) :
    P ≤ 2 ^ (582 * q + 16) * (P - Q) := by
  let n := q
  let a := 582 * q + 16
  let A := 2 ^ a
  obtain ⟨hm, hd, hb, hw⟩ := scaleFactsCheb q O hd₀ cap
  have hP := Nat.lt_trans hQ h
  have hp' := Rat.natCast_pos.mpr hP
  have ho' := Rat.natCast_pos.mpr ho
  let δ : Rat := (4 * P * O : Rat)⁻¹
  have hpos : 0 < (4 * P * O : Rat) := Rat.mul_pos (Rat.mul_pos (by decide) hp') ho'
  have hδ : 4 * (P : Rat) * (O * δ) = 1 := by
    rw [← Rat.mul_assoc]; exact Rat.mul_inv_cancel _ (Rat.ne_of_gt hpos)
  obtain ⟨C, N, hC, hc, hN, z, hz⟩ := directedPath L O n hL hU
    hd P Q dir δ (Rat.inv_pos.mpr hpos)
  have hK := harmonic N Q P hN hQ h
  apply Nat.le_of_not_lt
  intro hf
  have hf' := Rat.natCast_lt_natCast.mpr (show A * (P - Q) < P from hf)
  rw [Rat.natCast_mul] at hf'
  have hsub : (↑(P - Q) : Rat) = (P : Rat) - Q := by
    have h' := congrArg (fun t : Nat => (t : Rat)) (Nat.sub_add_cancel (Nat.le_of_lt
      (show Q < P from h)))
    rw [Rat.natCast_add] at h'
    grind
  rw [hsub] at hf'
  have hw' := Rat.natCast_le_natCast.mpr
    (Nat.le_trans (Nat.mul_le_mul_left (8 * scaleM n) hc) hw)
  rw [Rat.natCast_mul, Rat.natCast_mul] at hw'
  have hw₀ := Rat.natCast_le_natCast.mpr (show 1 ≤ scaleM n * C from Nat.mul_pos hm hC)
  rw [Rat.natCast_mul] at hw₀
  have hb' := Rat.natCast_le_natCast.mpr hb
  rw [Rat.natCast_mul, Rat.natCast_mul] at hb'
  have hs' : 0 < (sizeR n : Rat) := Rat.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < M7))
  have scale : 2 * (O : Rat) * (6 * ((scaleM n : Rat) / sizeR n)) ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ hs'
    rw [Rat.mul_assoc, Rat.mul_assoc 6, Rat.div_mul_cancel (Rat.ne_of_gt hs'), Rat.one_mul]
    change (↑(12 : Nat) : Rat) * O * scaleM n ≤ sizeR n at hb'
    grind
  have hA : 2 ≤ A := Nat.pow_le_pow_right (i := 1) (by decide : 0 < 2) (by unfold a; omega)
  exact noInteger P Q A ((scaleM n : Rat) * C) _ δ O _ z
    (Rat.natCast_le_natCast.mpr (show 1 ≤ P from hP)) (Rat.natCast_pos.mpr hQ)
    (Rat.natCast_le_natCast.mpr hA) hw₀ (by change 8 * ((scaleM n : Rat) * C) ≤ (2 ^ a : Nat); grind)
    scale hδ hf' hK hz

private theorem r7_cheb_power_gap :
    ∀ (w : Word) (q : Nat),
      Valid w → w.length ≤ E w → D w ≠ 0 →
      1 ≤ q →
      w.length ≤ B_U7_cheb ^ q / (12 * (122 * q + 1)) →
      M w ≤ 2 ^ (582 * q + 16) * (D w).natAbs := by
  intro w q hv hL hn hd cap
  have hc := (Nat.le_div_iff_mul_le (by omega : 0 < 12 * (122 * q + 1))).mp cap
  have ho : 0 < w.length := List.length_pos_iff.mpr hv.1
  have eq : D w = (↑(2 ^ E w : Nat) : Int) - ↑(3 ^ w.length : Nat) := by
    simp [D]
  rw [eq] at hn ⊢
  unfold M
  rcases Nat.lt_or_ge (3 ^ w.length) (2 ^ E w) with h | h
  · rw [Nat.max_eq_left (Nat.le_of_lt h),
      show ((↑(2 ^ E w : Nat) : Int) - ↑(3 ^ w.length : Nat)).natAbs = 2 ^ E w - 3 ^ w.length by omega]
    by_cases ht : E w ≤ 2 * w.length
    · exact gapCoreCheb _ _ q _ _ ho h (Nat.pow_pos (by decide)) hL ht (.inl ⟨rfl, rfl⟩) hd hc
    have big : 3 ^ w.length * 2 ≤ 2 ^ E w := by
      apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) _))
      rw [← Nat.pow_mul, ← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (i := 1) (by decide : 0 < 2) (show 1 ≤ 582 * q + 16 by omega)))
    omega
  · have hh : 2 ^ E w < 3 ^ w.length := by omega
    rw [Nat.max_eq_right h,
      show ((↑(2 ^ E w : Nat) : Int) - ↑(3 ^ w.length : Nat)).natAbs = 3 ^ w.length - 2 ^ E w by omega]
    have ht : E w ≤ 2 * w.length := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      rw [Nat.pow_mul]; exact Nat.le_trans h (Nat.pow_le_pow_left (by decide) _)
    exact gapCoreCheb _ _ q _ _ ho hh (Nat.pow_pos (by decide)) hL ht (.inr ⟨rfl, rfl⟩) hd hc

end CritSlopeCheb30

namespace UnbalRaney

abbrev Word := List Nat

def E (w : Word) : Nat := w.sum

def B : Word → Nat
  | [] => 0
  | a :: w => 3 ^ w.length + 2 ^ a * B w

def D (w : Word) : Int := (2 : Int) ^ E w - (3 : Int) ^ w.length

def rot (w : Word) (j : Nat) : Word := w.drop j ++ w.take j

def arc (e : Nat → Nat) (j : Nat) : Nat → Word
  | 0 => []
  | r + 1 => e j :: arc e (j + 1) r

@[simp] private theorem arc_length (e : Nat → Nat) (j r : Nat) : (arc e j r).length = r := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih => simp [arc, ih]

private theorem arc_append (e : Nat → Nat) (j a b : Nat) :
    arc e j (a + b) = arc e j a ++ arc e (j + a) b := by
  induction a generalizing j with
  | zero => simp [arc]
  | succ a ih =>
    rw [show a + 1 + b = a + b + 1 by omega]
    simp [arc, ih, Nat.add_assoc, Nat.add_comm 1 a]

private theorem arc_take (e : Nat → Nat) (j r n : Nat) (h : r ≤ n) :
    (arc e j n).take r = arc e j r := by
  have hs := arc_append e j r (n - r)
  rw [Nat.add_sub_of_le h] at hs
  rw [hs, List.take_left' (arc_length e j r)]

private theorem arc_period {O : Nat} {e : Nat → Nat} (he : ∀ j, e (j + O) = e j)
    (j r : Nat) : arc e (j + O) r = arc e j r := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih =>
    simp only [arc, he, List.cons.injEq, true_and]
    rw [show j + O + 1 = (j + 1) + O by omega, ih]

private theorem periodic_mul {α : Type} {O : Nat} {f : Nat → α}
    (hf : ∀ j, f (j + O) = f j) (j n : Nat) : f (j + O * n) = f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, ← Nat.add_assoc, hf, ih]

private theorem periodic_mod {α : Type} {O : Nat} {f : Nat → α}
    (hf : ∀ j, f (j + O) = f j) (j : Nat) : f (j % O) = f j := by
  have h := periodic_mul hf (j % O) (j / O)
  rw [Nat.mod_add_div] at h
  exact h.symm

private theorem e_append (u v : Word) : E (u ++ v) = E u + E v := by
  simp [E, List.sum_append]

theorem arc_rotation {O : Nat} {e : Nat → Nat} (he : ∀ j, e (j + O) = e j)
    {j r : Nat} (hj : j ≤ O) (hr : r ≤ O) :
    (rot (arc e 0 O) j).take r = arc e j r := by
  have h := arc_append e 0 j (O - j)
  rw [Nat.add_sub_of_le hj, Nat.zero_add] at h
  have hw : rot (arc e 0 O) j = arc e j O := by
    have hs := arc_append e j (O - j) j
    rw [show O - j + j = O by omega, show j + (O - j) = O by omega] at hs
    rw [rot, h, List.drop_left' (arc_length e 0 j), List.take_left' (arc_length e 0 j), hs]
    exact congrArg (arc e j (O - j) ++ ·) (by simpa only [Nat.zero_add] using (arc_period he 0 j).symm)
  rw [hw, arc_take _ _ _ _ hr]

private theorem arc_clock {O : Nat} {e : Nat → Nat} (he : ∀ j, e (j + O) = e j)
    (j : Nat) : E (arc e j O) = E (arc e 0 O) := by
  by_cases hO : O = 0
  · simp [hO, arc]
  have hmod : j % O ≤ O := Nat.le_of_lt (Nat.mod_lt _ (by omega))
  rw [← periodic_mod (f := fun j => arc e j O) (fun j => arc_period he j O) j,
    ← arc_rotation he hmod (Nat.le_refl O)]
  unfold rot
  have hlen : ((arc e 0 O).drop (j % O) ++ (arc e 0 O).take (j % O)).length ≤ O := by
    simp [Nat.min_eq_left hmod]
    omega
  rw [List.take_of_length_le hlen, e_append, Nat.add_comm, ← e_append,
    List.take_append_drop]

/-- The input consists of periodic odd values and their accelerated exponents. -/
structure Orbit (d : Int) (O : Nat) where
  x : Nat → Nat
  e : Nat → Nat
  positive : ∀ j, 0 < x j
  odd : ∀ j, x j % 2 = 1
  exp_pos : ∀ j, 0 < e j
  x_period : ∀ j, x (j + O) = x j
  e_period : ∀ j, e (j + O) = e j
  step : ∀ j, (2 : Int) ^ e j * (x (j + 1) : Int) = 3 * (x j : Int) + d

def Orbit.word {d : Int} {O : Nat} (c : Orbit d O) : Word := arc c.e 0 O

def Orbit.Primitive {d : Int} {O : Nat} (c : Orbit d O) : Prop :=
  ∀ i j, i < O → j < O → c.x i = c.x j → i = j

private theorem b_pos {e : Nat → Nat} {j r : Nat} (hr : 0 < r) :
    0 < B (arc e j r) := by
  cases r with
  | zero => omega
  | succ r =>
    have h : 0 < 3 ^ r := Nat.pow_pos (by decide)
    simp only [arc, B, arc_length]
    omega

private theorem walk_eq {d : Int} {O : Nat} (c : Orbit d O) (j r : Nat) :
    (2 : Int) ^ E (arc c.e j r) * (c.x (j + r) : Int) =
      3 ^ r * (c.x j : Int) + d * (B (arc c.e j r) : Int) := by
  induction r generalizing j with
  | zero => simp [arc, E, B]
  | succ r ih =>
    simp only [arc, E, List.sum_cons, B, arc_length, Int.natCast_add, Int.natCast_mul,
      Int.natCast_pow]
    change (2 : Int) ^ (c.e j + E (arc c.e (j + 1) r)) * ↑(c.x (j + (r + 1))) =
      3 ^ (r + 1) * ↑(c.x j) + d * (3 ^ r + 2 ^ c.e j * ↑(B (arc c.e (j + 1) r)))
    rw [show j + (r + 1) = j + 1 + r by omega, Int.pow_add, Int.mul_assoc,
      ih j.succ, Int.pow_succ 3]
    have h := c.step j
    grind

private theorem walk_plus {O : Nat} (c : Orbit 1 O) (j r : Nat) :
    2 ^ E (arc c.e j r) * c.x (j + r) = 3 ^ r * c.x j + B (arc c.e j r) := by
  apply Int.natCast_inj.mp
  simpa only [Int.natCast_mul, Int.natCast_add, Int.natCast_pow, Int.cast_ofNat_Int,
    Int.one_mul] using walk_eq c j r

theorem raney_forward_contracting {O : Nat} (c : Orbit 1 O)
    (hmax : ∀ j, c.x j ≤ c.x 0) {r : Nat} (hr : 0 < r) :
    3 ^ r < 2 ^ E (arc c.e 0 r) := by
  have hp := b_pos (e := c.e) (j := 0) hr
  have he := walk_plus c 0 r
  have h := Nat.mul_le_mul_left (2 ^ E (arc c.e 0 r)) (hmax (0 + r))
  exact Nat.lt_of_mul_lt_mul_right (by omega : 3 ^ r * c.x 0 < 2 ^ E (arc c.e 0 r) * c.x 0)

private theorem contract_weak {O : Nat} (c : Orbit 1 O) (hmax : ∀ j, c.x j ≤ c.x 0)
    (r : Nat) : 3 ^ r ≤ 2 ^ E (arc c.e 0 r) := by
  cases r with
  | zero => simp [arc, E]
  | succ r => exact Nat.le_of_lt (raney_forward_contracting c hmax (Nat.succ_pos r))

/-- Fixed-origin upper and lower bounds give the same bit allowance on every cyclic arc. -/
private theorem one_sided_summand {O b : Nat} (c : Orbit 1 O) (hmax : ∀ j, c.x j ≤ c.x 0)
    (upper : ∀ r ≤ O, 2 ^ E (arc c.e 0 r) ≤ 2 ^ b * 3 ^ r)
    {j r : Nat} (hj : j ≤ O) (hr : r ≤ O) :
    3 ^ (O - r) * 2 ^ E (arc c.e j r) ≤ 2 ^ b * 2 ^ E c.word := by
  have lower := contract_weak c hmax
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 ^ j from Nat.pow_pos (by decide))
  calc
    3 ^ j * (3 ^ (O - r) * 2 ^ E (arc c.e j r))
        ≤ 2 ^ E (arc c.e 0 j) * (3 ^ (O - r) * 2 ^ E (arc c.e j r)) :=
          Nat.mul_le_mul_right _ (lower j)
    _ = 3 ^ (O - r) * 2 ^ E (arc c.e 0 (j + r)) := by
          rw [arc_append, Nat.zero_add, e_append, Nat.pow_add]
          ac_rfl
    _ ≤ 3 ^ j * (2 ^ b * 2 ^ E c.word) := by
      by_cases h : j + r ≤ O
      · calc
          _ ≤ 3 ^ (O - r) * (2 ^ b * 3 ^ (j + r)) := Nat.mul_le_mul_left _ (upper _ h)
          _ = 3 ^ j * (2 ^ b * 3 ^ O) := by
            have hpow : 3 ^ O = 3 ^ (O - r) * 3 ^ r := by
              rw [← Nat.pow_add, Nat.sub_add_cancel hr]
            rw [Nat.pow_add, hpow]
            ac_rfl
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (lower O))
      · let t := j + r - O
        have ht : t ≤ O := by dsimp [t]; omega
        have per : arc c.e O t = arc c.e 0 t := by
          simpa only [Nat.zero_add] using arc_period c.e_period 0 t
        rw [show j + r = O + t by dsimp [t]; omega, arc_append, Nat.zero_add,
          per, e_append, Nat.pow_add]
        calc
          _ ≤ 3 ^ (O - r) * (2 ^ E c.word * (2 ^ b * 3 ^ t)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (upper _ ht))
          _ = _ := by
            rw [show j = (O - r) + t by dsimp [t]; omega, Nat.pow_add]
            ac_rfl

theorem one_sided_rotation_summand {O b : Nat} (c : Orbit 1 O)
    (hmax : ∀ j, c.x j ≤ c.x 0)
    (upper : ∀ r ≤ O, 2 ^ E (c.word.take r) ≤ 2 ^ b * 3 ^ r)
    {j r : Nat} (hj : j < O) (hr : r ≤ O) :
    3 ^ (O - r) * 2 ^ E ((rot c.word j).take r) ≤ 2 ^ b * 2 ^ E c.word := by
  rw [Orbit.word, arc_rotation c.e_period (Nat.le_of_lt hj) hr]
  exact one_sided_summand c hmax (fun t ht => by
    simpa only [Orbit.word, arc_take _ _ _ _ ht] using upper t ht) (Nat.le_of_lt hj) hr

/-- Strict Global-Raney amplitude inequality, with the denominator cleared. -/
theorem amplitude_ratio {O : Nat} (c : Orbit 1 O) (j : Nat) {r : Nat} (hr : r < O) :
    3 ^ (O - r) * 2 ^ E (arc c.e j r) * c.x (j + r) < 2 ^ E c.word * c.x j := by
  have eq := walk_plus c (j + r) (O - r)
  rw [show j + r + (O - r) = j + O by omega, c.x_period] at eq
  have hs : 3 ^ (O - r) * c.x (j + r) < 2 ^ E (arc c.e (j + r) (O - r)) * c.x j := by
    have := b_pos (e := c.e) (j := j + r) (r := O - r) (by omega)
    omega
  have clock := arc_append c.e j r (O - r)
  rw [Nat.add_sub_of_le (Nat.le_of_lt hr)] at clock
  change 3 ^ (O - r) * 2 ^ E (arc c.e j r) * c.x (j + r) < 2 ^ E (arc c.e 0 O) * c.x j
  rw [← arc_clock c.e_period j, clock, e_append, Nat.pow_add]
  simpa only [Nat.mul_left_comm, Nat.mul_assoc] using
    (Nat.mul_lt_mul_of_pos_left hs (show 0 < 2 ^ E (arc c.e j r) from Nat.pow_pos (by decide)))

private theorem b_succ_right (e : Nat → Nat) (j r : Nat) :
    B (arc e j (r + 1)) = 3 * B (arc e j r) + 2 ^ E (arc e j r) := by
  induction r generalizing j with
  | zero => simp [arc, E, B]
  | succ r ih =>
    change 3 ^ (arc e (j + 1) (r + 1)).length + 2 ^ e j * B (arc e (j + 1) (r + 1)) =
      3 * (3 ^ (arc e (j + 1) r).length + 2 ^ e j * B (arc e (j + 1) r)) +
        2 ^ (e j + E (arc e (j + 1) r))
    rw [ih (j + 1), Nat.pow_add, arc_length, arc_length, Nat.pow_succ 3]
    grind

private theorem sum_bound (e : Nat → Nat) (j O C : Nat) (m : Nat) (hm : m ≤ O)
    (h : ∀ r < m, 3 ^ (O - r) * 2 ^ E (arc e j r) ≤ C) :
    3 ^ (O - m + 1) * B (arc e j m) ≤ m * C := by
  induction m with
  | zero => simp [arc, B]
  | succ m ih =>
    have hi := ih (by omega) (fun r hr => h r (by omega))
    rw [b_succ_right, show O - (m + 1) + 1 = O - m by omega, Nat.mul_add,
      ← Nat.mul_assoc, ← Nat.pow_succ, Nat.succ_mul]
    exact Nat.add_le_add hi (h m (Nat.lt_succ_self _))

private theorem sum_bound_strict (e : Nat → Nat) (j O C : Nat) (m : Nat) (hm : m ≤ O)
    (hp : 0 < m) (h : ∀ r < m, 3 ^ (O - r) * 2 ^ E (arc e j r) < C) :
    3 ^ (O - m + 1) * B (arc e j m) < m * C := by
  cases m with
  | zero => omega
  | succ m =>
    have hi := sum_bound e j O C m (by omega) (fun r hr => Nat.le_of_lt (h r (by omega)))
    rw [b_succ_right, show O - (m + 1) + 1 = O - m by omega, Nat.mul_add,
      ← Nat.mul_assoc, ← Nat.pow_succ, Nat.succ_mul]
    exact Nat.add_lt_add_of_le_of_lt hi (h m (Nat.lt_succ_self _))

theorem one_sided_prefix_bound {O b : Nat} (c : Orbit 1 O) (hmax : ∀ j, c.x j ≤ c.x 0)
    (upper : ∀ r ≤ O, 2 ^ E (arc c.e 0 r) ≤ 2 ^ b * 3 ^ r)
    {j m : Nat} (hj : j < O) (hm : m ≤ O) :
    3 ^ (O - m + 1) * B ((rot c.word j).take m) ≤ m * (2 ^ b * 2 ^ E c.word) := by
  rw [Orbit.word, arc_rotation c.e_period (Nat.le_of_lt hj) hm]
  exact sum_bound c.e j O _ m hm (fun r hr =>
    one_sided_summand c hmax upper (Nat.le_of_lt hj) (by omega))

def gap {O : Nat} (c : Orbit 1 O) : Nat := 2 ^ E c.word - 3 ^ O

private theorem cycle_gap {O : Nat} (c : Orbit 1 O) (j : Nat) :
    gap c * c.x j = B (arc c.e j O) := by
  have h := walk_plus c j O
  rw [c.x_period, arc_clock c.e_period] at h
  change 2 ^ E c.word * c.x j = 3 ^ O * c.x j + B (arc c.e j O) at h
  rw [gap, Nat.sub_mul, h, Nat.add_sub_cancel_left]

private theorem gap_pos {O : Nat} (c : Orbit 1 O) (hO : 0 < O) : 0 < gap c := by
  have h := cycle_gap c 0
  have hB := b_pos (e := c.e) (j := 0) hO
  exact Nat.pos_of_ne_zero fun hz => by rw [hz, Nat.zero_mul] at h; omega

theorem global_min_raney {O : Nat} (c : Orbit 1 O) (hO : 0 < O)
    (hmin : ∀ j, c.x 0 ≤ c.x j) :
    3 * gap c * c.x 0 < O * 2 ^ E c.word := by
  have hs (r : Nat) (hr : r < O) : 3 ^ (O - r) * 2 ^ E (arc c.e 0 r) < 2 ^ E c.word := by
    have h := amplitude_ratio c 0 hr
    have hm := Nat.mul_le_mul_left (3 ^ (O - r) * 2 ^ E (arc c.e 0 r)) (hmin (0 + r))
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hm h)
  have h := sum_bound_strict c.e 0 O (2 ^ E c.word) O (Nat.le_refl O) hO hs
  simpa [← cycle_gap c 0, Nat.mul_assoc] using h

private theorem amplitude_summand {O b : Nat} (c : Orbit 1 O)
    (hamp : ∀ i j, c.x i ≤ 2 ^ b * c.x j) (j : Nat) {r : Nat} (hr : r ≤ O) :
    3 ^ (O - r) * 2 ^ E (arc c.e j r) ≤ 2 ^ b * 2 ^ E c.word := by
  by_cases h : r < O
  · have ha := amplitude_ratio c j h
    have hm := Nat.mul_le_mul_left (2 ^ E c.word) (hamp j (j + r))
    apply Nat.le_of_mul_le_mul_right _ (c.positive (j + r))
    apply Nat.le_trans (Nat.le_of_lt ha)
    exact Nat.le_trans hm (Nat.le_of_eq (by ac_rfl))
  · have hrO : r = O := by omega
    subst r
    simp only [Nat.sub_self, Nat.pow_zero, Nat.one_mul, arc_clock c.e_period]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))

private theorem abs_small (x y K : Nat) (hx : 0 < x) (hy : 0 < y)
    (hX : x ≤ K) (hY : y ≤ K) : ((x : Int) - y).natAbs < K := by omega

/-- Shared pasts force a multiple of the odd-scale modulus, for either offset. -/
private theorem past_collision {d : Int} {O : Nat} (c : Orbit d O) {i j k : Nat}
    (same : arc c.e i k = arc c.e j k) : (3 : Int) ^ k ∣ (c.x (i + k) : Int) - c.x (j + k) := by
  have hi := walk_eq c i k
  have hj := walk_eq c j k
  rw [same] at hi
  let v := arc c.e j k
  have h : (2 : Int) ^ E v * ((c.x (i + k) : Int) - c.x (j + k)) =
      3 ^ k * ((c.x i : Int) - c.x j) := by
    simp only [Int.mul_sub]
    rw [hi, hj]
    omega
  rw [← Int.natAbs_dvd_natAbs]
  have co : Nat.Coprime (3 ^ k) (2 ^ E v) :=
    (show Nat.Coprime 3 2 by decide).pow_left k |>.pow_right (E v)
  apply co.dvd_of_dvd_mul_left
  have hd : (3 : Int) ^ k ∣ (2 : Int) ^ E v * ((c.x (i + k) : Int) - c.x (j + k)) := by
    rw [h]
    exact Int.dvd_mul_right _ _
  have ha := Int.natAbs_dvd_natAbs.mpr hd
  simpa [Int.natAbs_mul, Int.natAbs_pow] using ha

def complexity (e : Nat → Nat) (O k : Nat) : Nat :=
  ((List.range O).map (fun j => arc e j k)).eraseDups.length

private def pastStart (O k t : Nat) : Nat := t + O * k - k

private theorem pastEnd {d : Int} {O : Nat} (c : Orbit d O) (hO : 0 < O) (k t : Nat) :
    c.x (pastStart O k t + k) = c.x t := by
  have hs : k ≤ t + O * k := Nat.le_trans (Nat.le_mul_of_pos_left k hO) (Nat.le_add_left _ _)
  rw [pastStart, Nat.sub_add_cancel hs, periodic_mul c.x_period]

private theorem count_injection {α : Type} [DecidableEq α] (f : Nat → α)
    (xs : List Nat) (ys : List α) (hn : xs.Nodup)
    (covers : ∀ i ∈ xs, f i ∈ ys)
    (inj : ∀ i ∈ xs, ∀ j ∈ xs, f i = f j → i = j) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
    have hm := covers x (by simp)
    have he := List.length_erase_of_mem hm
    have h := ih (ys.erase (f x)) hn (fun i hi =>
      (List.mem_erase_of_ne (fun h => hx (inj i (by simp [hi]) x (by simp) h ▸ hi))).2
        (covers i (by simp [hi]))) (fun i hi j hj => inj i (by simp [hi]) j (by simp [hj]))
    simp only [List.length_cons]
    have hpos := List.length_pos_of_mem hm
    omega

/-- Counts the actual low-value indices against the exact distinct cyclic factor count. -/
theorem subset_concentration_le_complexity {d : Int} {O : Nat} (c : Orbit d O)
    (hO : 0 < O) (hp : c.Primitive) (k : Nat) :
    ((List.range O).filter (fun t => decide (c.x t ≤ 3 ^ k))).length ≤ complexity c.e O k := by
  let f (t : Nat) := arc c.e (pastStart O k t) k
  apply count_injection f _ _ (List.nodup_range.filter _)
  · intro t _
    apply List.mem_eraseDups.mpr
    apply List.mem_map.mpr
    exact ⟨pastStart O k t % O, List.mem_range.mpr (Nat.mod_lt _ hO),
      periodic_mod (f := fun j => arc c.e j k) (fun j => arc_period c.e_period j k) _⟩
  · intro i hi j hj hf
    have hi' := List.mem_filter.mp hi
    have hj' := List.mem_filter.mp hj
    have h := past_collision c hf
    rw [pastEnd c hO, pastEnd c hO] at h
    apply hp i j (List.mem_range.mp hi'.1) (List.mem_range.mp hj'.1)
    have hs := abs_small (c.x i) (c.x j) (3 ^ k) (c.positive i) (c.positive j)
      (of_decide_eq_true hi'.2) (of_decide_eq_true hj'.2)
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by simpa using hs)
    omega

private theorem envelope {O : Nat} (c : Orbit 1 O) (r : Nat) :
    2 ^ r * (c.x r + 1) ≤ 3 ^ r * (c.x 0 + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := walk_plus c r 1
    change 2 ^ c.e r * c.x (r + 1) = 3 * c.x r + 1 at h
    have he : 2 ≤ 2 ^ c.e r :=
      Nat.pow_le_pow_right (n := 2) (by decide) (c.exp_pos r)
    have hstep := Nat.mul_le_mul_right (c.x (r + 1)) he
    have hs : 2 * (c.x (r + 1) + 1) ≤ 3 * (c.x r + 1) := by omega
    rw [Nat.pow_succ' (m := 2), Nat.pow_succ' (m := 3)]
    calc
      _ = 2 ^ r * (2 * (c.x (r + 1) + 1)) := by ac_rfl
      _ ≤ 2 ^ r * (3 * (c.x r + 1)) := Nat.mul_le_mul_left _ hs
      _ = 3 * (2 ^ r * (c.x r + 1)) := by ac_rfl
      _ ≤ 3 * (3 ^ r * (c.x 0 + 1)) := Nat.mul_le_mul_left _ ih
      _ = _ := by ac_rfl

private theorem envelope_uniform {O : Nat} (c : Orbit 1 O) {r n : Nat} (hr : r ≤ n) :
    2 ^ n * (c.x r + 1) ≤ 3 ^ n * (c.x 0 + 1) := by
  rw [← Nat.add_sub_of_le hr, Nat.pow_add 2 r, Nat.pow_add 3 r]
  calc
    _ = 2 ^ (n - r) * (2 ^ r * (c.x r + 1)) := by ac_rfl
    _ ≤ 3 ^ (n - r) * (3 ^ r * (c.x 0 + 1)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (envelope c r)
    _ = _ := by ac_rfl

theorem linear_complexity_inequality {O : Nat} (c : Orbit 1 O)
    (hp : c.Primitive) (hmin : ∀ j, c.x 0 ≤ c.x j)
    {k m : Nat} (hm : m ≤ O) (hc : complexity c.e O k < m) :
    3 * 2 ^ (m - 1) * 3 ^ k * gap c <
      3 ^ (m - 1) * (O * 2 ^ E c.word + 3 * gap c) := by
  have hO : 0 < O := by omega
  have ht : 2 ^ (m - 1) * 3 ^ k < 3 ^ (m - 1) * (c.x 0 + 1) := by
    apply Nat.lt_of_not_ge
    intro h
    have hall (i : Nat) (hi : i < m) : c.x i ≤ 3 ^ k := by
      have en := envelope_uniform c (show i ≤ m - 1 by omega)
      have hh := Nat.le_trans en h
      have hl := Nat.le_of_mul_le_mul_left hh (show 0 < 2 ^ (m - 1) from Nat.pow_pos (by decide))
      omega
    have hsub : List.Sublist (List.range m) ((List.range O).filter (fun t => decide (c.x t ≤ 3 ^ k))) := by
      have hsm : List.Sublist (List.range m) (List.range O) := List.range_sublist.mpr hm
      have hf := hsm.filter (fun t => decide (c.x t ≤ 3 ^ k))
      rwa [List.filter_eq_self.mpr (fun i hi => decide_eq_true (hall i (List.mem_range.mp hi)))] at hf
    have hbound := Nat.le_trans (hsub.length_le) (subset_concentration_le_complexity c hO hp k)
    simp at hbound
    omega
  have hpos : 0 < 3 * gap c := Nat.mul_pos (by decide) (gap_pos c hO)
  have hmin' := global_min_raney c hO hmin
  calc
    _ = (3 * gap c) * (2 ^ (m - 1) * 3 ^ k) := by ac_rfl
    _ < (3 * gap c) * (3 ^ (m - 1) * (c.x 0 + 1)) := Nat.mul_lt_mul_of_pos_left ht hpos
    _ = 3 ^ (m - 1) * ((3 * gap c) * (c.x 0 + 1)) := by ac_rfl
    _ = 3 ^ (m - 1) * (3 * gap c * c.x 0 + 3 * gap c) := by
      rw [Nat.mul_add, Nat.mul_one]
    _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right hmin' _) (Nat.pow_pos (by decide))

private theorem walk_minus {O : Nat} (c : Orbit (-1) O) (j r : Nat) :
    2 ^ E (arc c.e j r) * c.x (j + r) + B (arc c.e j r) = 3 ^ r * c.x j := by
  apply Int.natCast_inj.mp
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_pow, Int.cast_ofNat_Int]
  rw [walk_eq c j r]
  omega

/-- The sign-reversed amplitude inequality uses the nonempty prefix. -/
theorem amplitude_ratio_minus {O : Nat} (c : Orbit (-1) O) (j : Nat) {r : Nat}
    (hp : 0 < r) (hr : r ≤ O) :
    3 ^ (O - r) * 2 ^ E (arc c.e j r) * c.x (j + r) < 3 ^ O * c.x j := by
  have hw := walk_minus c j r
  have hb := b_pos (e := c.e) (j := j) hp
  have h : 2 ^ E (arc c.e j r) * c.x (j + r) < 3 ^ r * c.x j := by
    omega
  have hs := Nat.mul_lt_mul_of_pos_left h (show 0 < 3 ^ (O - r) from Nat.pow_pos (by decide))
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hr] at hs
  exact hs

/-- The sign-reversed minimum ceiling, including the possible equality endpoint. -/
theorem global_min_raney_minus {O : Nat} (c : Orbit (-1) O)
    (hmin : ∀ j, c.x 0 ≤ c.x j) :
    3 * (3 ^ O - 2 ^ E c.word) * c.x 0 ≤ O * 3 ^ O := by
  have hsum (r : Nat) (hr : r < O) : 3 ^ (O - r) * 2 ^ E (arc c.e 0 r) ≤ 3 ^ O := by
    cases r with
    | zero => simp [arc, E]
    | succ r =>
      have h := amplitude_ratio_minus c 0 (Nat.succ_pos r) (Nat.le_of_lt hr)
      have hm := Nat.mul_le_mul_left (3 ^ (O - (r + 1)) * 2 ^ E (arc c.e 0 (r + 1)))
        (hmin (0 + (r + 1)))
      exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hm h))
  have hw := walk_minus c 0 O
  rw [c.x_period] at hw
  change 2 ^ E c.word * c.x 0 + B c.word = 3 ^ O * c.x 0 at hw
  have hb : (3 ^ O - 2 ^ E c.word) * c.x 0 = B c.word := by
    rw [Nat.sub_mul, ← hw]
    omega
  have hs := sum_bound c.e 0 O (3 ^ O) O (Nat.le_refl _) hsum
  rw [Nat.mul_assoc, hb]
  simpa [Orbit.word] using hs

def base : Nat := 54911453939138

def toll (q : Nat) : Nat := 12 * (122 * q + 1)

def capacity (q : Nat) : Nat := base ^ q / toll q

def scale (q : Nat) : Nat := 2 ^ (582 * q + 16)

/-- Same word-level interface as the frozen Chebyshev power-gap theorem. -/
def PowerGap : Prop :=
  ∀ (w : Word) (q : Nat),
    (w ≠ [] ∧ ∀ e ∈ w, 0 < e) → w.length ≤ E w → D w ≠ 0 →
    1 ≤ q → w.length ≤ capacity q →
    max (2 ^ E w) (3 ^ w.length) ≤ scale q * (D w).natAbs

private theorem arc_valid {O : Nat} (c : Orbit 1 O) (j k : Nat) :
    (∀ e ∈ arc c.e j k, 0 < e) ∧ k ≤ E (arc c.e j k) := by
  induction k generalizing j with
  | zero => simp [arc, E]
  | succ k ih =>
    obtain ⟨hp, hlen⟩ := ih (j + 1)
    have he := c.exp_pos j
    simp only [arc, List.mem_cons, E, List.sum_cons]
    exact ⟨fun e hm => hm.elim (fun heq => heq ▸ he) (hp e), by simpa [E] using
      (show k + 1 ≤ c.e j + E (arc c.e (j + 1) k) by omega)⟩

private theorem orbit_power_gap (cert : PowerGap) {O : Nat} (c : Orbit 1 O) (hn : 0 < O)
    {q : Nat} (hq : 1 ≤ q) (inside : O ≤ capacity q) :
    2 ^ E c.word ≤ scale q * gap c := by
  have wlen : c.word.length = O := arc_length _ _ _
  have hv := arc_valid c 0 O
  have gp := gap_pos c hn
  have hle : 3 ^ O ≤ 2 ^ E c.word := by
    exact Nat.le_of_lt (Nat.sub_pos_iff_lt.mp gp)
  have hd : D c.word = (gap c : Int) := by
    simp only [D, wlen, gap, Int.natCast_sub hle, Int.natCast_pow, Int.cast_ofNat_Int]
  have hne : D c.word ≠ 0 := by rw [hd]; omega
  have h := cert c.word q ⟨fun he => by simp [he] at wlen; omega, hv.1⟩
    (wlen.symm ▸ hv.2) hne hq (wlen.symm ▸ inside)
  rw [hd, Int.natAbs_natCast] at h
  exact Nat.le_trans (Nat.le_max_left _ _) h

def EntropyBound (e : Nat → Nat) (O : Nat) : Prop :=
  ∀ k : Nat, 0 < k → k < O → complexity e O k * 1000 ^ k ≤ 36 * 1081 ^ k

private def SummandBound (e : Nat → Nat) (O b : Nat) : Prop :=
  ∀ j < O, ∀ r < O, 3 ^ (O - r) * 2 ^ E (arc e j r) ≤ 2 ^ b * 2 ^ E (arc e 0 O)

private theorem entropy_box {O q k : Nat} (cert : PowerGap) (c : Orbit 1 O)
    (hp : c.Primitive) (hs : SummandBound c.e O 2) (he : EntropyBound c.e O)
    (hq : 1 ≤ q) (hk : 0 < k) (hkO : k < O) (inside : O ≤ capacity q)
    (fit : O * 4 * scale q ≤ 3 ^ (k + 1)) : O * 1000 ^ k ≤ 36 * 1081 ^ k := by
  have hO : 0 < O := by omega
  have hg := orbit_power_gap cert c hO hq inside
  have gpos := gap_pos c hO
  have hx (j : Nat) (hj : j < O) : c.x j ≤ 3 ^ k := by
    have h := sum_bound c.e j O (4 * 2 ^ E c.word) O (Nat.le_refl _) (hs j hj)
    rw [Nat.sub_self, ← cycle_gap c j] at h
    have hl : gap c * (3 * c.x j) ≤ gap c * (3 * 3 ^ k) := calc
      _ ≤ O * (4 * 2 ^ E c.word) := by simpa only [Nat.mul_left_comm] using h
      _ ≤ O * (4 * (scale q * gap c)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hg)
      _ = (O * 4 * scale q) * gap c := by ac_rfl
      _ ≤ 3 ^ (k + 1) * gap c := Nat.mul_le_mul_right _ fit
      _ = _ := by rw [Nat.pow_succ' (m := 3), Nat.mul_comm]
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left hl gpos) (by decide)
  have hc := subset_concentration_le_complexity c hO hp k
  rw [List.filter_eq_self.mpr (fun j hj => decide_eq_true (hx j (List.mem_range.mp hj))),
    List.length_range] at hc
  exact Nat.le_trans (Nat.mul_le_mul_right _ hc) (he k hk hkO)

private theorem toll_step (q : Nat) : toll (q + 1) = toll q + 1464 := by
  simp only [toll]
  omega

private theorem toll_pos (q : Nat) : 0 < toll q := by
  simp only [toll]
  omega

set_option maxRecDepth 10000 in
private theorem capacity_doubles {q : Nat} (hq : 1 ≤ q) : 2 * capacity q ≤ capacity (q + 1) := by
  have hl : 2 * toll (q + 1) ≤ toll q * base := by
    have ht : 1464 ≤ toll q := by simp only [toll]; omega
    have double_add (x y : Nat) (h : y ≤ x) : 2 * (x + y) ≤ x * 4 := by omega
    rw [toll_step]
    exact Nat.le_trans (double_add _ _ ht) (Nat.mul_le_mul_left _ (by decide +kernel))
  apply (Nat.le_div_iff_mul_le (toll_pos _)).mpr
  rw [Nat.pow_succ, show 2 * capacity q * toll (q + 1) = capacity q * (2 * toll (q + 1)) by ac_rfl]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hl) (by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))

private def growth : Nat := 2 ^ 582 * base

set_option exponentiation.threshold 1000 in
private theorem entropy_fit_box {O q k : Nat} (ho : O ≤ capacity q)
    (fit : (4 * 2 ^ 16) * growth ^ q ≤ 3 ^ (k + 1)) :
    O * 4 * scale q ≤ 3 ^ (k + 1) := by
  have hl : O ≤ base ^ q := Nat.le_trans ho (Nat.div_le_self _ _)
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl))
  have hs (q : Nat) : scale q = 2 ^ (582 * q) * 2 ^ 16 := Nat.pow_add 2 _ _
  have hg (q : Nat) : growth ^ q = 2 ^ (582 * q) * base ^ q := by
    exact (Nat.mul_pow (2 ^ 582) base q).trans
      (congrArg (· * base ^ q) (Nat.pow_mul 2 582 q).symm)
  calc
    _ = (4 * 2 ^ 16) * growth ^ q := by
      rw [hs, hg]
      ac_rfl
    _ ≤ _ := fit

-- Symbolic overlap induction adapted from the Chebyshev campaign.  It uses
-- only the single-box implication, so no balance assumption enters here.
private theorem tollRatio {q x y : Nat}
    (h : x * toll (q + 1) ≤ y * toll q) (i : Nat) :
    x * toll (q + i + 1) ≤ y * toll (q + i) := by
  have le : x ≤ y := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < toll q from toll_pos _)
    apply Nat.le_trans _ h
    rw [toll_step]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [toll_step (q + i.succ), Nat.mul_add x]
    rw [show q + i.succ = q + i + 1 from rfl, toll_step (q + i), Nat.mul_add y]
    rw [toll_step (q + i)] at ih
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ le)

private theorem stepOver {C p r k t b q x y : Nat} (hx : 0 < x) (hr : r ≤ p)
    (h : (C * p ^ k + r ^ k) * x ≤ b ^ q * r ^ k) (g : p ^ t * y ≤ b * r ^ t * x) :
    (C * p ^ (k + t) + r ^ (k + t)) * y ≤ b ^ (q + 1) * r ^ (k + t) := by
  rw [Nat.pow_add, Nat.pow_add, Nat.pow_succ]
  apply Nat.le_of_mul_le_mul_right _ hx
  calc
    _ ≤ (C * (p ^ k * p ^ t) + r ^ k * p ^ t) * y * x := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr t)) _))
    _ = ((C * p ^ k + r ^ k) * x) * (p ^ t * y) := by rw [← Nat.mul_assoc C, ← Nat.add_mul]; ac_rfl
    _ ≤ (b ^ q * r ^ k) * (b * r ^ t * x) := Nat.mul_le_mul h g
    _ = _ := by ac_rfl

private theorem overlap_cutoff {O A G C p r q₀ k₀ k₁ j : Nat}
    (hr : 0 < r) (hp : r ≤ p) (hq : 1 ≤ q₀) (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁)
    (hj : 1 ≤ j)
    (box : ∀ q k : Nat, q₀ ≤ q → 1 ≤ k → A * G ^ q ≤ 3 ^ (k + 1) →
      O ≤ capacity q → k < O → O * r ^ k ≤ C * p ^ k)
    (jump : j < capacity q₀) (size : k₁ ≤ capacity q₀)
    (fit₀ : A * G ^ q₀ ≤ 3 ^ (k₀ + 1))
    (fit₁ : A * G ^ (q₀ + 1) ≤ 3 ^ (k₁ + 1))
    (step : G ≤ 3 ^ j)
    (initial : (C * p ^ k₁ + r ^ k₁) * toll q₀ ≤ base ^ q₀ * r ^ k₁)
    (ratio : p ^ j * toll (q₀ + 1) ≤ base * r ^ j * toll q₀)
    (small : k₀ * r ^ k₀ ≤ C * p ^ k₀) :
    O * r ^ k₀ ≤ C * p ^ k₀ := by
  by_cases short : O ≤ k₀
  · exact Nat.le_trans (Nat.mul_le_mul_right _ short) small
  by_cases start : O ≤ capacity q₀
  · exact box _ _ (Nat.le_refl _) hk₀ fit₀ start (by omega)
  have chain (i : Nat) :
      i < capacity (q₀ + i) ∧ j < capacity (q₀ + i) ∧ capacity (q₀ + i) < O ∧
      ∃ k, 1 ≤ k ∧ k ≤ capacity (q₀ + i) ∧ A * G ^ (q₀ + i + 1) ≤ 3 ^ (k + 1) ∧
      (C * p ^ k + r ^ k) * toll (q₀ + i) ≤ base ^ (q₀ + i) * r ^ k := by
    induction i with
    | zero =>
      exact ⟨Nat.lt_trans (show 0 < j from hj) jump, jump, Nat.lt_of_not_ge start, k₁, hk₁, size, fit₁, initial⟩
    | succ i ih =>
      obtain ⟨hi, ji, lo, k, kl, ku, f, h⟩ := ih
      let q := q₀ + i
      have gr := capacity_doubles (q := q₀ + i) (by omega)
      have out : capacity (q₀ + i + 1) < O := by
        apply Nat.lt_of_not_ge
        intro hin
        have v := box (q₀ + i + 1) k (by omega) kl f hin (by omega)
        have lt : O + 1 ≤ capacity (q₀ + i) := by
          apply (Nat.le_div_iff_mul_le (toll_pos _)).mpr
          apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := k) hr)
          rw [Nat.mul_right_comm (O + 1), Nat.succ_mul]
          exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right v _)) h
        omega
      rw [show q₀ + i.succ = q₀ + i + 1 from rfl]
      refine ⟨by omega, by omega, out, k + j, by omega, by omega, ?_, ?_⟩
      · change A * G ^ (q + 1 + 1) ≤ 3 ^ (k + j + 1)
        rw [Nat.pow_succ G, ← Nat.mul_assoc, show k + j + 1 = k + 1 + j by omega,
          Nat.pow_add 3]
        exact Nat.mul_le_mul f step
      · exact stepOver (toll_pos _) hp h (tollRatio (q := q₀) ratio i)
  obtain ⟨h, _, g, _⟩ := chain O
  omega

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1000000

private theorem summand_positive_entropy_cutoff {O : Nat} (cert : PowerGap) (c : Orbit 1 O)
    (hp : c.Primitive) (hs : SummandBound c.e O 2) (he : EntropyBound c.e O) :
    O * 1000 ^ 23375 ≤ 36 * 1081 ^ 23375 := by
  have box (q k : Nat) (hq : 59 ≤ q) (hk : 1 ≤ k)
      (fit : (4 * 2 ^ 16) * growth ^ q ≤ 3 ^ (k + 1))
      (inside : O ≤ capacity q) (long : k < O) : O * 1000 ^ k ≤ 36 * 1081 ^ k :=
    entropy_box cert c hp hs he (by omega) hk long inside (entropy_fit_box inside fit)
  exact overlap_cutoff (k₁ := 23771) (j := 396) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) box
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end

theorem one_sided_positive_entropy_cutoff {O : Nat} (cert : PowerGap) (c : Orbit 1 O)
    (hp : c.Primitive) (hmax : ∀ j, c.x j ≤ c.x 0)
    (upper : ∀ r ≤ O, 2 ^ E (arc c.e 0 r) ≤ 4 * 3 ^ r)
    (he : EntropyBound c.e O) :
    O * 1000 ^ 23375 ≤ 36 * 1081 ^ 23375 :=
  summand_positive_entropy_cutoff cert c hp (fun _ hj _ hr =>
    one_sided_summand (b := 2) c hmax upper (Nat.le_of_lt hj) (Nat.le_of_lt hr)) he

theorem amplitude_positive_entropy_cutoff {O : Nat} (cert : PowerGap) (c : Orbit 1 O)
    (hp : c.Primitive) (amp : ∀ i j, c.x i ≤ 4 * c.x j) (he : EntropyBound c.e O) :
    O * 1000 ^ 23375 ≤ 36 * 1081 ^ 23375 :=
  summand_positive_entropy_cutoff cert c hp (fun j _ _ hr =>
    amplitude_summand (b := 2) c amp j (Nat.le_of_lt hr)) he

theorem linear_box_inequality {O : Nat} (cert : PowerGap) (c : Orbit 1 O)
    (hp : c.Primitive) (hmin : ∀ j, c.x 0 ≤ c.x j)
    {q k m : Nat} (hq : 1 ≤ q) (inside : O ≤ capacity q)
    (hm : m ≤ O) (hc : complexity c.e O k < m) :
    3 * 2 ^ (m - 1) * 3 ^ k < 3 ^ (m - 1) * (O * scale q + 3) := by
  have hO : 0 < O := by omega
  have hg := orbit_power_gap cert c hO hq inside
  have h := linear_complexity_inequality c hp hmin hm hc
  apply Nat.lt_of_mul_lt_mul_right (a := gap c)
  apply Nat.lt_of_lt_of_le h
  rw [Nat.mul_assoc, Nat.add_mul, Nat.mul_assoc O]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hg) _)

theorem linked_power_gap : PowerGap :=
  CritSlopeCheb30.r7_cheb_power_gap
theorem linked_one_sided (O : Nat) (c : Orbit 1 O) :
    c.Primitive → (∀ j, c.x j ≤ c.x 0) →
    (∀ r ≤ O, 2 ^ E (arc c.e 0 r) ≤ 4 * 3 ^ r) → EntropyBound c.e O →
    O * 1000 ^ 23375 ≤ 36 * 1081 ^ 23375 :=
  one_sided_positive_entropy_cutoff linked_power_gap c
theorem linked_amplitude (O : Nat) (c : Orbit 1 O) :
    c.Primitive → (∀ i j, c.x i ≤ 4 * c.x j) → EntropyBound c.e O →
    O * 1000 ^ 23375 ≤ 36 * 1081 ^ 23375 :=
  amplitude_positive_entropy_cutoff linked_power_gap c
theorem linked_linear_box (O : Nat) (c : Orbit 1 O) :
    c.Primitive → (∀ j, c.x 0 ≤ c.x j) →
    ∀ {q k m : Nat}, 1 ≤ q → O ≤ capacity q → m ≤ O → complexity c.e O k < m →
    3 * 2 ^ (m - 1) * 3 ^ k < 3 ^ (m - 1) * (O * scale q + 3) :=
  fun hp hm => @linear_box_inequality O linked_power_gap c hp hm
end UnbalRaney

#print axioms UnbalRaney.arc_rotation
#print axioms UnbalRaney.raney_forward_contracting
#print axioms UnbalRaney.one_sided_rotation_summand
#print axioms UnbalRaney.one_sided_prefix_bound
#print axioms UnbalRaney.amplitude_ratio
#print axioms UnbalRaney.amplitude_ratio_minus
#print axioms UnbalRaney.subset_concentration_le_complexity
#print axioms UnbalRaney.global_min_raney
#print axioms UnbalRaney.global_min_raney_minus
#print axioms UnbalRaney.linear_complexity_inequality
#print axioms UnbalRaney.one_sided_positive_entropy_cutoff
#print axioms UnbalRaney.amplitude_positive_entropy_cutoff
#print axioms UnbalRaney.linear_box_inequality
#print axioms UnbalRaney.linked_power_gap
#print axioms UnbalRaney.linked_one_sided
#print axioms UnbalRaney.linked_amplitude
#print axioms UnbalRaney.linked_linear_box
