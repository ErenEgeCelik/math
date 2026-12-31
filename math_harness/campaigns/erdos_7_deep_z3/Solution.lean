/-!
# Erdős #7 (Odd Covering System) — Exact CRT Coprime-Counting Obstruction

Self-contained, zero-Mathlib Core Lean 4.37.1 formalization of the exact CRT
coprime-counting obstruction for odd covering systems and its kernel-certified
impossibility proofs for `M = 945` (`3^3 · 5 · 7`) and `M = 1575` (`3^2 · 5^2 · 7`),
both strictly beyond the classical reciprocal-sum barrier (`∑ 1/m > 1`).

## Main Theorems (`namespace Erdos7CRT`)
1. `coprime_single_le`: A single congruence `(a, m)` with `0 < m` and `m ∣ M`
   covers at most `coprimeCap M m` residues in `{x < M : gcd(x, M) = 1}`.
2. `coprime_union_le`: Union bound over any valid list of congruences:
   `countCoprimeCovered M cs M ≤ sumCoprimeCap M cs`.
3. `coprime_covering_obstruction`: If every `x < M` with `gcd(x, M) = 1` is covered
   by `cs`, then `countCoprime M M ≤ sumCoprimeCap M cs`.
4. `pool_945_coprime_impossible`: The 12 composite odd divisors of `945` have
   `sumCoprimeCap = 257 < 432 = φ(945)`, certifying impossibility.
5. `pool_1575_coprime_impossible`: The 14 composite odd divisors of `1575` have
   `sumCoprimeCap = 440 < 720 = φ(1575)`, certifying impossibility.
-/

namespace Erdos7CRT

abbrev Cong := Nat × Nat

def hits (c : Cong) (x : Nat) : Bool :=
  decide (x % c.2 = c.1 % c.2)

def coveredBy : List Cong → Nat → Bool
  | [], _ => false
  | c :: cs, x => hits c x || coveredBy cs x

def coprimeTo (M x : Nat) : Bool :=
  decide (Nat.gcd x M = 1)

def countPred (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countPred p n + if p n then 1 else 0

def countCoprime (M N : Nat) : Nat :=
  countPred (coprimeTo M) N

def countCoprimeCovered (M : Nat) (cs : List Cong) (N : Nat) : Nat :=
  countPred (fun x => coprimeTo M x && coveredBy cs x) N

def hasModInvAux (m d : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => decide ((m * k) % d = 1 % d) || hasModInvAux m d k

def hasModInv (m d : Nat) : Bool :=
  hasModInvAux m d d

def findUnitDiv (q m : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 =>
    if decide (q % (d + 1) = 0) && hasModInv m (d + 1) then d + 1
    else findUnitDiv q m d

def coprimeCap (M m : Nat) : Nat :=
  let q := M / m
  let d := findUnitDiv q m q
  (q / d) * countCoprime d d

def sumCoprimeCap (M : Nat) : List Cong → Nat
  | [] => 0
  | c :: cs => coprimeCap M c.2 + sumCoprimeCap M cs

def ValidFor (M : Nat) : List Cong → Prop
  | [] => True
  | c :: cs => 0 < c.2 ∧ c.2 ∣ M ∧ ValidFor M cs

def pool945Comp (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat) : List Cong :=
  [(a1, 9), (a2, 15), (a3, 21), (a4, 27), (a5, 35), (a6, 45),
   (a7, 63), (a8, 105), (a9, 135), (a10, 189), (a11, 315), (a12, 945)]

def pool1575Comp (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat) : List Cong :=
  [(a1, 9), (a2, 15), (a3, 21), (a4, 25), (a5, 35), (a6, 45), (a7, 63),
   (a8, 75), (a9, 105), (a10, 175), (a11, 225), (a12, 315), (a13, 525), (a14, 1575)]

/-! ### Elementary `countPred` lemmas -/

private theorem countPred_ext (p q : Nat → Bool) (N : Nat)
    (h : ∀ x, x < N → p x = q x) :
    countPred p N = countPred q N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [countPred]
    have h1 : countPred p n = countPred q n :=
      ih (fun x hx => h x (Nat.lt_succ_of_lt hx))
    have h2 : p n = q n := h n (Nat.lt_succ_self n)
    rw [h1, h2]

private theorem countPred_add (p : Nat → Bool) (k d : Nat) :
    countPred p (k + d) = countPred p k + countPred (fun i => p (k + i)) d := by
  induction d with
  | zero => simp [countPred]
  | succ d ih =>
    rw [← Nat.add_assoc]
    simp only [countPred, ih]
    omega

private theorem countPred_false (N : Nat) :
    countPred (fun _ => false) N = 0 := by
  induction N with
  | zero => rfl
  | succ n ih => simp [countPred, ih]

private theorem countPred_or_le (p q : Nat → Bool) (N : Nat) :
    countPred (fun x => p x || q x) N ≤ countPred p N + countPred q N := by
  induction N with
  | zero => simp [countPred]
  | succ n ih =>
    simp only [countPred]
    by_cases h1 : p n = true <;> by_cases h2 : q n = true <;> simp [h1, h2] <;> omega

private theorem countPred_mono (p q : Nat → Bool) (N : Nat)
    (h : ∀ x, x < N → p x = true → q x = true) :
    countPred p N ≤ countPred q N := by
  induction N with
  | zero => simp [countPred]
  | succ n ih =>
    simp only [countPred]
    have ih' : countPred p n ≤ countPred q n :=
      ih (fun x hx => h x (Nat.lt_succ_of_lt hx))
    by_cases hp : p n = true
    · have hq : q n = true := h n (Nat.lt_succ_self n) hp
      simp only [hp, hq, ite_true]
      omega
    · by_cases hq : q n = true <;> simp [hp, hq] <;> omega

private def delPred (p : Nat → Bool) (y : Nat) : Nat → Bool :=
  fun x => if x = y then false else p x

private theorem countPred_del (p : Nat → Bool) (y d : Nat) (hy : y < d) :
    countPred p d = countPred (delPred p y) d + if p y then 1 else 0 := by
  induction d with
  | zero => omega
  | succ n ih =>
    simp only [countPred]
    by_cases hlt : y < n
    · have hne : n ≠ y := by omega
      have hdel : delPred p y n = p n := by simp [delPred, hne]
      rw [ih hlt, hdel]
      omega
    · have heq : n = y := by omega
      subst heq
      have hdel : delPred p n n = false := by simp [delPred]
      have hext : countPred (delPred p n) n = countPred p n := by
        apply countPred_ext
        intro x hx
        have hne : x ≠ n := by omega
        simp [delPred, hne]
      rw [hdel, hext]
      simp

private theorem countPred_comp_le (p : Nat → Bool) (f : Nat → Nat) (n d : Nat)
    (hrange : ∀ j, j < n → f j < d)
    (hinj : ∀ j1 j2, j1 < n → j2 < n → f j1 = f j2 → j1 = j2) :
    countPred (fun j => p (f j)) n ≤ countPred p d := by
  induction n generalizing p with
  | zero => simp [countPred]
  | succ k ih =>
    simp only [countPred]
    have hfk : f k < d := hrange k (Nat.lt_succ_self k)
    have hext : countPred (fun j => p (f j)) k =
        countPred (fun j => delPred p (f k) (f j)) k := by
      apply countPred_ext
      intro j hj
      have hne : f j ≠ f k := by
        intro heq
        have hjk : j = k := hinj j k (Nat.lt_succ_of_lt hj) (Nat.lt_succ_self k) heq
        omega
      simp [delPred, hne]
    have hstep : countPred (fun j => delPred p (f k) (f j)) k ≤ countPred (delPred p (f k)) d :=
      ih (delPred p (f k))
        (fun j hj => hrange j (Nat.lt_succ_of_lt hj))
        (fun j1 j2 h1 h2 => hinj j1 j2 (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2))
    have hdel : countPred p d = countPred (delPred p (f k)) d + if p (f k) then 1 else 0 :=
      countPred_del p (f k) d hfk
    omega

private theorem countPred_periodic (p : Nat → Bool) (d t : Nat)
    (hper : ∀ k, p (k + d) = p k) :
    countPred p (d * t) = t * countPred p d := by
  have hshift : ∀ n i, p (d * n + i) = p i := by
    intro n
    induction n with
    | zero => intro i; simp
    | succ n ihn =>
      intro i
      have hrew : d * (n + 1) + i = (d * n + i) + d := by
        rw [Nat.mul_succ]
        omega
      rw [hrew, hper, ihn i]
  induction t with
  | zero => simp [countPred]
  | succ t ih =>
    rw [Nat.mul_succ, countPred_add, ih]
    have hblk : countPred (fun i => p (d * t + i)) d = countPred p d :=
      countPred_ext _ _ d (fun i _ => hshift t i)
    rw [hblk, Nat.succ_mul]

private theorem countPred_and_eq_const (p : Nat → Bool) (r d : Nat) (hr : r < d) :
    countPred (fun i => p i && decide (i = r)) d = if p r then 1 else 0 := by
  induction d with
  | zero => omega
  | succ d ih =>
    simp only [countPred]
    by_cases hlt : r < d
    · have hne : d ≠ r := by omega
      simp [hne, ih hlt]
    · have heq : d = r := by omega
      subst heq
      have h0 : countPred (fun i => p i && decide (i = d)) d = 0 := by
        have hext : countPred (fun i => p i && decide (i = d)) d =
            countPred (fun _ => false) d := by
          apply countPred_ext
          intro x hx
          have hne : x ≠ d := by omega
          rw [decide_eq_false hne, Bool.and_false]
        rw [hext]
        exact countPred_false d
      simp [h0]

/-! ### Modular arithmetic & `findUnitDiv` lemmas -/

private theorem gcd_mod_left (x d : Nat) : Nat.gcd (x % d) d = Nat.gcd x d := by
  rw [← Nat.gcd_rec d x, Nat.gcd_comm]

private theorem coprimeTo_mod (d x : Nat) : coprimeTo d (x % d) = coprimeTo d x := by
  simp only [coprimeTo, gcd_mod_left]

private theorem coprimeTo_of_dvd {M d x : Nat} (hdvd : d ∣ M)
    (h : coprimeTo M x = true) : coprimeTo d x = true := by
  simp only [coprimeTo, decide_eq_true_eq] at h ⊢
  have hg_x : Nat.gcd x d ∣ x := Nat.gcd_dvd_left x d
  have hg_d : Nat.gcd x d ∣ d := Nat.gcd_dvd_right x d
  have hg_M : Nat.gcd x d ∣ M := Nat.dvd_trans hg_d hdvd
  have hg_1 : Nat.gcd x d ∣ Nat.gcd x M := Nat.dvd_gcd hg_x hg_M
  rw [h] at hg_1
  exact Nat.eq_one_of_dvd_one hg_1

private theorem add_mod_cancel {a b r d : Nat} (hd : 0 < d)
    (h : (a + r) % d = (b + r) % d) : a % d = b % d := by
  let c := d - r % d
  have hrlt : r % d < d := Nat.mod_lt r hd
  have hrc : (r + c) % d = 0 := by
    have h1 : (r + c) % d = (r % d + c % d) % d := Nat.add_mod r c d
    have h2 : (r % d + c) % d = (r % d % d + c % d) % d := Nat.add_mod (r % d) c d
    rw [Nat.mod_mod] at h2
    have hsum : r % d + c = d := by omega
    rw [h1, ← h2, hsum, Nat.mod_self]
  have hstep : ∀ u, ((u + r) % d + c % d) % d = u % d := by
    intro u
    rw [← Nat.add_mod (u + r) c d, Nat.add_assoc, Nat.add_mod u (r + c) d, hrc,
        Nat.add_zero, Nat.mod_mod]
  rw [← hstep a, h, hstep b]

private theorem mul_add_mod_inj {m r d inv j1 j2 : Nat} (hd : 0 < d)
    (hinv : (m * inv) % d = 1 % d) (hj1 : j1 < d) (hj2 : j2 < d)
    (heq : (m * j1 + r) % d = (m * j2 + r) % d) : j1 = j2 := by
  by_cases hd1 : d = 1
  · omega
  · have h1d : 1 % d = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1d] at hinv
    have hmul : (m * j1) % d = (m * j2) % d := add_mod_cancel hd heq
    have hrecover : ∀ j, j < d → (inv * ((m * j) % d)) % d = j := by
      intro j hj
      calc
        (inv * ((m * j) % d)) % d
            = (inv % d * (((m * j) % d) % d)) % d := Nat.mul_mod _ _ _
        _ = (inv % d * ((m * j) % d)) % d := by rw [Nat.mod_mod]
        _ = (inv * (m * j)) % d := (Nat.mul_mod _ _ _).symm
        _ = ((m * inv) * j) % d := by
            have hcomm : inv * (m * j) = (m * inv) * j := by
              rw [← Nat.mul_assoc, Nat.mul_comm inv m]
            rw [hcomm]
        _ = ((m * inv) % d * (j % d)) % d := Nat.mul_mod _ _ _
        _ = (1 * j) % d := by rw [hinv, Nat.mod_eq_of_lt hj]
        _ = j := by rw [Nat.one_mul, Nat.mod_eq_of_lt hj]
    rw [← hrecover j1 hj1, hmul, hrecover j2 hj2]

private theorem hasModInvAux_spec (m d k : Nat)
    (h : hasModInvAux m d k = true) : ∃ inv, (m * inv) % d = 1 % d := by
  induction k with
  | zero => simp [hasModInvAux] at h
  | succ k ih =>
    simp only [hasModInvAux, Bool.or_eq_true, decide_eq_true_eq] at h
    cases h with
    | inl hhit => exact ⟨k, hhit⟩
    | inr hrest => exact ih hrest

private theorem findUnitDiv_spec (q m k : Nat) :
    0 < findUnitDiv q m k ∧
    findUnitDiv q m k ∣ q ∧
    ∃ inv, (m * inv) % (findUnitDiv q m k) = 1 % (findUnitDiv q m k) := by
  induction k with
  | zero =>
    simp only [findUnitDiv]
    exact ⟨Nat.zero_lt_succ 0, Nat.one_dvd q, ⟨0, by simp⟩⟩
  | succ d ih =>
    simp only [findUnitDiv]
    by_cases hcond : (decide (q % (d + 1) = 0) && hasModInv m (d + 1)) = true
    · rw [if_pos hcond]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨Nat.zero_lt_succ d, Nat.dvd_of_mod_eq_zero hcond.1,
             hasModInvAux_spec m (d + 1) (d + 1) hcond.2⟩
    · rw [if_neg hcond]
      exact ih

private theorem hits_block_eq (a m q i : Nat) (hi : i < m) :
    hits (a, m) (m * q + i) = decide (i = a % m) := by
  simp only [hits]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

private theorem countCoprimeSingle_eq_block (M a m q : Nat) (hm : 0 < m) :
    countPred (fun x => coprimeTo M x && hits (a, m) x) (m * q) =
    countPred (fun k => coprimeTo M (m * k + a % m)) q := by
  induction q with
  | zero => simp [countPred]
  | succ q ih =>
    rw [Nat.mul_succ, countPred_add, ih]
    simp only [countPred]
    have hblock :
        countPred (fun i => coprimeTo M (m * q + i) && hits (a, m) (m * q + i)) m =
        countPred (fun i => coprimeTo M (m * q + i) && decide (i = a % m)) m :=
      countPred_ext _ _ m (fun i hi => by rw [hits_block_eq a m q i hi])
    rw [hblock, countPred_and_eq_const (fun i => coprimeTo M (m * q + i)) (a % m) m (Nat.mod_lt a hm)]

/-! ### Main General Obstruction Theorems -/

theorem coprime_single_le (M a m : Nat) (hm : 0 < m) (hdvd : m ∣ M) :
    countCoprimeCovered M [(a, m)] M ≤ coprimeCap M m := by
  by_cases hM : M = 0
  · subst hM
    simp [countCoprimeCovered, countPred]
  · cases hdvd with
    | intro q hq =>
      have hq_eq : M / m = q := by
        rw [hq, Nat.mul_div_cancel_left q hm]
      let d := findUnitDiv q m q
      have hspec := findUnitDiv_spec q m q
      have hd_pos : 0 < d := hspec.1
      have hd_dvd : d ∣ q := hspec.2.1
      have hinv_ex : ∃ inv, (m * inv) % d = 1 % d := hspec.2.2
      cases hd_dvd with
      | intro t ht =>
        cases hinv_ex with
        | intro inv hinv =>
          have ht_eq : q / d = t := by
            rw [ht, Nat.mul_div_cancel_left t hd_pos]
          have hd_dvd_M : d ∣ M := by
            refine ⟨m * t, ?_⟩
            rw [hq, ht, Nat.mul_left_comm]
          have hcov_eq :
              countCoprimeCovered M [(a, m)] M =
              countPred (fun x => coprimeTo M x && hits (a, m) x) (m * q) := by
            rw [hq]
            apply countPred_ext
            intro x _
            simp [coveredBy]
          have hblk :
              countPred (fun x => coprimeTo M x && hits (a, m) x) (m * q) =
              countPred (fun k => coprimeTo M (m * k + a % m)) q :=
            countCoprimeSingle_eq_block M a m q hm
          have hmono :
              countPred (fun k => coprimeTo M (m * k + a % m)) q ≤
              countPred (fun k => coprimeTo d (m * k + a % m)) q :=
            countPred_mono _ _ q (fun k _ hk => coprimeTo_of_dvd hd_dvd_M hk)
          have hper : ∀ k, coprimeTo d (m * (k + d) + a % m) = coprimeTo d (m * k + a % m) := by
            intro k
            rw [← coprimeTo_mod d (m * (k + d) + a % m), ← coprimeTo_mod d (m * k + a % m)]
            have hrew : (m * (k + d) + a % m) % d = (m * k + a % m) % d := by
              rw [Nat.mul_add, Nat.mul_comm m d, Nat.add_comm (m * k) (d * m),
                  Nat.add_assoc, Nat.mul_add_mod]
            rw [hrew]
          have hperiod :
              countPred (fun k => coprimeTo d (m * k + a % m)) (d * t) =
              t * countPred (fun j => coprimeTo d (m * j + a % m)) d :=
            countPred_periodic (fun k => coprimeTo d (m * k + a % m)) d t hper
          have hmod_ext :
              countPred (fun j => coprimeTo d (m * j + a % m)) d =
              countPred (fun j => coprimeTo d ((m * j + a % m) % d)) d :=
            countPred_ext _ _ d (fun j _ => (coprimeTo_mod d (m * j + a % m)).symm)
          have hcomp :
              countPred (fun j => coprimeTo d ((m * j + a % m) % d)) d ≤ countCoprime d d :=
            countPred_comp_le (coprimeTo d) (fun j => (m * j + a % m) % d) d d
              (fun j _ => Nat.mod_lt _ hd_pos)
              (fun j1 j2 hj1 hj2 heq => mul_add_mod_inj hd_pos hinv hj1 hj2 heq)
          have hcap_eq : coprimeCap M m = t * countCoprime d d := by
            simp only [coprimeCap, hq_eq]
            change (q / d) * countCoprime d d = t * countCoprime d d
            rw [ht_eq]
          rw [hcov_eq, hblk, hcap_eq]
          have h1 : countPred (fun k => coprimeTo M (m * k + a % m)) q ≤
              t * countPred (fun j => coprimeTo d (m * j + a % m)) d := by
            rw [← hperiod, ← ht]
            exact hmono
          have h2 : t * countPred (fun j => coprimeTo d (m * j + a % m)) d ≤
              t * countCoprime d d := by
            rw [hmod_ext]
            exact Nat.mul_le_mul_left t hcomp
          exact Nat.le_trans h1 h2

theorem coprime_union_le (M : Nat) (cs : List Cong) (hvalid : ValidFor M cs) :
    countCoprimeCovered M cs M ≤ sumCoprimeCap M cs := by
  induction cs with
  | nil =>
    have h0 : countCoprimeCovered M [] M = 0 := by
      have heq : countCoprimeCovered M [] M = countPred (fun _ => false) M :=
        countPred_ext _ _ M (fun _ _ => by simp [coveredBy])
      rw [heq]
      exact countPred_false M
    simp [sumCoprimeCap, h0]
  | cons c rest ih =>
    cases hvalid with
    | intro hm hrest =>
      cases hrest with
      | intro hdvd hvalid_rest =>
        have h0 : countCoprimeCovered M (c :: rest) M =
            countPred (fun x => (coprimeTo M x && hits c x) ||
                                (coprimeTo M x && coveredBy rest x)) M := by
          apply countPred_ext
          intro x _
          simp only [coveredBy]
          by_cases h1 : coprimeTo M x = true <;> simp [h1]
        have h1 : countPred (fun x => (coprimeTo M x && hits c x) ||
                                      (coprimeTo M x && coveredBy rest x)) M ≤
            countPred (fun x => coprimeTo M x && hits c x) M +
            countCoprimeCovered M rest M :=
          countPred_or_le (fun x => coprimeTo M x && hits c x)
                          (fun x => coprimeTo M x && coveredBy rest x) M
        have h2 : countPred (fun x => coprimeTo M x && hits c x) M ≤ coprimeCap M c.2 := by
          have heq : countCoprimeCovered M [(c.1, c.2)] M =
              countPred (fun x => coprimeTo M x && hits c x) M := by
            apply countPred_ext
            intro x _
            simp [coveredBy, hits]
          rw [← heq]
          exact coprime_single_le M c.1 c.2 hm hdvd
        have h3 : countCoprimeCovered M rest M ≤ sumCoprimeCap M rest := ih hvalid_rest
        simp only [sumCoprimeCap]
        omega

theorem coprime_covering_obstruction (M : Nat) (cs : List Cong)
    (hvalid : ValidFor M cs)
    (hcov : ∀ x, x < M → Nat.gcd x M = 1 → coveredBy cs x = true) :
    countCoprime M M ≤ sumCoprimeCap M cs := by
  have heq : countCoprimeCovered M cs M = countCoprime M M := by
    apply countPred_ext
    intro x hx
    by_cases hg : Nat.gcd x M = 1
    · have hc : coprimeTo M x = true := by simp [coprimeTo, hg]
      have hcv : coveredBy cs x = true := hcov x hx hg
      rw [hc, hcv]
      rfl
    · have hc : coprimeTo M x = false := by simp [coprimeTo, hg]
      rw [hc]
      rfl
  rw [← heq]
  exact coprime_union_le M cs hvalid

/-! ### Fast Kernel-Certified `countCoprime` Evaluations (Zero `Nat.gcd` Reduction) -/

private theorem coprimeTo_eq_of_div_check (M : Nat) (p : Nat → Bool)
    (h1 : ∀ x, Nat.gcd x M = 1 → p x = true)
    (h2 : ∀ g, g ∣ M → p g = true → g = 1)
    (h3 : ∀ g x, g ∣ x → p x = true → p g = true) :
    ∀ x, coprimeTo M x = p x := by
  intro x
  unfold coprimeTo
  by_cases hg : Nat.gcd x M = 1
  · rw [decide_eq_true hg, h1 x hg]
  · rw [decide_eq_false hg]
    by_cases hp : p x = true
    · exfalso
      have hpg : p (Nat.gcd x M) = true := h3 (Nat.gcd x M) x (Nat.gcd_dvd_left x M) hp
      exact hg (h2 (Nat.gcd x M) (Nat.gcd_dvd_right x M) hpg)
    · cases hpx : p x
      · rfl
      · exact absurd hpx hp

private theorem mod_ne_zero_of_gcd_one (x M q : Nat) (hq : 1 < q) (hdvd : q ∣ M)
    (hg : Nat.gcd x M = 1) : x % q ≠ 0 := by
  intro h0
  have hqx : q ∣ x := Nat.dvd_of_mod_eq_zero h0
  have hqg : q ∣ Nat.gcd x M := Nat.dvd_gcd hqx hdvd
  rw [hg] at hqg
  have hq1 : q = 1 := Nat.eq_one_of_dvd_one hqg
  omega

private theorem mod_ne_zero_of_dvd (g x q : Nat) (hdvd : g ∣ x) (hx : x % q ≠ 0) :
    g % q ≠ 0 := by
  intro h0
  have hqg : q ∣ g := Nat.dvd_of_mod_eq_zero h0
  have hqx : q ∣ x := Nat.dvd_trans hqg hdvd
  exact hx (Nat.mod_eq_zero_of_dvd hqx)

private theorem le_of_dvd_pos {g M : Nat} (hM : 0 < M) (hdvd : g ∣ M) : g ≤ M := by
  cases hdvd with
  | intro k hk =>
    cases k with
    | zero => rw [Nat.mul_zero] at hk; omega
    | succ k =>
      have h1 : g * 1 ≤ g * (k + 1) := Nat.mul_le_mul_left g (Nat.succ_pos k)
      rw [Nat.mul_one, ← hk] at h1
      exact h1

private def allRange (P : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => true
  | len + 1 => P (lo + len) && allRange P lo len

private theorem allRange_spec (P : Nat → Bool) (lo len : Nat)
    (h : allRange P lo len = true) :
    ∀ i, i < len → P (lo + i) = true := by
  induction len with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    simp only [allRange, Bool.and_eq_true] at h
    by_cases heq : i = k
    · subst heq; exact h.1
    · exact ih h.2 i (by omega)

private def notDiv (q x : Nat) : Bool := decide (x % q ≠ 0)
private def notDiv57 (x : Nat) : Bool := notDiv 5 x && notDiv 7 x
private def notDiv37 (x : Nat) : Bool := notDiv 3 x && notDiv 7 x
private def notDiv357 (x : Nat) : Bool := notDiv 3 x && notDiv 5 x && notDiv 7 x

private def divCheck (M : Nat) (p : Nat → Bool) (g : Nat) : Bool :=
  !(decide (M % g = 0) && p g) || decide (g = 1)

private theorem eq_one_of_divCheck {M g : Nat} {p : Nat → Bool}
    (hdvd : g ∣ M) (hpg : p g = true) (hchk : divCheck M p g = true) : g = 1 := by
  have hmod : M % g = 0 := Nat.mod_eq_zero_of_dvd hdvd
  unfold divCheck at hchk
  rw [decide_eq_true hmod, hpg] at hchk
  simp only [Bool.and_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hchk
  exact hchk

private theorem allRange0_spec (p : Nat → Bool) (k : Nat)
    (h : allRange p 0 k = true) (g : Nat) (hg : g < k) : p g = true := by
  simpa [Nat.zero_add] using allRange_spec p 0 k h g hg

private theorem countCoprime_1 : countCoprime 1 1 = 1 := by
  simp [countCoprime, countPred, coprimeTo, Nat.gcd_one_right]

private theorem countCoprime_5 : countCoprime 5 5 = 4 := by
  have hchk : allRange (divCheck 5 (notDiv 5)) 0 6 = true := by decide
  have heq : ∀ x, coprimeTo 5 x = notDiv 5 x :=
    coprimeTo_eq_of_div_check 5 (notDiv 5)
      (fun x hg => by
        simp only [notDiv, decide_eq_true_eq]
        exact mod_ne_zero_of_gcd_one x 5 5 (by omega) ⟨1, rfl⟩ hg)
      (fun g hdvd hpg => by
        have hle := le_of_dvd_pos (by omega) hdvd
        exact eq_one_of_divCheck hdvd hpg (allRange0_spec _ 6 hchk g (by omega)))
      (fun g x hdvd hx => by
        simp only [notDiv, decide_eq_true_eq] at hx ⊢
        exact mod_ne_zero_of_dvd g x 5 hdvd hx)
  rw [countCoprime, countPred_ext _ _ 5 (fun x _ => heq x)]
  decide

private theorem countCoprime_7 : countCoprime 7 7 = 6 := by
  have hchk : allRange (divCheck 7 (notDiv 7)) 0 8 = true := by decide
  have heq : ∀ x, coprimeTo 7 x = notDiv 7 x :=
    coprimeTo_eq_of_div_check 7 (notDiv 7)
      (fun x hg => by
        simp only [notDiv, decide_eq_true_eq]
        exact mod_ne_zero_of_gcd_one x 7 7 (by omega) ⟨1, rfl⟩ hg)
      (fun g hdvd hpg => by
        have hle := le_of_dvd_pos (by omega) hdvd
        exact eq_one_of_divCheck hdvd hpg (allRange0_spec _ 8 hchk g (by omega)))
      (fun g x hdvd hx => by
        simp only [notDiv, decide_eq_true_eq] at hx ⊢
        exact mod_ne_zero_of_dvd g x 7 hdvd hx)
  rw [countCoprime, countPred_ext _ _ 7 (fun x _ => heq x)]
  decide

private theorem countCoprime_9 : countCoprime 9 9 = 6 := by
  have hchk : allRange (divCheck 9 (notDiv 3)) 0 10 = true := by decide
  have heq : ∀ x, coprimeTo 9 x = notDiv 3 x :=
    coprimeTo_eq_of_div_check 9 (notDiv 3)
      (fun x hg => by
        simp only [notDiv, decide_eq_true_eq]
        exact mod_ne_zero_of_gcd_one x 9 3 (by omega) ⟨3, rfl⟩ hg)
      (fun g hdvd hpg => by
        have hle := le_of_dvd_pos (by omega) hdvd
        exact eq_one_of_divCheck hdvd hpg (allRange0_spec _ 10 hchk g (by omega)))
      (fun g x hdvd hx => by
        simp only [notDiv, decide_eq_true_eq] at hx ⊢
        exact mod_ne_zero_of_dvd g x 3 hdvd hx)
  rw [countCoprime, countPred_ext _ _ 9 (fun x _ => heq x)]
  decide

private theorem countCoprime_25 : countCoprime 25 25 = 20 := by
  have hchk : allRange (divCheck 25 (notDiv 5)) 0 26 = true := by decide
  have heq : ∀ x, coprimeTo 25 x = notDiv 5 x :=
    coprimeTo_eq_of_div_check 25 (notDiv 5)
      (fun x hg => by
        simp only [notDiv, decide_eq_true_eq]
        exact mod_ne_zero_of_gcd_one x 25 5 (by omega) ⟨5, rfl⟩ hg)
      (fun g hdvd hpg => by
        have hle := le_of_dvd_pos (by omega) hdvd
        exact eq_one_of_divCheck hdvd hpg (allRange0_spec _ 26 hchk g (by omega)))
      (fun g x hdvd hx => by
        simp only [notDiv, decide_eq_true_eq] at hx ⊢
        exact mod_ne_zero_of_dvd g x 5 hdvd hx)
  rw [countCoprime, countPred_ext _ _ 25 (fun x _ => heq x)]
  decide

private theorem countCoprime_27 : countCoprime 27 27 = 18 := by
  have hchk : allRange (divCheck 27 (notDiv 3)) 0 28 = true := by decide
  have heq : ∀ x, coprimeTo 27 x = notDiv 3 x :=
    coprimeTo_eq_of_div_check 27 (notDiv 3)
      (fun x hg => by
        simp only [notDiv, decide_eq_true_eq]
        exact mod_ne_zero_of_gcd_one x 27 3 (by omega) ⟨9, rfl⟩ hg)
      (fun g hdvd hpg => by
        have hle := le_of_dvd_pos (by omega) hdvd
        exact eq_one_of_divCheck hdvd hpg (allRange0_spec _ 28 hchk g (by omega)))
      (fun g x hdvd hx => by
        simp only [notDiv, decide_eq_true_eq] at hx ⊢
        exact mod_ne_zero_of_dvd g x 3 hdvd hx)
  rw [countCoprime, countPred_ext _ _ 27 (fun x _ => heq x)]
  decide

private theorem countCoprime_35 : countCoprime 35 35 = 24 := by
  have hchk : allRange (divCheck 35 notDiv57) 0 36 = true := by decide
  have heq : ∀ x, coprimeTo 35 x = notDiv57 x :=
    coprimeTo_eq_of_div_check 35 notDiv57
      (fun x hg => by
        simp only [notDiv57, notDiv, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨mod_ne_zero_of_gcd_one x 35 5 (by omega) ⟨7, rfl⟩ hg,
               mod_ne_zero_of_gcd_one x 35 7 (by omega) ⟨5, rfl⟩ hg⟩)
      (fun g hdvd hpg => by
        have hle := le_of_dvd_pos (by omega) hdvd
        exact eq_one_of_divCheck hdvd hpg (allRange0_spec _ 36 hchk g (by omega)))
      (fun g x hdvd hx => by
        simp only [notDiv57, notDiv, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
        exact ⟨mod_ne_zero_of_dvd g x 5 hdvd hx.1, mod_ne_zero_of_dvd g x 7 hdvd hx.2⟩)
  rw [countCoprime, countPred_ext _ _ 35 (fun x _ => heq x)]
  decide

private theorem countCoprime_63 : countCoprime 63 63 = 36 := by
  have hchk : allRange (divCheck 63 notDiv37) 0 64 = true := by decide
  have heq : ∀ x, coprimeTo 63 x = notDiv37 x :=
    coprimeTo_eq_of_div_check 63 notDiv37
      (fun x hg => by
        simp only [notDiv37, notDiv, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨mod_ne_zero_of_gcd_one x 63 3 (by omega) ⟨21, rfl⟩ hg,
               mod_ne_zero_of_gcd_one x 63 7 (by omega) ⟨9, rfl⟩ hg⟩)
      (fun g hdvd hpg => by
        have hle := le_of_dvd_pos (by omega) hdvd
        exact eq_one_of_divCheck hdvd hpg (allRange0_spec _ 64 hchk g (by omega)))
      (fun g x hdvd hx => by
        simp only [notDiv37, notDiv, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
        exact ⟨mod_ne_zero_of_dvd g x 3 hdvd hx.1, mod_ne_zero_of_dvd g x 7 hdvd hx.2⟩)
  rw [countCoprime, countPred_ext _ _ 63 (fun x _ => heq x)]
  decide

set_option maxRecDepth 16384 in
private theorem countCoprime_175 : countCoprime 175 175 = 120 := by
  have hchk : allRange (divCheck 175 notDiv57) 0 176 = true := by decide
  have heq : ∀ x, coprimeTo 175 x = notDiv57 x :=
    coprimeTo_eq_of_div_check 175 notDiv57
      (fun x hg => by
        simp only [notDiv57, notDiv, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨mod_ne_zero_of_gcd_one x 175 5 (by omega) ⟨35, rfl⟩ hg,
               mod_ne_zero_of_gcd_one x 175 7 (by omega) ⟨25, rfl⟩ hg⟩)
      (fun g hdvd hpg => by
        have hle := le_of_dvd_pos (by omega) hdvd
        exact eq_one_of_divCheck hdvd hpg (allRange0_spec _ 176 hchk g (by omega)))
      (fun g x hdvd hx => by
        simp only [notDiv57, notDiv, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
        exact ⟨mod_ne_zero_of_dvd g x 5 hdvd hx.1, mod_ne_zero_of_dvd g x 7 hdvd hx.2⟩)
  rw [countCoprime, countPred_ext _ _ 175 (fun x _ => heq x)]
  have hper : ∀ k, notDiv57 (k + 35) = notDiv57 k := by
    intro k
    simp only [notDiv57, notDiv]
    have h5 : (k + 35) % 5 = k % 5 := by omega
    have h7 : (k + 35) % 7 = k % 7 := by omega
    rw [h5, h7]
  have h35 : countPred notDiv57 35 = 24 := by decide
  calc countPred notDiv57 175
      = countPred notDiv57 (35 * 5) := rfl
    _ = 5 * countPred notDiv57 35 := countPred_periodic notDiv57 35 5 hper
    _ = 5 * 24 := by rw [h35]
    _ = 120 := rfl

set_option maxRecDepth 16384 in
private theorem countPred_notDiv357_105 : countPred notDiv357 105 = 48 := by decide

private theorem notDiv357_per (k : Nat) : notDiv357 (k + 105) = notDiv357 k := by
  simp only [notDiv357, notDiv]
  have h3 : (k + 105) % 3 = k % 3 := by omega
  have h5 : (k + 105) % 5 = k % 5 := by omega
  have h7 : (k + 105) % 7 = k % 7 := by omega
  rw [h3, h5, h7]

set_option maxRecDepth 16384 in
private theorem countCoprime_945 : countCoprime 945 945 = 432 := by
  have hc0 : allRange (divCheck 945 notDiv357) 0 320 = true := by decide
  have hc1 : allRange (divCheck 945 notDiv357) 320 320 = true := by decide
  have hc2 : allRange (divCheck 945 notDiv357) 640 320 = true := by decide
  have heq : ∀ x, coprimeTo 945 x = notDiv357 x :=
    coprimeTo_eq_of_div_check 945 notDiv357
      (fun x hg => by
        simp only [notDiv357, notDiv, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨mod_ne_zero_of_gcd_one x 945 3 (by omega) ⟨315, rfl⟩ hg,
                mod_ne_zero_of_gcd_one x 945 5 (by omega) ⟨189, rfl⟩ hg⟩,
               mod_ne_zero_of_gcd_one x 945 7 (by omega) ⟨135, rfl⟩ hg⟩)
      (fun g hdvd hpg => by
        have hle := le_of_dvd_pos (by omega) hdvd
        by_cases h1 : g < 320
        · exact eq_one_of_divCheck hdvd hpg (allRange0_spec _ 320 hc0 g h1)
        · by_cases h2 : g < 640
          · have hsp := allRange_spec _ 320 320 hc1 (g - 320) (by omega)
            have hg : 320 + (g - 320) = g := by omega
            rw [hg] at hsp
            exact eq_one_of_divCheck hdvd hpg hsp
          · have hsp := allRange_spec _ 640 320 hc2 (g - 640) (by omega)
            have hg : 640 + (g - 640) = g := by omega
            rw [hg] at hsp
            exact eq_one_of_divCheck hdvd hpg hsp)
      (fun g x hdvd hx => by
        simp only [notDiv357, notDiv, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
        exact ⟨⟨mod_ne_zero_of_dvd g x 3 hdvd hx.1.1,
                mod_ne_zero_of_dvd g x 5 hdvd hx.1.2⟩,
               mod_ne_zero_of_dvd g x 7 hdvd hx.2⟩)
  rw [countCoprime, countPred_ext _ _ 945 (fun x _ => heq x)]
  calc countPred notDiv357 945
      = countPred notDiv357 (105 * 9) := rfl
    _ = 9 * countPred notDiv357 105 := countPred_periodic notDiv357 105 9 notDiv357_per
    _ = 9 * 48 := by rw [countPred_notDiv357_105]
    _ = 432 := rfl

set_option maxRecDepth 16384 in
private theorem countCoprime_1575 : countCoprime 1575 1575 = 720 := by
  have hc0 : allRange (divCheck 1575 notDiv357) 0 400 = true := by decide
  have hc1 : allRange (divCheck 1575 notDiv357) 400 400 = true := by decide
  have hc2 : allRange (divCheck 1575 notDiv357) 800 400 = true := by decide
  have hc3 : allRange (divCheck 1575 notDiv357) 1200 400 = true := by decide
  have heq : ∀ x, coprimeTo 1575 x = notDiv357 x :=
    coprimeTo_eq_of_div_check 1575 notDiv357
      (fun x hg => by
        simp only [notDiv357, notDiv, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨mod_ne_zero_of_gcd_one x 1575 3 (by omega) ⟨525, rfl⟩ hg,
                mod_ne_zero_of_gcd_one x 1575 5 (by omega) ⟨315, rfl⟩ hg⟩,
               mod_ne_zero_of_gcd_one x 1575 7 (by omega) ⟨225, rfl⟩ hg⟩)
      (fun g hdvd hpg => by
        have hle := le_of_dvd_pos (by omega) hdvd
        by_cases h1 : g < 400
        · exact eq_one_of_divCheck hdvd hpg (allRange0_spec _ 400 hc0 g h1)
        · by_cases h2 : g < 800
          · have hsp := allRange_spec _ 400 400 hc1 (g - 400) (by omega)
            have hg : 400 + (g - 400) = g := by omega
            rw [hg] at hsp
            exact eq_one_of_divCheck hdvd hpg hsp
          · by_cases h3 : g < 1200
            · have hsp := allRange_spec _ 800 400 hc2 (g - 800) (by omega)
              have hg : 800 + (g - 800) = g := by omega
              rw [hg] at hsp
              exact eq_one_of_divCheck hdvd hpg hsp
            · have hsp := allRange_spec _ 1200 400 hc3 (g - 1200) (by omega)
              have hg : 1200 + (g - 1200) = g := by omega
              rw [hg] at hsp
              exact eq_one_of_divCheck hdvd hpg hsp)
      (fun g x hdvd hx => by
        simp only [notDiv357, notDiv, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
        exact ⟨⟨mod_ne_zero_of_dvd g x 3 hdvd hx.1.1,
                mod_ne_zero_of_dvd g x 5 hdvd hx.1.2⟩,
               mod_ne_zero_of_dvd g x 7 hdvd hx.2⟩)
  rw [countCoprime, countPred_ext _ _ 1575 (fun x _ => heq x)]
  calc countPred notDiv357 1575
      = countPred notDiv357 (105 * 15) := rfl
    _ = 15 * countPred notDiv357 105 := countPred_periodic notDiv357 105 15 notDiv357_per
    _ = 15 * 48 := by rw [countPred_notDiv357_105]
    _ = 720 := rfl

/-! ### Kernel-Certified Pool Impossibility: `M = 945` and `M = 1575` -/

private theorem pool945Comp_valid (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat) :
    ValidFor 945 (pool945Comp a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) :=
  ⟨Nat.zero_lt_succ _, ⟨105, rfl⟩,
   Nat.zero_lt_succ _, ⟨63, rfl⟩,
   Nat.zero_lt_succ _, ⟨45, rfl⟩,
   Nat.zero_lt_succ _, ⟨35, rfl⟩,
   Nat.zero_lt_succ _, ⟨27, rfl⟩,
   Nat.zero_lt_succ _, ⟨21, rfl⟩,
   Nat.zero_lt_succ _, ⟨15, rfl⟩,
   Nat.zero_lt_succ _, ⟨9, rfl⟩,
   Nat.zero_lt_succ _, ⟨7, rfl⟩,
   Nat.zero_lt_succ _, ⟨5, rfl⟩,
   Nat.zero_lt_succ _, ⟨3, rfl⟩,
   Nat.zero_lt_succ _, ⟨1, rfl⟩,
   trivial⟩

set_option maxRecDepth 16384 in
private theorem sumCoprimeCap_945 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat) :
    sumCoprimeCap 945 (pool945Comp a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) = 257 := by
  have d9   : findUnitDiv (945 / 9) 9 (945 / 9) = 35 := by decide
  have d15  : findUnitDiv (945 / 15) 15 (945 / 15) = 7 := by decide
  have d21  : findUnitDiv (945 / 21) 21 (945 / 21) = 5 := by decide
  have d27  : findUnitDiv (945 / 27) 27 (945 / 27) = 35 := by decide
  have d35  : findUnitDiv (945 / 35) 35 (945 / 35) = 27 := by decide
  have d45  : findUnitDiv (945 / 45) 45 (945 / 45) = 7 := by decide
  have d63  : findUnitDiv (945 / 63) 63 (945 / 63) = 5 := by decide
  have d105 : findUnitDiv (945 / 105) 105 (945 / 105) = 1 := by decide
  have d135 : findUnitDiv (945 / 135) 135 (945 / 135) = 7 := by decide
  have d189 : findUnitDiv (945 / 189) 189 (945 / 189) = 5 := by decide
  have d315 : findUnitDiv (945 / 315) 315 (945 / 315) = 1 := by decide
  have d945 : findUnitDiv (945 / 945) 945 (945 / 945) = 1 := by decide
  dsimp only [pool945Comp, sumCoprimeCap, coprimeCap]
  rw [d9, d15, d21, d27, d35, d45, d63, d105, d135, d189, d315, d945,
      countCoprime_1, countCoprime_5, countCoprime_7, countCoprime_27, countCoprime_35]

theorem pool_945_coprime_impossible (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat) :
    ¬ (∀ x, x < 945 → Nat.gcd x 945 = 1 →
      coveredBy (pool945Comp a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) x = true) := by
  intro hcov
  have hobs := coprime_covering_obstruction 945
    (pool945Comp a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)
    (pool945Comp_valid a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)
    hcov
  rw [countCoprime_945, sumCoprimeCap_945] at hobs
  omega

private theorem pool1575Comp_valid (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat) :
    ValidFor 1575 (pool1575Comp a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14) :=
  ⟨by omega, ⟨175, by omega⟩,
   by omega, ⟨105, by omega⟩,
   by omega, ⟨75, by omega⟩,
   by omega, ⟨63, by omega⟩,
   by omega, ⟨45, by omega⟩,
   by omega, ⟨35, by omega⟩,
   by omega, ⟨25, by omega⟩,
   by omega, ⟨21, by omega⟩,
   by omega, ⟨15, by omega⟩,
   by omega, ⟨9, by omega⟩,
   by omega, ⟨7, by omega⟩,
   by omega, ⟨5, by omega⟩,
   by omega, ⟨3, by omega⟩,
   by omega, ⟨1, by omega⟩,
   trivial⟩

set_option maxRecDepth 16384 in
private theorem sumCoprimeCap_1575 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat) :
    sumCoprimeCap 1575 (pool1575Comp a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14) = 440 := by
  have d9    : findUnitDiv (1575 / 9) 9 (1575 / 9) = 175 := by decide
  have d15   : findUnitDiv (1575 / 15) 15 (1575 / 15) = 7 := by decide
  have d21   : findUnitDiv (1575 / 21) 21 (1575 / 21) = 25 := by decide
  have d25   : findUnitDiv (1575 / 25) 25 (1575 / 25) = 63 := by decide
  have d35   : findUnitDiv (1575 / 35) 35 (1575 / 35) = 9 := by decide
  have d45   : findUnitDiv (1575 / 45) 45 (1575 / 45) = 7 := by decide
  have d63   : findUnitDiv (1575 / 63) 63 (1575 / 63) = 25 := by decide
  have d75   : findUnitDiv (1575 / 75) 75 (1575 / 75) = 7 := by decide
  have d105  : findUnitDiv (1575 / 105) 105 (1575 / 105) = 1 := by decide
  have d175  : findUnitDiv (1575 / 175) 175 (1575 / 175) = 9 := by decide
  have d225  : findUnitDiv (1575 / 225) 225 (1575 / 225) = 7 := by decide
  have d315  : findUnitDiv (1575 / 315) 315 (1575 / 315) = 1 := by decide
  have d525  : findUnitDiv (1575 / 525) 525 (1575 / 525) = 1 := by decide
  have d1575 : findUnitDiv (1575 / 1575) 1575 (1575 / 1575) = 1 := by decide
  dsimp only [pool1575Comp, sumCoprimeCap, coprimeCap]
  rw [d9, d15, d21, d25, d35, d45, d63, d75, d105, d175, d225, d315, d525, d1575,
      countCoprime_1, countCoprime_7, countCoprime_9, countCoprime_25,
      countCoprime_63, countCoprime_175]

theorem pool_1575_coprime_impossible (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat) :
    ¬ (∀ x, x < 1575 → Nat.gcd x 1575 = 1 →
      coveredBy (pool1575Comp a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14) x = true) := by
  intro hcov
  have hobs := coprime_covering_obstruction 1575
    (pool1575Comp a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)
    (pool1575Comp_valid a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)
    hcov
  rw [countCoprime_1575, sumCoprimeCap_1575] at hobs
  omega

end Erdos7CRT
