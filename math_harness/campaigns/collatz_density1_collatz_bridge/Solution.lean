import Init

namespace CollatzDensity1Bridge

def collatz (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def collatzMinus (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n - 1

def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iter f k (f n)

def Reaches (f : Nat → Nat) (target n : Nat) : Prop :=
  ∃ k, iter f k n = target

def ReachesBelow (f : Nat → Nat) (M n : Nat) : Prop :=
  ∃ k, iter f k n < M

def IsPeriodic (f : Nat → Nat) (x : Nat) : Prop :=
  ∃ j, 0 < j ∧ iter f j x = x

def OddN (n : Nat) : Prop := n % 2 = 1

def v2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n % 2 = 0 then 1 + v2Aux fuel (n / 2) else 0

def v2 (n : Nat) : Nat := v2Aux n n

def syr (n : Nat) : Nat :=
  (3 * n + 1) / 2 ^ v2 (3 * n + 1)

def valSum : List Nat → Nat
  | [] => 0
  | a :: w => a + valSum w

def invStepRel (a R x : Nat) : Prop :=
  0 < a ∧ OddN x ∧ 3 * x + 1 = 2 ^ a * R

def AdmissibleFrom (R : Nat) : List Nat → Nat → Prop
  | [], x => R = x
  | a :: w, x => ∃ u, invStepRel a R u ∧ AdmissibleFrom u w x

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

def ZeroDensity (E : Nat → Prop) : Prop :=
  ∀ d, 0 < d → ∃ N0, ∀ N, N0 ≤ N →
    ∀ L : List Nat, L.Nodup → (∀ x ∈ L, x < N ∧ E x) → d * L.length < N

def PosLowerDensity (S : Nat → Prop) : Prop :=
  ∃ c N0, 0 < c ∧ ∀ N, N0 ≤ N →
    ∃ L : List Nat, L.Nodup ∧ (∀ x ∈ L, x < N ∧ S x) ∧ N ≤ c * L.length

/-! ### Part 1: Pure constructive LTE for `3^(q+1) ∤ 4^c - 1` (zero Classical.choice) -/

private theorem three_pow_pos (k : Nat) : 0 < 3 ^ k :=
  Nat.pow_pos (by decide : 0 < 3)

private theorem four_pow_pos (c : Nat) : 0 < 4 ^ c :=
  Nat.pow_pos (by decide : 0 < 4)

private theorem two_pow_pos (k : Nat) : 0 < 2 ^ k :=
  Nat.pow_pos (by decide : 0 < 2)

private theorem three_pow_succ_eq_three_mul (k : Nat) : 3 ^ (k + 1) = 3 * 3 ^ k := by
  rw [Nat.pow_succ, Nat.mul_comm]

private theorem three_dvd_three_pow_succ (k : Nat) : 3 ∣ 3 ^ (k + 1) :=
  ⟨3 ^ k, three_pow_succ_eq_three_mul k⟩

private theorem three_pow_dvd_of_le {a b : Nat} (h : a ≤ b) : 3 ^ a ∣ 3 ^ b := by
  refine ⟨3 ^ (b - a), ?_⟩
  rw [← Nat.pow_add, Nat.add_sub_of_le h]

private theorem one_add_cube (x : Nat) :
    (1 + x) ^ 3 = 1 + 3 * x + 3 * (x * x) + x * x * x := by
  have h1 : (1 + x) ^ 3 = (1 + x) * (1 + x) * (1 + x) := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  rw [h1]
  have h3x : 3 * x = x + x + x := by
    rw [show (3 : Nat) = 1 + 1 + 1 by rfl, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have h3xx : 3 * (x * x) = x * x + x * x + x * x := by
    rw [show (3 : Nat) = 1 + 1 + 1 by rfl, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  rw [h3x, h3xx]
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  ac_rfl

private theorem four_pow_three_pow (k : Nat) :
    ∃ m, 4 ^ (3 ^ k) = 1 + 3 ^ (k + 1) * m ∧ m % 3 = 1 := by
  induction k with
  | zero =>
    exact ⟨1, by decide, by decide⟩
  | succ k ih =>
    rcases ih with ⟨m, hm, hm3⟩
    let d := 3 ^ (k + 1)
    have hpow : 4 ^ (3 ^ (k + 1)) = (4 ^ (3 ^ k)) ^ 3 := by
      rw [Nat.pow_succ, Nat.pow_mul]
    rw [hpow, hm, one_add_cube]
    have hd_eq : d = 3 * 3 ^ k := three_pow_succ_eq_three_mul k
    have h3d : 3 ^ (k + 2) = 3 * d := three_pow_succ_eq_three_mul (k + 1)
    let m' := m + d * (m * m) + 3 ^ k * d * (m * m * m)
    refine ⟨m', ?_, ?_⟩
    · have ht1 : 3 * (d * m) = (3 * d) * m := by ac_rfl
      have ht2 : 3 * (d * m * (d * m)) = (3 * d) * (d * (m * m)) := by ac_rfl
      have ht3 : d * m * (d * m) * (d * m) = (3 * d) * (3 ^ k * d * (m * m * m)) := by
        have hddd : d * d * d = (3 * d) * (3 ^ k * d) := by
          calc d * d * d
              = (3 * 3 ^ k) * d * d := by conv => lhs; arg 1; arg 1; rw [hd_eq]
            _ = (3 * d) * (3 ^ k * d) := by ac_rfl
        calc d * m * (d * m) * (d * m)
            = (d * d * d) * (m * m * m) := by ac_rfl
          _ = (3 * d) * (3 ^ k * d) * (m * m * m) := by rw [hddd]
          _ = (3 * d) * (3 ^ k * d * (m * m * m)) := by ac_rfl
      rw [h3d, ht1, ht2, ht3]
      calc 1 + (3 * d) * m + (3 * d) * (d * (m * m)) + (3 * d) * (3 ^ k * d * (m * m * m))
          = 1 + ((3 * d) * m + (3 * d) * (d * (m * m)) + (3 * d) * (3 ^ k * d * (m * m * m))) := by
            simp only [Nat.add_assoc]
        _ = 1 + (3 * d) * (m + d * (m * m) + 3 ^ k * d * (m * m * m)) := by
            rw [Nat.mul_add, Nat.mul_add]
    · have hmod_d : d % 3 = 0 := by
        rw [hd_eq]; exact Nat.mul_mod_right 3 (3 ^ k)
      have hmod1 : (d * (m * m)) % 3 = 0 := by
        simp [Nat.mul_mod, hmod_d]
      have hmod2 : (3 ^ k * d * (m * m * m)) % 3 = 0 := by
        simp [Nat.mul_mod, hmod_d]
      dsimp only [m']
      rw [Nat.add_mod, hmod2, Nat.add_zero, Nat.mod_mod, Nat.add_mod, hmod1, Nat.add_zero,
          Nat.mod_mod]
      exact hm3

private theorem one_add_mul_pow_mod (d m u : Nat) (h3d : 3 ∣ d) :
    (1 + d * m) ^ u % (3 * d) = (1 + d * (u * m)) % (3 * d) := by
  rcases h3d with ⟨d', hd'⟩
  induction u with
  | zero =>
    simp
  | succ u ih =>
    rw [Nat.pow_succ]
    calc ((1 + d * m) ^ u * (1 + d * m)) % (3 * d)
        = (((1 + d * m) ^ u % (3 * d)) * ((1 + d * m) % (3 * d))) % (3 * d) := Nat.mul_mod _ _ _
      _ = (((1 + d * (u * m)) % (3 * d)) * ((1 + d * m) % (3 * d))) % (3 * d) := by rw [ih]
      _ = ((1 + d * (u * m)) * (1 + d * m)) % (3 * d) := (Nat.mul_mod _ _ _).symm
      _ = (1 + d * ((u + 1) * m)) % (3 * d) := by
        have hexp :
            (1 + d * (u * m)) * (1 + d * m) =
            (1 + d * ((u + 1) * m)) + (3 * d) * (d' * (u * m * m)) := by
          have hdd : d * d = (3 * d) * d' := by
            calc d * d = d * (3 * d') := by conv => lhs; rhs; rw [hd']
              _ = (3 * d) * d' := by ac_rfl
          have hcross : d * (u * m) * (d * m) = (3 * d) * (d' * (u * m * m)) := by
            calc d * (u * m) * (d * m)
                = (d * d) * (u * m * m) := by ac_rfl
              _ = (3 * d) * d' * (u * m * m) := by rw [hdd]
              _ = (3 * d) * (d' * (u * m * m)) := by ac_rfl
          have hlin : d * m + d * (u * m) = d * ((u + 1) * m) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.add_comm]
          calc (1 + d * (u * m)) * (1 + d * m)
              = 1 + (d * m + d * (u * m)) + d * (u * m) * (d * m) := by
                simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
                ac_rfl
            _ = 1 + d * ((u + 1) * m) + (3 * d) * (d' * (u * m * m)) := by
                rw [hlin, hcross]
        rw [hexp, Nat.add_mul_mod_self_left]

private theorem factor_three_aux :
    ∀ fuel c, c ≤ fuel → 0 < c → ∃ k u, 0 < u ∧ u % 3 ≠ 0 ∧ c = 3 ^ k * u
  | 0, c, hle, hpos =>
    False.elim (Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le hpos hle))
  | fuel + 1, c, hle, hpos =>
    if h3 : c % 3 = 0 then
      have hc3_eq : 3 * (c / 3) = c := by
        have h := Nat.div_add_mod c 3
        rw [h3, Nat.add_zero] at h
        exact h
      have hc3_pos : 0 < c / 3 := by
        cases hq : c / 3 with
        | zero =>
          rw [hq, Nat.mul_zero] at hc3_eq
          exact False.elim (Nat.ne_of_gt hpos hc3_eq.symm)
        | succ m =>
          exact Nat.succ_pos m
      have hc3_lt : c / 3 < c := Nat.div_lt_self hpos (by decide : 1 < 3)
      have hc3_le : c / 3 ≤ fuel := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hc3_lt hle)
      let ⟨k, u, hu_pos, hu3, hcu⟩ := factor_three_aux fuel (c / 3) hc3_le hc3_pos
      ⟨k + 1, u, hu_pos, hu3, by
        rw [three_pow_succ_eq_three_mul, Nat.mul_assoc, ← hcu, hc3_eq]⟩
    else
      ⟨0, c, hpos, h3, by rw [Nat.pow_zero, Nat.one_mul]⟩

private theorem pow_three_lt_imp_lt {k q : Nat} (h : 3 ^ k < 3 ^ q) : k < q := by
  cases Nat.lt_or_ge k q with
  | inl hlt => exact hlt
  | inr hge =>
    have hpow : 3 ^ q ≤ 3 ^ k := Nat.pow_le_pow_right (by decide : 0 < 3) hge
    exact False.elim (Nat.not_le_of_gt h hpow)

theorem three_pow_succ_not_dvd_four_pow_sub_one (q c : Nat) (hc : 0 < c) (hcq : c < 3 ^ q) :
    ¬ (3 ^ (q + 1) ∣ 4 ^ c - 1) := by
  intro hdvd
  rcases factor_three_aux c c (Nat.le_refl c) hc with ⟨k, u, hu_pos, hu3, hcu⟩
  have h3k_le : 3 ^ k ≤ c := by
    rw [hcu]
    calc 3 ^ k = 3 ^ k * 1 := (Nat.mul_one _).symm
      _ ≤ 3 ^ k * u := Nat.mul_le_mul_left _ hu_pos
  have hk_lt : k < q := pow_three_lt_imp_lt (Nat.lt_of_le_of_lt h3k_le hcq)
  have hk2_le : k + 2 ≤ q + 1 := Nat.succ_le_succ (Nat.succ_le_of_lt hk_lt)
  have hdvd_k2 : 3 ^ (k + 2) ∣ 4 ^ c - 1 :=
    Nat.dvd_trans (three_pow_dvd_of_le hk2_le) hdvd
  let d := 3 ^ (k + 1)
  have h3d_eq : 3 ^ (k + 2) = 3 * d := three_pow_succ_eq_three_mul (k + 1)
  rw [h3d_eq] at hdvd_k2
  rcases hdvd_k2 with ⟨r, hr⟩
  have h4c_pos : 1 ≤ 4 ^ c := four_pow_pos c
  have h4c_eq : 4 ^ c = 1 + (3 * d) * r := by
    have hsub := Nat.sub_add_cancel h4c_pos
    rw [hr, Nat.add_comm] at hsub
    exact hsub.symm
  have hd_pos : 0 < d := three_pow_pos (k + 1)
  have h1_lt_3d : 1 < 3 * d := by
    have h3_le : 3 ≤ 3 * d := by
      calc 3 = 3 * 1 := (Nat.mul_one 3).symm
        _ ≤ 3 * d := Nat.mul_le_mul_left 3 hd_pos
    exact Nat.lt_of_lt_of_le (by decide : 1 < 3) h3_le
  have h4c_mod : 4 ^ c % (3 * d) = 1 := by
    rw [h4c_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1_lt_3d]
  rcases four_pow_three_pow k with ⟨m, hm, hm3⟩
  have h4c_pow : 4 ^ c = (1 + d * m) ^ u := by
    rw [hcu, Nat.pow_mul, hm]
  have hmod_lin : (1 + d * (u * m)) % (3 * d) = 1 := by
    rw [← one_add_mul_pow_mod d m u (three_dvd_three_pow_succ k), ← h4c_pow]
    exact h4c_mod
  have hum_mod : (u * m) % 3 = u % 3 := by
    rw [Nat.mul_mod, hm3, Nat.mul_one, Nat.mod_mod]
  have hum_ne : (u * m) % 3 ≠ 0 := by
    rw [hum_mod]; exact hu3
  have hum_lt : (u * m) % 3 < 3 := Nat.mod_lt (u * m) (by decide : 0 < 3)
  have hdiv : 1 + d * (u * m) = (1 + d * ((u * m) % 3)) + (3 * d) * ((u * m) / 3) := by
    have hdm := Nat.div_add_mod (u * m) 3
    calc 1 + d * (u * m)
        = 1 + d * (3 * ((u * m) / 3) + (u * m) % 3) := by rw [hdm]
      _ = 1 + (d * (3 * ((u * m) / 3)) + d * ((u * m) % 3)) := by rw [Nat.mul_add]
      _ = 1 + (d * ((u * m) % 3) + (3 * d) * ((u * m) / 3)) := by
          rw [Nat.add_comm (d * (3 * ((u * m) / 3))), ← Nat.mul_assoc, Nat.mul_comm d 3]
      _ = (1 + d * ((u * m) % 3)) + (3 * d) * ((u * m) / 3) := by rw [Nat.add_assoc]
  rw [hdiv, Nat.add_mul_mod_self_left] at hmod_lin
  have hr_ge1 : 1 ≤ (u * m) % 3 := Nat.pos_of_ne_zero hum_ne
  have hr_le2 : (u * m) % 3 ≤ 2 := Nat.le_of_lt_succ hum_lt
  have hlow : 1 < 1 + d * ((u * m) % 3) := by
    have hpos : 0 < d * ((u * m) % 3) := Nat.mul_pos hd_pos hr_ge1
    exact Nat.lt_add_of_pos_right hpos
  have hhigh : 1 + d * ((u * m) % 3) < 3 * d := by
    have h2d : d * ((u * m) % 3) ≤ 2 * d := by
      rw [Nat.mul_comm 2 d]
      exact Nat.mul_le_mul_left d hr_le2
    have h1_lt_d : 1 < d := by
      dsimp only [d]
      rw [three_pow_succ_eq_three_mul]
      have h3le : 3 ≤ 3 * 3 ^ k := by
        calc 3 = 3 * 1 := (Nat.mul_one 3).symm
          _ ≤ 3 * 3 ^ k := Nat.mul_le_mul_left 3 (three_pow_pos k)
      exact Nat.lt_of_lt_of_le (by decide : 1 < 3) h3le
    have h3d_split : 3 * d = d + 2 * d := by
      rw [show (3 : Nat) = 1 + 2 by rfl, Nat.add_mul, Nat.one_mul]
    rw [h3d_split]
    exact Nat.add_lt_add_of_lt_of_le h1_lt_d h2d
  rw [Nat.mod_eq_of_lt hhigh] at hmod_lin
  exact Nat.ne_of_gt hlow hmod_lin

/-! ### Part 2: Repunit surjectivity mod `3^q` -/

private theorem not_three_dvd_of_mod_ne_zero {a : Nat} (ha : a % 3 ≠ 0) :
    ∀ k b, 3 ^ k ∣ a * b → 3 ^ k ∣ b := by
  intro k
  induction k with
  | zero =>
    intro b _; simp
  | succ k ih =>
    intro b hdvd
    have h3ab : 3 ∣ a * b := Nat.dvd_trans ⟨3 ^ k, three_pow_succ_eq_three_mul k⟩ hdvd
    have h3b : 3 ∣ b := by
      have hmod : (a * b) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3ab
      rw [Nat.mul_mod] at hmod
      have ha_lt : a % 3 < 3 := Nat.mod_lt a (by decide : 0 < 3)
      have hb_lt : b % 3 < 3 := Nat.mod_lt b (by decide : 0 < 3)
      have hb0 : b % 3 = 0 := by
        cases ha3 : a % 3 with
        | zero => exact False.elim (ha ha3)
        | succ a1 =>
          cases a1 with
          | zero =>
            rw [ha3] at hmod
            cases hb3 : b % 3 with
            | zero => rfl
            | succ b1 =>
              rw [hb3] at hmod hb_lt
              cases b1 with
              | zero => cases hmod
              | succ b2 =>
                cases b2 with
                | zero => cases hmod
                | succ b3 => omega
          | succ a2 =>
            cases a2 with
            | zero =>
              rw [ha3] at hmod
              cases hb3 : b % 3 with
              | zero => rfl
              | succ b1 =>
                rw [hb3] at hmod hb_lt
                cases b1 with
                | zero => cases hmod
                | succ b2 =>
                  cases b2 with
                  | zero => cases hmod
                  | succ b3 => omega
            | succ a3 => omega
      exact Nat.dvd_of_mod_eq_zero hb0
    rcases h3b with ⟨b', hb'⟩
    rw [hb', ← Nat.mul_assoc, Nat.mul_comm a 3, Nat.mul_assoc, three_pow_succ_eq_three_mul] at hdvd
    have hdvd' : 3 ^ k ∣ a * b' := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [Nat.mul_assoc] at hq
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hq
    have hk_b' : 3 ^ k ∣ b' := ih b' hdvd'
    rcases hk_b' with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [hb', ht, three_pow_succ_eq_three_mul, Nat.mul_assoc]

private theorem four_pow_mod_three (v : Nat) : 4 ^ v % 3 = 1 := by
  induction v with
  | zero => rfl
  | succ v ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem repunit_inj_mod_three_pow (c a q v1 v2 : Nat) (hc : c % 3 = 1)
    (hv1a : a ≤ v1) (hv1b : v1 < a + 3 ^ q) (hv2a : a ≤ v2) (hv2b : v2 < a + 3 ^ q)
    (heq : ((4 ^ v1 * c - 1) / 3) % (3 ^ q) = ((4 ^ v2 * c - 1) / 3) % (3 ^ q)) :
    v1 = v2 := by
  have hlt_contra : ∀ u1 u2, a ≤ u1 → u1 < u2 → u2 < a + 3 ^ q →
      ((4 ^ u1 * c - 1) / 3) % (3 ^ q) = ((4 ^ u2 * c - 1) / 3) % (3 ^ q) → False := by
    intro u1 u2 hu1a hlt hu2b hmod
    let x1 := (4 ^ u1 * c - 1) / 3
    let x2 := (4 ^ u2 * c - 1) / 3
    have h4u1c_mod : (4 ^ u1 * c) % 3 = 1 := by
      rw [Nat.mul_mod, four_pow_mod_three, hc]
    have h4u2c_mod : (4 ^ u2 * c) % 3 = 1 := by
      rw [Nat.mul_mod, four_pow_mod_three, hc]
    have hx1_eq : 3 * x1 + 1 = 4 ^ u1 * c := by omega
    have hx2_eq : 3 * x2 + 1 = 4 ^ u2 * c := by omega
    have h4le : 4 ^ u1 ≤ 4 ^ u2 := Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_of_lt hlt)
    have h4cle : 4 ^ u1 * c ≤ 4 ^ u2 * c := Nat.mul_le_mul_right c h4le
    have hxle : x1 ≤ x2 := by omega
    have hdiff_mod : (x2 - x1) % (3 ^ q) = 0 := by
      have hmod' : x1 % (3 ^ q) = x2 % (3 ^ q) := hmod
      have h1 : x1 = (3 ^ q) * (x1 / 3 ^ q) + x1 % (3 ^ q) := (Nat.div_add_mod x1 (3 ^ q)).symm
      have h2 : x2 = (3 ^ q) * (x2 / 3 ^ q) + x2 % (3 ^ q) := (Nat.div_add_mod x2 (3 ^ q)).symm
      have hqle : x1 / 3 ^ q ≤ x2 / 3 ^ q := Nat.div_le_div_right hxle
      have hmul_le : (3 ^ q) * (x1 / 3 ^ q) ≤ (3 ^ q) * (x2 / 3 ^ q) :=
        Nat.mul_le_mul_left (3 ^ q) hqle
      have hdiff : x2 - x1 = (3 ^ q) * (x2 / 3 ^ q - x1 / 3 ^ q) := by
        rw [Nat.mul_sub_left_distrib]
        omega
      rw [hdiff, Nat.mul_mod_right]
    have h3q_dvd : 3 ^ q ∣ x2 - x1 := Nat.dvd_of_mod_eq_zero hdiff_mod
    have h3q1_dvd : 3 ^ (q + 1) ∣ 3 * (x2 - x1) := by
      rcases h3q_dvd with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      rw [three_pow_succ_eq_three_mul, ht, Nat.mul_assoc]
    have h3diff : 3 * (x2 - x1) = (4 ^ u1 * c) * (4 ^ (u2 - u1) - 1) := by
      have hpow_split : 4 ^ u2 = 4 ^ u1 * 4 ^ (u2 - u1) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
      have h4sub : 1 ≤ 4 ^ (u2 - u1) := four_pow_pos (u2 - u1)
      have hmul_sub : (4 ^ u1 * c) * (4 ^ (u2 - u1) - 1) = 4 ^ u2 * c - 4 ^ u1 * c := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one, hpow_split]
        have : 4 ^ u1 * c * 4 ^ (u2 - u1) = 4 ^ u1 * 4 ^ (u2 - u1) * c := by
          rw [Nat.mul_right_comm]
        rw [this]
      rw [hmul_sub]
      omega
    rw [h3diff] at h3q1_dvd
    have hdvd_pow : 3 ^ (q + 1) ∣ 4 ^ (u2 - u1) - 1 :=
      not_three_dvd_of_mod_ne_zero (by omega) (q + 1) (4 ^ (u2 - u1) - 1) h3q1_dvd
    exact three_pow_succ_not_dvd_four_pow_sub_one q (u2 - u1) (by omega) (by omega) hdvd_pow
  rcases Nat.lt_trichotomy v1 v2 with hlt | heqv | hgt
  · exact False.elim (hlt_contra v1 v2 hv1a hlt hv2b heq)
  · exact heqv
  · exact False.elim (hlt_contra v2 v1 hv2a hgt hv1b heq.symm)

private theorem nodup_length_le_bound :
    ∀ N (L : List Nat), L.Nodup → (∀ x ∈ L, x < N) → L.length ≤ N
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, hlt => False.elim (Nat.not_lt_zero x (hlt x (by simp)))
  | N + 1, L, hnd, hlt => by
    by_cases hmem : N ∈ L
    · let L' := L.erase N
      have hnd' : L'.Nodup := hnd.erase N
      have hlt' : ∀ x ∈ L', x < N := by
        intro x hx
        have hxL : x ∈ L := List.mem_of_mem_erase hx
        have hxne : x ≠ N := by
          intro hxeq
          subst hxeq
          exact (List.Nodup.not_mem_erase hnd) hx
        have hxlt : x < N + 1 := hlt x hxL
        omega
      have hlen' : L'.length ≤ N := nodup_length_le_bound N L' hnd' hlt'
      have herase_len : L'.length = L.length - 1 := List.length_erase_of_mem hmem
      have hpos : 0 < L.length := List.length_pos_of_mem hmem
      omega
    · have hlt' : ∀ x ∈ L, x < N := by
        intro x hx
        have hxlt : x < N + 1 := hlt x hx
        have hxne : x ≠ N := fun hxeq => hmem (hxeq ▸ hx)
        omega
      have hlen : L.length ≤ N := nodup_length_le_bound N L hnd hlt'
      omega

private theorem list_nodup_map_on {α β : Type} (f : α → β) (L : List α)
    (hnd : L.Nodup) (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
      have hab : b = a := hinj b (by simp [hb]) a (by simp) hfb
      subst hab
      exact (List.nodup_cons.mp hnd).1 hb
    · apply ih (List.nodup_cons.mp hnd).2
      intro x hx y hy hxy
      exact hinj x (by simp [hx]) y (by simp [hy]) hxy

theorem repunit_hits_all_mod_three_pow (c a q r : Nat) (hc : c % 3 = 1) :
    ∃ v, a ≤ v ∧ v < a + 3 ^ q ∧ ((4 ^ v * c - 1) / 3) % (3 ^ q) = r % (3 ^ q) := by
  let N := 3 ^ q
  have hNpos : 0 < N := three_pow_pos q
  let g : Nat → Nat := fun i => ((4 ^ (a + i) * c - 1) / 3) % N
  let L := (List.range N).map g
  have hLlen : L.length = N := by simp [L]
  have hLnd : L.Nodup := by
    apply list_nodup_map_on g (List.range N) List.nodup_range
    intro i hi j hj hij
    have hi' : i < N := List.mem_range.mp hi
    have hj' : j < N := List.mem_range.mp hj
    have heq := repunit_inj_mod_three_pow c a q (a + i) (a + j) hc
      (Nat.le_add_right a i) (by omega) (Nat.le_add_right a j) (by omega) hij
    omega
  have hLlt : ∀ x ∈ L, x < N := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    exact Nat.mod_lt _ hNpos
  have hr_mem : r % N ∈ L := by
    by_cases hmem : r % N ∈ L
    · exact hmem
    · exfalso
      have hnd2 : (r % N :: L).Nodup := List.nodup_cons.mpr ⟨hmem, hLnd⟩
      have hlt2 : ∀ x ∈ (r % N :: L), x < N := by
        intro x hx
        cases List.mem_cons.mp hx with
        | inl h => rw [h]; exact Nat.mod_lt r hNpos
        | inr h => exact hLlt x h
      have hbound := nodup_length_le_bound N (r % N :: L) hnd2 hlt2
      simp only [List.length_cons, hLlen] at hbound
      omega
  rcases List.mem_map.mp hr_mem with ⟨i, hi, hgi⟩
  have hi' : i < N := List.mem_range.mp hi
  exact ⟨a + i, Nat.le_add_right a i, by omega, hgi⟩

/-! ### Part 3: Periodic fibers and `v2` / `syr` mechanics (zero Classical.choice for core) -/

private theorem iter_add (f : Nat → Nat) (a b n : Nat) :
    iter f (a + b) n = iter f a (iter f b n) := by
  induction a with
  | zero => simp [iter]
  | succ a ih =>
    have hstep : ∀ k m, iter f (k + 1) m = f (iter f k m) := by
      intro k
      induction k with
      | zero => intro m; rfl
      | succ k ihk =>
        intro m
        show iter f (k + 1) (f m) = f (iter f k (f m))
        exact ihk (f m)
    rw [Nat.add_right_comm a 1 b, hstep (a + b) n, ih, ← hstep a (iter f b n)]

private theorem iter_succ_right (f : Nat → Nat) (k n : Nat) :
    iter f (k + 1) n = f (iter f k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    show iter f (k + 1) (f n) = f (iter f k (f n))
    exact ih (f n)

private theorem iter_mul_fixed (f : Nat → Nat) {j x : Nat} (h : iter f j x = x) (m : Nat) :
    iter f (m * j) x = x := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
    rw [Nat.add_mul, Nat.one_mul, iter_add, h]
    exact ih

theorem isPeriodic_eq_of_image_eq (f : Nat → Nat) (x y : Nat)
    (hx : IsPeriodic f x) (hy : IsPeriodic f y) (h : f x = f y) : x = y := by
  rcases hx with ⟨j1, hj1, h1⟩
  rcases hy with ⟨j2, hj2, h2⟩
  have h12 : iter f (j2 * j1) x = x := iter_mul_fixed f h1 j2
  have h21 : iter f (j1 * j2) y = y := iter_mul_fixed f h2 j1
  rw [Nat.mul_comm] at h12
  have hpos : 0 < j1 * j2 := Nat.mul_pos hj1 hj2
  cases hm : j1 * j2 with
  | zero => exact False.elim (Nat.ne_of_gt hpos hm)
  | succ k =>
    rw [hm] at h12 h21
    calc x = iter f (k + 1) x := h12.symm
      _ = iter f k (f x) := rfl
      _ = iter f k (f y) := by rw [h]
      _ = iter f (k + 1) y := rfl
      _ = y := h21

private theorem odd_pos {n : Nat} (h : OddN n) : 0 < n := by
  cases n with
  | zero => exact False.elim (by cases h)
  | succ m => exact Nat.succ_pos m

private theorem v2Aux_eq_of_le :
    ∀ f1 f2 n, 0 < n → n ≤ f1 → n ≤ f2 → v2Aux f1 n = v2Aux f2 n
  | 0, _, n, hpos, h1, _ =>
    False.elim (Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le hpos h1))
  | _ + 1, 0, n, hpos, _, h2 =>
    False.elim (Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le hpos h2))
  | f1 + 1, f2 + 1, n, hpos, h1, h2 => by
    unfold v2Aux
    split
    · rename_i heven
      have hdiv_lt : n / 2 < n := Nat.div_lt_self hpos (by decide : 1 < 2)
      have hdiv_pos : 0 < n / 2 := by
        cases hq : n / 2 with
        | zero =>
          have hdm := Nat.div_add_mod n 2
          rw [hq, heven, Nat.mul_zero, Nat.add_zero] at hdm
          exact False.elim (Nat.ne_of_gt hpos hdm.symm)
        | succ m => exact Nat.succ_pos m
      have hf1 : n / 2 ≤ f1 := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hdiv_lt h1)
      have hf2 : n / 2 ≤ f2 := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hdiv_lt h2)
      rw [v2Aux_eq_of_le f1 f2 (n / 2) hdiv_pos hf1 hf2]
    · rfl

private theorem v2_of_odd {n : Nat} (h : OddN n) : v2 n = 0 := by
  cases n with
  | zero => exact False.elim (by cases h)
  | succ m =>
    unfold v2 v2Aux
    have hne : (m + 1) % 2 ≠ 0 := by
      intro h0
      have h1 : (1 : Nat) = 0 := h.symm.trans h0
      cases h1
    simp [hne]

private theorem v2_two_mul {n : Nat} (hn : 0 < n) : v2 (2 * n) = 1 + v2 n := by
  cases hm : 2 * n with
  | zero =>
    have hpos : 0 < 2 * n := Nat.mul_pos (by decide : 0 < 2) hn
    exact False.elim (Nat.ne_of_gt hpos hm)
  | succ k =>
    show v2Aux (k + 1) (k + 1) = 1 + v2Aux n n
    conv => lhs; unfold v2Aux
    rw [← hm]
    have heven : (2 * n) % 2 = 0 := Nat.mul_mod_right 2 n
    have hdiv : (2 * n) / 2 = n := Nat.mul_div_cancel_left n (by decide : 0 < 2)
    have hle : n ≤ k := by
      have hlt : n < 2 * n := by
        calc n = 1 * n := (Nat.one_mul n).symm
          _ < 2 * n := Nat.mul_lt_mul_of_pos_right (by decide : 1 < 2) hn
      rw [hm] at hlt
      exact Nat.le_of_lt_succ hlt
    simp only [heven, ↓reduceIte, hdiv]
    rw [v2Aux_eq_of_le k n n hn hle (Nat.le_refl n)]

private theorem v2_pow_two_mul (e n : Nat) (hn : 0 < n) : v2 (2 ^ e * n) = e + v2 n := by
  induction e with
  | zero => simp [Nat.pow_zero, Nat.one_mul]
  | succ e ih =>
    have hpos : 0 < 2 ^ e * n := Nat.mul_pos (two_pow_pos e) hn
    have hsplit : 2 ^ (e + 1) * n = 2 * (2 ^ e * n) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc]
    rw [hsplit, v2_two_mul hpos, ih]
    rw [← Nat.add_assoc, Nat.add_comm 1 e]

private theorem syr_eq_of_three_mul_add_one {M e t : Nat} (ht : 0 < t)
    (heq : 3 * M + 1 = 2 ^ e * t) : syr M = t / 2 ^ v2 t := by
  unfold syr
  rw [heq, v2_pow_two_mul e t ht, Nat.pow_add]
  exact Nat.mul_div_mul_left t (2 ^ v2 t) (two_pow_pos e)

/-! ### Part 4: Non-periodic seed mod `3^q` -/

theorem exists_nonperiodic_seed_mod_three_pow (t a q r : Nat)
    (ht : 0 < t) (h3 : t % 3 ≠ 0) (ha : 1 ≤ a) :
    ∃ M e, OddN M ∧ 0 < M ∧ ¬ IsPeriodic syr M ∧
      3 * M + 1 = 2 ^ e * t ∧ 2 ^ (2 * a) * t ≤ 3 * M + 1 ∧
      M % (3 ^ q) = r % (3 ^ q) := by
  let e0 := if t % 3 = 1 then 0 else 1
  let c := 2 ^ e0 * t
  have hc : c % 3 = 1 := by
    dsimp only [c, e0]
    split <;> omega
  rcases repunit_hits_all_mod_three_pow c a q r hc with ⟨v1, hv1a, hv1b, hv1r⟩
  rcases repunit_hits_all_mod_three_pow c (a + 3 ^ q) q r hc with ⟨v2, hv2a, hv2b, hv2r⟩
  let M1 := (4 ^ v1 * c - 1) / 3
  let M2 := (4 ^ v2 * c - 1) / 3
  let e1 := 2 * v1 + e0
  let e2 := 2 * v2 + e0
  have hmk : ∀ v, a ≤ v →
      let M := (4 ^ v * c - 1) / 3
      let e := 2 * v + e0
      OddN M ∧ 0 < M ∧ 3 * M + 1 = 2 ^ e * t ∧ 2 ^ (2 * a) * t ≤ 3 * M + 1 := by
    intro v hva
    have h4pow : 4 ^ v = 2 ^ (2 * v) := by
      rw [Nat.pow_mul]
    have h4c : 4 ^ v * c = 2 ^ (2 * v + e0) * t := by
      dsimp only [c]
      rw [h4pow, ← Nat.mul_assoc, ← Nat.pow_add]
    have h4c_mod : (4 ^ v * c) % 3 = 1 := by
      rw [Nat.mul_mod, four_pow_mod_three, hc]
    have h3M : 3 * ((4 ^ v * c - 1) / 3) + 1 = 2 ^ (2 * v + e0) * t := by
      rw [← h4c]; omega
    have h2e_even : 2 ^ (2 * v + e0) % 2 = 0 := by
      have hge1 : 1 ≤ 2 * v + e0 := by omega
      have hsplit : 2 ^ (2 * v + e0) = 2 * 2 ^ (2 * v + e0 - 1) := by
        conv => lhs; rw [show 2 * v + e0 = (2 * v + e0 - 1) + 1 by omega]
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hsplit, Nat.mul_mod_right]
    have hprod_even : (2 ^ (2 * v + e0) * t) % 2 = 0 := by
      rw [Nat.mul_mod, h2e_even, Nat.zero_mul]
    have hodd : OddN ((4 ^ v * c - 1) / 3) := by
      unfold OddN; omega
    have hpos : 0 < (4 ^ v * c - 1) / 3 := odd_pos hodd
    have hge_pow : 2 ^ (2 * a) ≤ 2 ^ (2 * v + e0) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hge : 2 ^ (2 * a) * t ≤ 3 * ((4 ^ v * c - 1) / 3) + 1 := by
      rw [h3M]; exact Nat.mul_le_mul_right t hge_pow
    exact ⟨hodd, hpos, h3M, hge⟩
  have hm1 := hmk v1 hv1a
  have hm2 := hmk v2 (by omega)
  have hM1_ne_M2 : M1 ≠ M2 := by
    intro heq
    have hvlt : v1 < v2 := by omega
    have h4lt : 4 ^ v1 < 4 ^ v2 := Nat.pow_lt_pow_right (by decide : 1 < 4) hvlt
    have hc_pos : 0 < c := by omega
    have hclt : 4 ^ v1 * c < 4 ^ v2 * c := Nat.mul_lt_mul_of_pos_right h4lt hc_pos
    have h3M1 : 3 * M1 + 1 = 4 ^ v1 * c := by
      have h4pow : 4 ^ v1 = 2 ^ (2 * v1) := by rw [Nat.pow_mul]
      have h4c : 4 ^ v1 * c = 2 ^ (2 * v1 + e0) * t := by
        dsimp only [c]; rw [h4pow, ← Nat.mul_assoc, ← Nat.pow_add]
      rw [h4c]; exact hm1.2.2.1
    have h3M2 : 3 * M2 + 1 = 4 ^ v2 * c := by
      have h4pow : 4 ^ v2 = 2 ^ (2 * v2) := by rw [Nat.pow_mul]
      have h4c : 4 ^ v2 * c = 2 ^ (2 * v2 + e0) * t := by
        dsimp only [c]; rw [h4pow, ← Nat.mul_assoc, ← Nat.pow_add]
      rw [h4c]; exact hm2.2.2.1
    rw [heq] at h3M1
    omega
  have hsyr_eq : syr M1 = syr M2 := by
    rw [syr_eq_of_three_mul_add_one ht hm1.2.2.1, syr_eq_of_three_mul_add_one ht hm2.2.2.1]
  by_cases hp1 : IsPeriodic syr M1
  · have hnp2 : ¬ IsPeriodic syr M2 := fun hp2 =>
      hM1_ne_M2 (isPeriodic_eq_of_image_eq syr M1 M2 hp1 hp2 hsyr_eq)
    exact ⟨M2, e2, hm2.1, hm2.2.1, hnp2, hm2.2.2.1, hm2.2.2.2, hv2r⟩
  · exact ⟨M1, e1, hm1.1, hm1.2.1, hp1, hm1.2.2.1, hm1.2.2.2, hv1r⟩

/-! ### Part 5 & 6: Inverse-Syracuse tree injectivity (zero Classical.choice) -/

private theorem invStepRel_syr_and_val {a R u : Nat} (hR : 0 < R) (hodd : OddN R)
    (hstep : invStepRel a R u) : syr u = R ∧ v2 (3 * u + 1) = a := by
  rcases hstep with ⟨_, _, heq⟩
  have hv2 : v2 (3 * u + 1) = a := by
    rw [heq, v2_pow_two_mul a R hR, v2_of_odd hodd, Nat.add_zero]
  have hsyr : syr u = R := by
    unfold syr
    rw [hv2, heq]
    exact Nat.mul_div_cancel_left R (two_pow_pos a)
  exact ⟨hsyr, hv2⟩

private theorem admissible_iter_syr :
    ∀ w R x, 0 < R → OddN R → AdmissibleFrom R w x → iter syr w.length x = R
  | [], R, x, _, _, h => by
    simp only [AdmissibleFrom] at h
    exact h.symm
  | a :: w, R, x, hR, hodd, h => by
    rcases h with ⟨u, hstep, hadm⟩
    have hu_odd : OddN u := hstep.2.1
    have hu_pos : 0 < u := odd_pos hu_odd
    have hih : iter syr w.length x = u := admissible_iter_syr w u x hu_pos hu_odd hadm
    have hsyr : syr u = R := (invStepRel_syr_and_val hR hodd hstep).1
    show iter syr (w.length + 1) x = R
    rw [iter_succ_right, hih, hsyr]

private theorem admissible_eq_of_length_eq (u v : List Nat) (R x : Nat)
    (hR : 0 < R) (hodd : OddN R) (hlen : u.length = v.length)
    (hu : AdmissibleFrom R u x) (hv : AdmissibleFrom R v x) : u = v := by
  induction u generalizing v R with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => cases hlen
  | cons a u ih =>
    cases v with
    | nil => cases hlen
    | cons b v =>
      have hlen' : u.length = v.length := Nat.succ.inj hlen
      rcases hu with ⟨y1, hstep1, hadm1⟩
      rcases hv with ⟨y2, hstep2, hadm2⟩
      have hy1_odd : OddN y1 := hstep1.2.1
      have hy2_odd : OddN y2 := hstep2.2.1
      have hy1_pos : 0 < y1 := odd_pos hy1_odd
      have hy2_pos : 0 < y2 := odd_pos hy2_odd
      have hy1_eq : iter syr u.length x = y1 := admissible_iter_syr u y1 x hy1_pos hy1_odd hadm1
      have hy2_eq : iter syr v.length x = y2 := admissible_iter_syr v y2 x hy2_pos hy2_odd hadm2
      have hy : y1 = y2 := by
        rw [← hy1_eq, hlen', hy2_eq]
      subst hy
      have ha : v2 (3 * y1 + 1) = a := (invStepRel_syr_and_val hR hodd hstep1).2
      have hb : v2 (3 * y1 + 1) = b := (invStepRel_syr_and_val hR hodd hstep2).2
      have hab : a = b := ha.symm.trans hb
      have huv : u = v := ih v y1 hy1_pos hy1_odd hlen' hadm1 hadm2
      rw [hab, huv]

theorem distinct_admissible_words_distinct_sources (R x : Nat) (u v : List Nat)
    (hR : 0 < R) (hodd : OddN R) (hper : ¬ IsPeriodic syr R)
    (hu : AdmissibleFrom R u x) (hv : AdmissibleFrom R v x) : u = v := by
  have huR : iter syr u.length x = R := admissible_iter_syr u R x hR hodd hu
  have hvR : iter syr v.length x = R := admissible_iter_syr v R x hR hodd hv
  have hlen : u.length = v.length := by
    rcases Nat.lt_trichotomy u.length v.length with hlt | heq | hgt
    · exfalso
      apply hper
      refine ⟨v.length - u.length, Nat.sub_pos_of_lt hlt, ?_⟩
      have hadd : (v.length - u.length) + u.length = v.length := Nat.sub_add_cancel (Nat.le_of_lt hlt)
      calc iter syr (v.length - u.length) R
          = iter syr (v.length - u.length) (iter syr u.length x) := by rw [huR]
        _ = iter syr ((v.length - u.length) + u.length) x := (iter_add syr _ _ _).symm
        _ = iter syr v.length x := by rw [hadd]
        _ = R := hvR
    · exact heq
    · exfalso
      apply hper
      refine ⟨u.length - v.length, Nat.sub_pos_of_lt hgt, ?_⟩
      have hadd : (u.length - v.length) + v.length = u.length := Nat.sub_add_cancel (Nat.le_of_lt hgt)
      calc iter syr (u.length - v.length) R
          = iter syr (u.length - v.length) (iter syr v.length x) := by rw [hvR]
        _ = iter syr ((u.length - v.length) + v.length) x := (iter_add syr _ _ _).symm
        _ = iter syr u.length x := by rw [hadd]
        _ = R := huR
  exact admissible_eq_of_length_eq u v R x hR hodd hlen hu hv

theorem admissible_distinct_words_distinct_endpoints (R x y : Nat) (u v : List Nat)
    (hR : 0 < R) (hodd : OddN R) (hper : ¬ IsPeriodic syr R)
    (hu : AdmissibleFrom R u x) (hv : AdmissibleFrom R v y) (huv : u ≠ v) : x ≠ y :=
  fun hxy => huv (distinct_admissible_words_distinct_sources R x u v hR hodd hper hu (hxy ▸ hv))

/-! ### Part 7: Exact integer source charge bound -/

private theorem admissible_weight_le (w : List Nat) (R x : Nat)
    (h : AdmissibleFrom R w x) : 3 ^ w.length * x ≤ 2 ^ valSum w * R := by
  induction w generalizing R with
  | nil =>
    simp only [AdmissibleFrom] at h
    rw [h]
    simp [valSum]
  | cons a w ih =>
    rcases h with ⟨u, hstep, hadm⟩
    have hih : 3 ^ w.length * x ≤ 2 ^ valSum w * u := ih u hadm
    have h3u : 3 * u ≤ 2 ^ a * R := by
      have heq := hstep.2.2
      omega
    calc 3 ^ (a :: w).length * x
        = 3 * (3 ^ w.length * x) := by
          simp only [List.length_cons, Nat.pow_succ]
          rw [Nat.mul_comm (3 ^ w.length) 3, Nat.mul_assoc]
      _ ≤ 3 * (2 ^ valSum w * u) := Nat.mul_le_mul_left 3 hih
      _ = 2 ^ valSum w * (3 * u) := by rw [Nat.mul_left_comm]
      _ ≤ 2 ^ valSum w * (2 ^ a * R) := Nat.mul_le_mul_left _ h3u
      _ = 2 ^ valSum (a :: w) * R := by
          simp only [valSum, Nat.pow_add]
          rw [Nat.mul_comm (2 ^ a) (2 ^ valSum w), Nat.mul_assoc]

theorem exact_source_charge_bound (R X E : Nat) (W : List (List Nat))
    (hW : ∀ w ∈ W, valSum w ≤ E ∧ ∃ x, X ≤ x ∧ AdmissibleFrom R w x) :
    X * sumNat (W.map (fun w => 3 ^ w.length * 2 ^ (E - valSum w))) ≤ R * 2 ^ E * W.length := by
  induction W with
  | nil =>
    simp [sumNat]
  | cons w ws ih =>
    have hw := hW w (by simp)
    rcases hw with ⟨hval, x, hXx, hadm⟩
    have hws : ∀ u ∈ ws, valSum u ≤ E ∧ ∃ y, X ≤ y ∧ AdmissibleFrom R u y :=
      fun u hu => hW u (by simp [hu])
    have htail := ih hws
    have hwt : 3 ^ w.length * x ≤ 2 ^ valSum w * R := admissible_weight_le w R x hadm
    have hhead : X * (3 ^ w.length * 2 ^ (E - valSum w)) ≤ R * 2 ^ E := by
      calc X * (3 ^ w.length * 2 ^ (E - valSum w))
          ≤ x * (3 ^ w.length * 2 ^ (E - valSum w)) := Nat.mul_le_mul_right _ hXx
        _ = (3 ^ w.length * x) * 2 ^ (E - valSum w) := by
            rw [Nat.mul_comm x (3 ^ w.length * _), Nat.mul_assoc,
                Nat.mul_comm (2 ^ (E - valSum w)) x, ← Nat.mul_assoc]
        _ ≤ (2 ^ valSum w * R) * 2 ^ (E - valSum w) := Nat.mul_le_mul_right _ hwt
        _ = R * (2 ^ valSum w * 2 ^ (E - valSum w)) := by
            rw [Nat.mul_comm (2 ^ valSum w) R, Nat.mul_assoc]
        _ = R * 2 ^ E := by
            rw [← Nat.pow_add, Nat.add_sub_of_le hval]
    simp only [List.map_cons, sumNat, List.length_cons]
    rw [Nat.mul_add]
    calc X * (3 ^ w.length * 2 ^ (E - valSum w)) +
            X * sumNat (ws.map (fun w => 3 ^ w.length * 2 ^ (E - valSum w)))
        ≤ R * 2 ^ E + R * 2 ^ E * ws.length := Nat.add_le_add hhead htail
      _ = R * 2 ^ E * (ws.length + 1) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]

/-! ### Part 8 & 9: Density-1-implies-Collatz bridge -/

theorem posLowerDensity_not_zeroDensity (S E : Nat → Prop)
    (hS : PosLowerDensity S) (hsub : ∀ n, S n → E n) : ¬ ZeroDensity E := by
  intro hZ
  rcases hS with ⟨c, N1, hc, h1⟩
  rcases hZ c hc with ⟨N2, h2⟩
  let N := max N1 N2
  rcases h1 N (Nat.le_max_left N1 N2) with ⟨L, hnd, hmem, hge⟩
  have hmemE : ∀ x ∈ L, x < N ∧ E x := fun x hx =>
    let ⟨hlt, hs⟩ := hmem x hx
    ⟨hlt, hsub x hs⟩
  have hlt := h2 N (Nat.le_max_right N1 N2) L hnd hmemE
  exact Nat.not_lt_of_ge hge hlt

private theorem collatz_pos {n : Nat} (hn : 0 < n) : 0 < collatz n := by
  unfold collatz
  split <;> omega

private theorem iter_collatz_pos : ∀ k n, 0 < n → 0 < iter collatz k n
  | 0, _, hn => hn
  | k + 1, n, hn => iter_collatz_pos k (collatz n) (collatz_pos hn)

private theorem iter_collatz_zero : ∀ k, iter collatz k 0 = 0
  | 0 => rfl
  | k + 1 => by
    show iter collatz k (collatz 0) = 0
    have h0 : collatz 0 = 0 := rfl
    rw [h0]
    exact iter_collatz_zero k

private theorem iter_collatz_one_reaches_one : ∀ k, Reaches collatz 1 (iter collatz k 1)
  | 0 => ⟨0, rfl⟩
  | k + 1 => by
    have hmem : ∀ m, iter collatz m 1 ∈ ([1, 4, 2] : List Nat) := by
      intro m
      induction m with
      | zero => simp [iter]
      | succ m ih =>
        rw [iter_succ_right]
        have hstep : ∀ x ∈ ([1, 4, 2] : List Nat), collatz x ∈ ([1, 4, 2] : List Nat) := by decide
        exact hstep _ ih
    have hk := hmem (k + 1)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with h1 | h4 | h2
    · rw [h1]; exact ⟨0, rfl⟩
    · rw [h4]; exact ⟨2, by decide⟩
    · rw [h2]; exact ⟨1, by decide⟩

private theorem reaches_trans {f : Nat → Nat} {a b c : Nat}
    (h1 : Reaches f b a) (h2 : Reaches f c b) : Reaches f c a := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  exact ⟨k2 + k1, by rw [iter_add, hk1, hk2]⟩

private theorem exists_collatz_target_not_three_dvd (fuel x : Nat)
    (hle : x ≤ fuel) (hpos : 0 < x) : ∃ t, 0 < t ∧ t % 3 ≠ 0 ∧ Reaches collatz t x := by
  induction fuel generalizing x with
  | zero => exact False.elim (by omega)
  | succ fuel ih =>
    by_cases heven : x % 2 = 0
    · have hx2_pos : 0 < x / 2 := by omega
      have hx2_le : x / 2 ≤ fuel := by omega
      rcases ih (x / 2) hx2_le hx2_pos with ⟨t, ht0, ht3, hreach⟩
      have hstep : collatz x = x / 2 := by unfold collatz; simp [heven]
      exact ⟨t, ht0, ht3, reaches_trans ⟨1, hstep⟩ hreach⟩
    · have hstep : collatz x = 3 * x + 1 := by unfold collatz; simp [heven]
      exact ⟨3 * x + 1, by omega, by omega, ⟨1, hstep⟩⟩

theorem density1_below_M_implies_collatz (M : Nat)
    (hPosCone : ∀ t, 0 < t → t % 3 ≠ 0 → PosLowerDensity (fun n => Reaches collatz t n))
    (hBelow : ∀ y, 0 < y → y < M → Reaches collatz 1 y)
    (hDens1 : ZeroDensity (fun n => 0 < n ∧ ¬ ReachesBelow collatz M n)) :
    ∀ x, 0 < x → Reaches collatz 1 x := by
  intro x hx
  apply Classical.byContradiction
  intro hnot
  rcases exists_collatz_target_not_three_dvd x x (Nat.le_refl x) hx with ⟨t, ht0, ht3, hxt⟩
  have ht_not1 : ¬ Reaches collatz 1 t := fun ht1 => hnot (reaches_trans hxt ht1)
  have hsub : ∀ n, Reaches collatz t n → 0 < n ∧ ¬ ReachesBelow collatz M n := by
    intro n ⟨k1, hk1⟩
    have hn_pos : 0 < n := by
      cases n with
      | zero =>
        rw [iter_collatz_zero] at hk1
        omega
      | succ m => exact Nat.succ_pos m
    refine ⟨hn_pos, ?_⟩
    intro ⟨k2, hk2⟩
    have hy_pos : 0 < iter collatz k2 n := iter_collatz_pos k2 n hn_pos
    have hy1 : Reaches collatz 1 (iter collatz k2 n) := hBelow _ hy_pos hk2
    have hn1 : Reaches collatz 1 n := reaches_trans ⟨k2, rfl⟩ hy1
    rcases hn1 with ⟨k3, hk3⟩
    by_cases hle : k1 ≤ k3
    · apply ht_not1
      refine ⟨k3 - k1, ?_⟩
      rw [← hk1, ← iter_add, Nat.sub_add_cancel hle, hk3]
    · have hlt : k3 < k1 := Nat.lt_of_not_ge hle
      have ht_from1 : iter collatz (k1 - k3) 1 = t := by
        rw [← hk3, ← iter_add, Nat.sub_add_cancel (Nat.le_of_lt hlt), hk1]
      rw [← ht_from1] at ht_not1
      exact ht_not1 (iter_collatz_one_reaches_one (k1 - k3))
  exact posLowerDensity_not_zeroDensity _ _ (hPosCone t ht0 ht3) hsub hDens1

/-! ### Part 10 & 11: Exact `3n - 1` three-basin disjointness obstruction -/

private def cycM1 : List Nat := [1, 2]
private def cycM5 : List Nat := [5, 14, 7, 20, 10]
private def cycM17 : List Nat :=
  [17, 50, 25, 74, 37, 110, 55, 164, 82, 41, 122, 61, 182, 91, 272, 136, 68, 34]

private theorem iter_mem_of_closed (f : Nat → Nat) (C : List Nat)
    (hclosed : ∀ x ∈ C, f x ∈ C) : ∀ k x, x ∈ C → iter f k x ∈ C
  | 0, _, hx => hx
  | k + 1, x, hx => iter_mem_of_closed f C hclosed k (f x) (hclosed x hx)

private theorem basins_disjoint_of_closed (f : Nat → Nat) (C1 C2 : List Nat) (a b : Nat)
    (h1 : ∀ x ∈ C1, f x ∈ C1) (h2 : ∀ x ∈ C2, f x ∈ C2)
    (ha : a ∈ C1) (hb : b ∈ C2) (hdisj : ∀ x ∈ C1, x ∉ C2) :
    ∀ n, Reaches f a n → ¬ Reaches f b n := by
  intro n ⟨k1, hk1⟩ ⟨k2, hk2⟩
  by_cases hle : k1 ≤ k2
  · have hb_in1 : b ∈ C1 := by
      have hsub : iter f (k2 - k1) a = b := by
        rw [← hk1, ← iter_add, Nat.sub_add_cancel hle, hk2]
      rw [← hsub]
      exact iter_mem_of_closed f C1 h1 (k2 - k1) a ha
    exact hdisj b hb_in1 hb
  · have hlt : k2 < k1 := Nat.lt_of_not_ge hle
    have ha_in2 : a ∈ C2 := by
      have hsub : iter f (k1 - k2) b = a := by
        rw [← hk2, ← iter_add, Nat.sub_add_cancel (Nat.le_of_lt hlt), hk1]
      rw [← hsub]
      exact iter_mem_of_closed f C2 h2 (k1 - k2) b hb
    exact hdisj a ha ha_in2

private theorem closed_cycM1 : ∀ x ∈ cycM1, collatzMinus x ∈ cycM1 := by decide
private theorem closed_cycM5 : ∀ x ∈ cycM5, collatzMinus x ∈ cycM5 := by decide
private theorem closed_cycM17 : ∀ x ∈ cycM17, collatzMinus x ∈ cycM17 := by decide
private theorem disj_1_5 : ∀ x ∈ cycM1, x ∉ cycM5 := by decide
private theorem disj_1_17 : ∀ x ∈ cycM1, x ∉ cycM17 := by decide
private theorem disj_5_17 : ∀ x ∈ cycM5, x ∉ cycM17 := by decide

theorem collatzMinus_three_basins_disjoint (n : Nat) :
    (Reaches collatzMinus 1 n → ¬ Reaches collatzMinus 5 n ∧ ¬ Reaches collatzMinus 17 n) ∧
    (Reaches collatzMinus 5 n → ¬ Reaches collatzMinus 17 n) := by
  refine ⟨fun h1 => ⟨?_, ?_⟩, ?_⟩
  · exact basins_disjoint_of_closed collatzMinus cycM1 cycM5 1 5
      closed_cycM1 closed_cycM5 (by decide) (by decide) disj_1_5 n h1
  · exact basins_disjoint_of_closed collatzMinus cycM1 cycM17 1 17
      closed_cycM1 closed_cycM17 (by decide) (by decide) disj_1_17 n h1
  · exact basins_disjoint_of_closed collatzMinus cycM5 cycM17 5 17
      closed_cycM5 closed_cycM17 (by decide) (by decide) disj_5_17 n

private theorem iter_collatzMinus_zero (k : Nat) : iter collatzMinus k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show iter collatzMinus k (collatzMinus 0) = 0
    have h0 : collatzMinus 0 = 0 := rfl
    rw [h0]
    exact ih

theorem collatzMinus_not_density1_reaches_one
    (hPosConeMinus : ∀ t, 0 < t → t % 3 ≠ 0 → PosLowerDensity (fun n => Reaches collatzMinus t n)) :
    ¬ ZeroDensity (fun n => 0 < n ∧ ¬ Reaches collatzMinus 1 n) := by
  have h5pos : PosLowerDensity (fun n => Reaches collatzMinus 5 n) :=
    hPosConeMinus 5 (by decide) (by decide)
  apply posLowerDensity_not_zeroDensity _ _ h5pos
  intro n hn5
  have hn_pos : 0 < n := by
    cases n with
    | zero =>
      rcases hn5 with ⟨k, hk⟩
      rw [iter_collatzMinus_zero] at hk
      cases hk
    | succ m => exact Nat.succ_pos m
  have hn_not1 : ¬ Reaches collatzMinus 1 n := fun hn1 =>
    (collatzMinus_three_basins_disjoint n).1 hn1 |>.1 hn5
  exact ⟨hn_pos, hn_not1⟩

end CollatzDensity1Bridge
