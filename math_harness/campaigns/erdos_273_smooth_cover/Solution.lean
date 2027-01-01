import Init

namespace Erdos273Smooth

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def IsSevenSmooth (n : Nat) : Prop :=
  ∃ a b c d, n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d

def InEven7Box (A B C D n : Nat) : Prop :=
  ∃ a b c d, 1 ≤ a ∧ a < A ∧ b < B ∧ c < C ∧ d < D ∧
    n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d

def IsErdos273Modulus (m : Nat) : Prop :=
  4 ≤ m ∧ IsPrime (m + 1)

def IsCoveringSystem (S : List (Nat × Nat)) : Prop :=
  (∀ p ∈ S, 0 < p.2) ∧
  (S.map Prod.snd).Nodup ∧
  ∀ n : Nat, ∃ p ∈ S, n % p.2 = p.1 % p.2

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

def coveredBy (Core : List (Nat × Nat)) (n : Nat) : Bool :=
  Core.any (fun p => decide (n % p.2 = p.1 % p.2))

def uncovList (Core : List (Nat × Nat)) (Lh par : Nat) : List Nat :=
  (List.range Lh).filter (fun x => !coveredBy Core (2 * x + par))

def maxHit (E : List Nat) (gh : Nat) : Nat :=
  (List.range gh).foldl
    (fun best r => Nat.max best (E.filter (fun x => x % gh == r)).length) 0

def mxVal (E : List Nat) (g : Nat) : Nat :=
  (g / 2) * maxHit E (g / 2)

/-! ## Section 1: Elementary `sumNat`, `List`, and arithmetic helpers -/

private theorem sumNat_append (xs ys : List Nat) :
    sumNat (xs ++ ys) = sumNat xs + sumNat ys := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih => simp [sumNat, ih, Nat.add_assoc]

private theorem sumNat_map_mul_left (c : Nat) (f : α → Nat) (xs : List α) :
    sumNat (xs.map (fun x => c * f x)) = c * sumNat (xs.map f) := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih => simp [sumNat, ih, Nat.mul_add]

private theorem sumNat_map_mul_right (c : Nat) (f : α → Nat) (xs : List α) :
    sumNat (xs.map (fun x => f x * c)) = sumNat (xs.map f) * c := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih => simp [sumNat, ih, Nat.add_mul]

private theorem sumNat_map_const (c : Nat) (xs : List α) :
    sumNat (xs.map (fun _ => c)) = c * xs.length := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp [sumNat, ih]
    rw [Nat.mul_succ, Nat.add_comm]

private theorem sumNat_map_add (f g : α → Nat) (xs : List α) :
    sumNat (xs.map (fun x => f x + g x)) = sumNat (xs.map f) + sumNat (xs.map g) := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp [sumNat, ih]
    omega

private theorem sumNat_map_le (f g : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    sumNat (xs.map f) ≤ sumNat (xs.map g) := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp [sumNat]
    have hx : f x ≤ g x := h x (List.mem_cons_self ..)
    have hxs : sumNat (xs.map f) ≤ sumNat (xs.map g) :=
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

private theorem sumNat_map_eq (f g : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) :
    sumNat (xs.map f) = sumNat (xs.map g) := by
  have h1 := sumNat_map_le f g xs (fun x hx => Nat.le_of_eq (h x hx))
  have h2 := sumNat_map_le g f xs (fun x hx => Nat.le_of_eq (h x hx).symm)
  omega

private theorem sumNat_map_swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    sumNat (xs.map (fun x => sumNat (ys.map (fun y => f x y)))) =
    sumNat (ys.map (fun y => sumNat (xs.map (fun x => f x y)))) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, sumNat]
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [List.map_cons, sumNat, ← ih, Nat.zero_add]
  | cons x xs ih =>
    simp only [List.map_cons, sumNat]
    rw [ih, ← sumNat_map_add]

private theorem sumNat_flatMap (f : α → List β) (g : β → Nat) (xs : List α) :
    sumNat ((xs.flatMap f).map g) = sumNat (xs.map (fun x => sumNat ((f x).map g))) := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp [List.flatMap_cons, List.map_append, sumNat_append, sumNat, ih]

private theorem sumNat_filter_ite (xs : List α) (P : α → Bool) (c : Nat) :
    sumNat (xs.map (fun x => if P x then c else 0)) = c * (xs.filter P).length := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih =>
    cases hP : P x with
    | true =>
      simp [sumNat, hP, ih]
      rw [Nat.mul_succ, Nat.add_comm]
    | false =>
      simp [sumNat, hP, ih]

private theorem sumNat_filterMap_ite (xs : List (Nat × Nat)) (P : Nat × Nat → Bool) (h : Nat → Nat) :
    sumNat ((xs.filterMap (fun p => if P p then some p.1 else none)).map h) =
    sumNat (xs.map (fun p => if P p then h p.1 else 0)) := by
  induction xs with
  | nil => simp [sumNat]
  | cons p xs ih =>
    cases hP : P p with
    | true => simp [hP, sumNat, ih]
    | false => simp [hP, sumNat, ih]

private theorem list_mem_split {α : Type} :
    ∀ {U : List α} {x : α}, x ∈ U → ∃ U1 U2, U = U1 ++ x :: U2
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    cases h with
    | head => exact ⟨[], ys, rfl⟩
    | tail _ hmem =>
      obtain ⟨U1, U2, hU⟩ := list_mem_split hmem
      exact ⟨y :: U1, U2, by simp [hU]⟩

private theorem sumNat_map_le_of_nodup_subset {α : Type} (f : α → Nat) :
    ∀ {T U : List α}, T.Nodup → (∀ x ∈ T, x ∈ U) → sumNat (T.map f) ≤ sumNat (U.map f)
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, U, hnd, hsub => by
    have hxU : x ∈ U := hsub x (List.mem_cons_self ..)
    obtain ⟨U1, U2, hU⟩ := list_mem_split hxU
    have hx_not : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hsub' : ∀ y ∈ xs, y ∈ U1 ++ U2 := by
      intro y hy
      have hyU : y ∈ U := hsub y (List.mem_cons_of_mem _ hy)
      rw [hU] at hyU
      cases List.mem_append.mp hyU with
      | inl h1 => exact List.mem_append.mpr (Or.inl h1)
      | inr h2 =>
        cases h2 with
        | head => exact False.elim (hx_not hy)
        | tail _ h3 => exact List.mem_append.mpr (Or.inr h3)
    have ih := sumNat_map_le_of_nodup_subset f hnd_xs hsub'
    rw [hU]
    simp [List.map_append, sumNat_append, sumNat] at ih ⊢
    omega

private theorem le_sumNat_map_of_mem {α : Type} (f : α → Nat) {xs : List α} {x : α} (hx : x ∈ xs) :
    f x ≤ sumNat (xs.map f) := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp [sumNat]
    cases hx with
    | head => omega
    | tail _ h =>
      have := ih h
      omega

private theorem range_add (a b : Nat) :
    List.range (a + b) = List.range a ++ (List.range b).map (fun i => a + i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, List.range_succ, List.range_succ, List.map_append, List.map_singleton,
        ← List.append_assoc, ih]

private theorem sumNat_range_mul (Q L : Nat) (f : Nat → Nat) :
    sumNat ((List.range (Q * L)).map f) =
    sumNat ((List.range Q).map (fun q => sumNat ((List.range L).map (fun r => f (q * L + r))))) := by
  induction Q with
  | zero => simp [sumNat]
  | succ Q ih =>
    rw [Nat.succ_mul, range_add, List.map_append, sumNat_append, ih, List.range_succ,
        List.map_append, List.map_singleton, sumNat_append]
    simp [sumNat, List.map_map, Function.comp_def]

private theorem sumNat_range_two_mul (Lh : Nat) (f : Nat → Nat) :
    sumNat ((List.range (2 * Lh)).map f) =
    sumNat ((List.range Lh).map (fun x => f (2 * x))) +
    sumNat ((List.range Lh).map (fun x => f (2 * x + 1))) := by
  induction Lh with
  | zero => simp [sumNat]
  | succ Lh ih =>
    have h2 : 2 * (Lh + 1) = (2 * Lh + 1) + 1 := by omega
    rw [h2, List.range_succ, List.range_succ, List.map_append, List.map_append,
        sumNat_append, sumNat_append, ih]
    rw [List.range_succ, List.map_append, List.map_append, sumNat_append, sumNat_append]
    simp [sumNat]
    omega

private theorem length_filter_le_one_of_unique (xs : List Nat) (P : Nat → Bool)
    (hnd : xs.Nodup)
    (huniq : ∀ a ∈ xs, ∀ b ∈ xs, P a = true → P b = true → a = b) :
    (xs.filter P).length ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx_not : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
    cases hPx : P x with
    | false =>
      simp [hPx]
      exact ih hnd_xs (fun a ha b hb =>
        huniq a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
    | true =>
      have hzero : xs.filter P = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        intro hPy
        have hxy : x = y :=
          huniq x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy) hPx hPy
        exact hx_not (hxy ▸ hy)
      simp [hPx, hzero]

private theorem nodup_map_add (a : Nat) (xs : List Nat) (hnd : xs.Nodup) :
    (xs.map (fun r => a + r)).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hnd' : xs.Nodup := (List.nodup_cons.mp hnd).2
    refine List.nodup_cons.mpr ⟨?_, ih hnd'⟩
    intro hmem
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
    dsimp only at heq
    have : y = x := by omega
    exact hx (this ▸ hy)

private theorem length_filter_spaced_le (M K : Nat) (P : Nat → Bool)
    (hKM : K ∣ M)
    (hsp : ∀ a b, a < M → b < M → P a = true → P b = true → a < b → K ∣ (b - a)) :
    ((List.range M).filter P).length ≤ M / K := by
  have hMQ : M = (M / K) * K := by
    have := Nat.mul_div_cancel' hKM
    rw [Nat.mul_comm] at this
    exact this.symm
  have hlen : ((List.range M).filter P).length =
      sumNat ((List.range M).map (fun n => if P n then 1 else 0)) := by
    rw [sumNat_filter_ite, Nat.one_mul]
  rw [hlen]
  conv => lhs; rw [hMQ]
  rw [sumNat_range_mul]
  have hbound :
      sumNat ((List.range (M / K)).map (fun q =>
        sumNat ((List.range K).map (fun r => if P (q * K + r) then 1 else 0)))) ≤
      sumNat ((List.range (M / K)).map (fun _ => 1)) := by
    apply sumNat_map_le
    intro q hq
    have hq_lt : q < M / K := List.mem_range.mp hq
    have hrew : sumNat ((List.range K).map (fun r => if P (q * K + r) then 1 else 0)) =
        (((List.range K).map (fun r => q * K + r)).filter P).length := by
      rw [← Nat.one_mul (((List.range K).map (fun r => q * K + r)).filter P).length,
          ← sumNat_filter_ite, List.map_map]
      rfl
    rw [hrew]
    apply length_filter_le_one_of_unique
    · exact nodup_map_add (q * K) (List.range K) List.nodup_range
    · intro a ha b hb hPa hPb
      obtain ⟨ra, hra, rfl⟩ := List.mem_map.mp ha
      obtain ⟨rb, hrb, rfl⟩ := List.mem_map.mp hb
      have hra' : ra < K := List.mem_range.mp hra
      have hrb' : rb < K := List.mem_range.mp hrb
      have hqK_lt : q * K + K ≤ (M / K) * K := by
        have hq1 : q + 1 ≤ M / K := hq_lt
        have := Nat.mul_le_mul_right K hq1
        rw [Nat.add_mul, Nat.one_mul] at this
        exact this
      have haM : q * K + ra < M := by rw [hMQ]; omega
      have hbM : q * K + rb < M := by rw [hMQ]; omega
      rcases Nat.lt_trichotomy ra rb with hlt | heq | hgt
      · have hd := hsp (q * K + ra) (q * K + rb) haM hbM hPa hPb (by omega)
        obtain ⟨t, ht⟩ := hd
        have : t = 0 ∨ 1 ≤ t := by omega
        rcases this with rfl | ht1
        · omega
        · have : K ≤ K * t := Nat.le_mul_of_pos_right K ht1
          omega
      · rw [heq]
      · have hd := hsp (q * K + rb) (q * K + ra) hbM haM hPb hPa (by omega)
        obtain ⟨t, ht⟩ := hd
        have : t = 0 ∨ 1 ≤ t := by omega
        rcases this with rfl | ht1
        · omega
        · have : K ≤ K * t := Nat.le_mul_of_pos_right K ht1
          omega
  rw [sumNat_map_const, Nat.one_mul, List.length_range] at hbound
  exact hbound

private theorem dvd_sub_of_mod_eq {a b m : Nat} (hab : a ≤ b) (hmod : a % m = b % m) :
    m ∣ (b - a) := by
  have h1 : m * (a / m) + a % m = a := Nat.div_add_mod a m
  have h2 : m * (b / m) + b % m = b := Nat.div_add_mod b m
  have hdiv : a / m ≤ b / m := Nat.div_le_div_right hab
  refine ⟨b / m - a / m, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

/-! ## Section 2: Theorems 1 & 2 -/

theorem erdos273_modulus_even (m : Nat) (hm : IsErdos273Modulus m) :
    m % 2 = 0 := by
  rcases hm with ⟨h4, hprime⟩
  have hcases : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases hcases with heven | hodd
  · exact heven
  · have hdvd : 2 ∣ (m + 1) := ⟨(m + 1) / 2, by omega⟩
    rcases hprime.2 2 hdvd with h1 | h2
    · omega
    · omega

theorem covering_reciprocal_sum_ge_one (S : List (Nat × Nat)) (M : Nat)
    (hcov : IsCoveringSystem S)
    (hdvd : ∀ p ∈ S, p.2 ∣ M) :
    M ≤ sumNat (S.map (fun p => M / p.2)) := by
  have h1 : M = sumNat ((List.range M).map (fun _ => 1)) := by
    rw [sumNat_map_const, Nat.one_mul, List.length_range]
  have h2 :
      sumNat ((List.range M).map (fun _ => 1)) ≤
      sumNat ((List.range M).map (fun n =>
        sumNat (S.map (fun p => if decide (n % p.2 = p.1 % p.2) then 1 else 0)))) := by
    apply sumNat_map_le
    intro n _
    obtain ⟨p, hpS, hpm⟩ := hcov.2.2 n
    have hle := le_sumNat_map_of_mem
      (fun q : Nat × Nat => if decide (n % q.2 = q.1 % q.2) then 1 else 0) hpS
    have h1eq : (if decide (n % p.2 = p.1 % p.2) = true then 1 else 0) = 1 := by simp [hpm]
    rw [h1eq] at hle
    exact hle
  rw [sumNat_map_swap] at h2
  have h3 :
      sumNat (S.map (fun p =>
        sumNat ((List.range M).map (fun n => if decide (n % p.2 = p.1 % p.2) then 1 else 0)))) ≤
      sumNat (S.map (fun p => M / p.2)) := by
    apply sumNat_map_le
    intro p hpS
    rw [sumNat_filter_ite, Nat.one_mul]
    apply length_filter_spaced_le M p.2 _ (hdvd p hpS)
    intro a b _ _ hPa hPb hab
    have ha : a % p.2 = p.1 % p.2 := by simpa using hPa
    have hb : b % p.2 = p.1 % p.2 := by simpa using hPb
    exact dvd_sub_of_mod_eq (Nat.le_of_lt hab) (ha.trans hb.symm)
  omega

/-! ## Section 3: Theorem 3 (Selfridge `p = 3` Sharpness Construction) -/

private def selfridgeS : List (Nat × Nat) :=
  [(0, 2), (3, 4), (5, 6), (9, 10), (9, 12), (13, 18),
   (25, 30), (25, 36), (37, 40), (13, 60), (1, 72), (1, 180)]

private def isPrimeBool (p : Nat) : Bool :=
  decide (2 ≤ p) &&
  (List.range p).all (fun d => decide (d < 2) || decide (p % d ≠ 0))

private theorem isPrimeBool_sound (p : Nat) (h : isPrimeBool p = true) : IsPrime p := by
  unfold isPrimeBool at h
  have hparts := Bool.and_eq_true_iff.mp h
  have h2 : 2 ≤ p := of_decide_eq_true hparts.1
  refine ⟨h2, ?_⟩
  intro d hdvd
  have hall := List.all_eq_true.mp hparts.2
  have hd_le : d ≤ p := Nat.le_of_dvd (by omega) hdvd
  have hd_pos : 0 < d := by
    rcases hdvd with ⟨k, hk⟩
    cases d with
    | zero => simp at hk; omega
    | succ _ => omega
  by_cases hdp : d = p
  · exact Or.inr hdp
  · have hd_lt : d < p := by omega
    have hcheck := hall d (List.mem_range.mpr hd_lt)
    rcases Bool.or_eq_true_iff.mp hcheck with hlt2 | hmod
    · have : d < 2 := of_decide_eq_true hlt2
      exact Or.inl (by omega)
    · have hne : p % d ≠ 0 := of_decide_eq_true hmod
      exact False.elim (hne (Nat.mod_eq_zero_of_dvd hdvd))

private def coversBlock20 (S : List (Nat × Nat)) (q : Nat) : Bool :=
  (List.range 20).all (fun r => coveredBy S (20 * q + r))

private def coversAll360 (S : List (Nat × Nat)) : Bool :=
  (List.range 18).all (fun q => coversBlock20 S q)

private theorem selfridge_covers_360 : coversAll360 selfridgeS = true := by decide

private theorem selfridge_dvd_360 : selfridgeS.all (fun p => decide (360 % p.2 = 0)) = true := by
  decide

private theorem selfridge_nodup : (selfridgeS.map Prod.snd).Nodup := by decide

private theorem selfridge_primes :
    selfridgeS.all (fun p => decide (2 ≤ p.2) && isPrimeBool (p.2 + 1)) = true := by
  decide

private theorem selfridge_smooth : ∀ p ∈ selfridgeS, IsSevenSmooth p.2 := by
  intro p hp
  simp only [selfridgeS, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 0, 0, 0, by decide⟩
  · exact ⟨2, 0, 0, 0, by decide⟩
  · exact ⟨1, 1, 0, 0, by decide⟩
  · exact ⟨1, 0, 1, 0, by decide⟩
  · exact ⟨2, 1, 0, 0, by decide⟩
  · exact ⟨1, 2, 0, 0, by decide⟩
  · exact ⟨1, 1, 1, 0, by decide⟩
  · exact ⟨2, 2, 0, 0, by decide⟩
  · exact ⟨3, 0, 1, 0, by decide⟩
  · exact ⟨2, 1, 1, 0, by decide⟩
  · exact ⟨3, 2, 0, 0, by decide⟩
  · exact ⟨2, 2, 1, 0, by decide⟩

private theorem mod_mod_of_dvd (n L m : Nat) (h : m ∣ L) : (n % L) % m = n % m := by
  rcases h with ⟨k, rfl⟩
  have h1 := Nat.div_add_mod n (m * k)
  have h2 : n = m * (k * (n / (m * k))) + n % (m * k) := by
    rw [← Nat.mul_assoc]
    exact h1.symm
  conv => rhs; rw [h2]
  rw [Nat.mul_add_mod]

theorem selfridge_p3_covering_exists :
    ∃ S, IsCoveringSystem S ∧ ∀ p ∈ S, 2 ≤ p.2 ∧ IsPrime (p.2 + 1) ∧ IsSevenSmooth p.2 := by
  refine ⟨selfridgeS, ⟨?_, selfridge_nodup, ?_⟩, ?_⟩
  · intro p hp
    have h := List.all_eq_true.mp selfridge_primes p hp
    have h2 : 2 ≤ p.2 := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    omega
  · intro n
    have hr : n % 360 < 360 := Nat.mod_lt n (by omega)
    have hq_lt : (n % 360) / 20 < 18 := by omega
    have hr_lt : (n % 360) % 20 < 20 := by omega
    have hblk := List.all_eq_true.mp selfridge_covers_360 ((n % 360) / 20) (List.mem_range.mpr hq_lt)
    have hcov := List.all_eq_true.mp hblk ((n % 360) % 20) (List.mem_range.mpr hr_lt)
    have hrecon : 20 * ((n % 360) / 20) + (n % 360) % 20 = n % 360 := Nat.div_add_mod (n % 360) 20
    rw [hrecon] at hcov
    obtain ⟨p, hpS, hpm⟩ := List.any_eq_true.mp hcov
    have heq : (n % 360) % p.2 = p.1 % p.2 := of_decide_eq_true hpm
    have hdvd_b := List.all_eq_true.mp selfridge_dvd_360 p hpS
    have hdvd : p.2 ∣ 360 := Nat.dvd_of_mod_eq_zero (of_decide_eq_true hdvd_b)
    rw [mod_mod_of_dvd n 360 p.2 hdvd] at heq
    exact ⟨p, hpS, heq⟩
  · intro p hp
    have h := List.all_eq_true.mp selfridge_primes p hp
    have hparts := Bool.and_eq_true_iff.mp h
    exact ⟨of_decide_eq_true hparts.1, isPrimeBool_sound _ hparts.2, selfridge_smooth p hp⟩

/-! ## Section 4: Theorem 4 (Exact Integer Geometric Tail Bound) -/

private def powSum (p j : Nat) : Nat :=
  sumNat ((List.range j).map (fun i => p ^ (i + 1)))

private theorem powSum_bound (p j : Nat) (hp : 2 ≤ p) :
    (p - 1) * powSum p j ≤ p ^ (j + 1) := by
  induction j with
  | zero =>
    simp [powSum, sumNat]
  | succ j ih =>
    unfold powSum
    rw [List.range_succ, List.map_append, List.map_singleton, sumNat_append]
    simp only [sumNat, Nat.add_zero]
    rw [Nat.mul_add]
    have h1 : (p - 1) * sumNat ((List.range j).map (fun i => p ^ (i + 1))) ≤ p ^ (j + 1) := ih
    have h2 : p ^ (j + 1) + (p - 1) * p ^ (j + 1) = p ^ (j + 1 + 1) := by
      have hp1 : 1 + (p - 1) = p := by omega
      calc p ^ (j + 1) + (p - 1) * p ^ (j + 1)
          = 1 * p ^ (j + 1) + (p - 1) * p ^ (j + 1) := by rw [Nat.one_mul]
        _ = (1 + (p - 1)) * p ^ (j + 1) := by rw [Nat.add_mul]
        _ = p * p ^ (j + 1) := by rw [hp1]
        _ = p ^ (j + 1) * p := Nat.mul_comm _ _
        _ = p ^ (j + 1 + 1) := rfl
    exact Nat.le_trans (Nat.add_le_add_right h1 _) (Nat.le_of_eq h2)

private theorem powSum_shift_bound (p K lo : Nat) (hp : 2 ≤ p) (hlo : lo ≤ K) :
    (p - 1) * p ^ lo * powSum p (K - lo) ≤ p * p ^ K := by
  have h1 := powSum_bound p (K - lo) hp
  have h2 := Nat.mul_le_mul_left (p ^ lo) h1
  have hL : p ^ lo * ((p - 1) * powSum p (K - lo)) = (p - 1) * p ^ lo * powSum p (K - lo) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (p ^ lo) (p - 1)]
  have hR : p ^ lo * p ^ (K - lo + 1) = p * p ^ K := by
    rw [← Nat.pow_add]
    have hexp : lo + (K - lo + 1) = K + 1 := by omega
    rw [hexp, Nat.pow_succ, Nat.mul_comm]
  rw [hL, hR] at h2
  exact h2

private def boxSlice (K lo2 lo3 lo5 lo7 : Nat) : List Nat :=
  (List.range (K - lo2)).flatMap fun i2 =>
  (List.range (K - lo3)).flatMap fun i3 =>
  (List.range (K - lo5)).flatMap fun i5 =>
  (List.range (K - lo7)).map fun i7 =>
    2 ^ (K - 1 - i2) * 3 ^ (K - 1 - i3) * 5 ^ (K - 1 - i5) * 7 ^ (K - 1 - i7)

private theorem div_exact_of_mul {a b c : Nat} (hb : 0 < b) (h : b * c = a) : a / b = c := by
  rw [← h, Nat.mul_div_cancel_left c hb]

private theorem pow_pos_of_pos (p k : Nat) (hp : 0 < p) : 0 < p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih hp

private theorem lt_pow_self (p k : Nat) (hp : 2 ≤ p) : k < p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have : 2 * (k + 1) ≤ p ^ k * p := by
      have h1 : k + 1 ≤ p ^ k := ih
      have h2 := Nat.mul_le_mul h1 hp
      omega
    omega

private theorem rearrange4 (u1 u2 u3 u4 v1 v2 v3 v4 : Nat) :
    (u1 * v1) * (u2 * v2) * (u3 * v3) * (u4 * v4) =
    (u1 * u2 * u3 * u4) * (v1 * v2 * v3 * v4) := by
  have h1 : (u1 * v1) * (u2 * v2) = (u1 * u2) * (v1 * v2) := by
    simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm v1 u2]
  have h2 : (u3 * v3) * (u4 * v4) = (u3 * u4) * (v3 * v4) := by
    simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm v3 u4]
  have h3 : ∀ a b c d : Nat, (a * b) * (c * d) = (a * c) * (b * d) := by
    intro a b c d; simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm b c]
  calc (u1 * v1) * (u2 * v2) * (u3 * v3) * (u4 * v4)
      = ((u1 * v1) * (u2 * v2)) * ((u3 * v3) * (u4 * v4)) := by simp only [Nat.mul_assoc]
    _ = ((u1 * u2) * (v1 * v2)) * ((u3 * u4) * (v3 * v4)) := by rw [h1, h2]
    _ = ((u1 * u2) * (u3 * u4)) * ((v1 * v2) * (v3 * v4)) := h3 _ _ _ _
    _ = (u1 * u2 * u3 * u4) * (v1 * v2 * v3 * v4) := by simp only [Nat.mul_assoc]

private theorem boxSlice_div_sum (K lo2 lo3 lo5 lo7 : Nat) :
    let P := 2 ^ K * 3 ^ K * 5 ^ K * 7 ^ K
    sumNat ((boxSlice K lo2 lo3 lo5 lo7).map (fun x => P / x)) =
      powSum 2 (K - lo2) * powSum 3 (K - lo3) * powSum 5 (K - lo5) * powSum 7 (K - lo7) := by
  intro P
  unfold boxSlice
  rw [sumNat_flatMap]
  have hstep1 : ∀ i2 ∈ List.range (K - lo2),
      sumNat (((List.range (K - lo3)).flatMap fun i3 =>
        (List.range (K - lo5)).flatMap fun i5 =>
        (List.range (K - lo7)).map fun i7 =>
          2 ^ (K - 1 - i2) * 3 ^ (K - 1 - i3) * 5 ^ (K - 1 - i5) * 7 ^ (K - 1 - i7)).map
        (fun x => P / x)) =
      2 ^ (i2 + 1) * powSum 3 (K - lo3) * powSum 5 (K - lo5) * powSum 7 (K - lo7) := by
    intro i2 hi2
    have hi2_lt : i2 < K := by
      have := List.mem_range.mp hi2
      omega
    rw [sumNat_flatMap]
    have hstep2 : ∀ i3 ∈ List.range (K - lo3),
        sumNat (((List.range (K - lo5)).flatMap fun i5 =>
          (List.range (K - lo7)).map fun i7 =>
            2 ^ (K - 1 - i2) * 3 ^ (K - 1 - i3) * 5 ^ (K - 1 - i5) * 7 ^ (K - 1 - i7)).map
          (fun x => P / x)) =
        2 ^ (i2 + 1) * 3 ^ (i3 + 1) * powSum 5 (K - lo5) * powSum 7 (K - lo7) := by
      intro i3 hi3
      have hi3_lt : i3 < K := by
        have := List.mem_range.mp hi3
        omega
      rw [sumNat_flatMap]
      have hstep3 : ∀ i5 ∈ List.range (K - lo5),
          sumNat (((List.range (K - lo7)).map fun i7 =>
            2 ^ (K - 1 - i2) * 3 ^ (K - 1 - i3) * 5 ^ (K - 1 - i5) * 7 ^ (K - 1 - i7)).map
            (fun x => P / x)) =
          2 ^ (i2 + 1) * 3 ^ (i3 + 1) * 5 ^ (i5 + 1) * powSum 7 (K - lo7) := by
        intro i5 hi5
        have hi5_lt : i5 < K := by
          have := List.mem_range.mp hi5
          omega
        simp only [List.map_map, Function.comp_def]
        have hstep4 : ∀ i7 ∈ List.range (K - lo7),
            P / (2 ^ (K - 1 - i2) * 3 ^ (K - 1 - i3) * 5 ^ (K - 1 - i5) * 7 ^ (K - 1 - i7)) =
            2 ^ (i2 + 1) * 3 ^ (i3 + 1) * 5 ^ (i5 + 1) * 7 ^ (i7 + 1) := by
          intro i7 hi7
          have hi7_lt : i7 < K := by
            have := List.mem_range.mp hi7
            omega
          apply div_exact_of_mul
          · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
              (pow_pos_of_pos 2 _ (by omega)) (pow_pos_of_pos 3 _ (by omega)))
              (pow_pos_of_pos 5 _ (by omega))) (pow_pos_of_pos 7 _ (by omega))
          · have e2 : K - 1 - i2 + (i2 + 1) = K := by omega
            have e3 : K - 1 - i3 + (i3 + 1) = K := by omega
            have e5 : K - 1 - i5 + (i5 + 1) = K := by omega
            have e7 : K - 1 - i7 + (i7 + 1) = K := by omega
            show (2 ^ (K - 1 - i2) * 3 ^ (K - 1 - i3) * 5 ^ (K - 1 - i5) * 7 ^ (K - 1 - i7)) *
                 (2 ^ (i2 + 1) * 3 ^ (i3 + 1) * 5 ^ (i5 + 1) * 7 ^ (i7 + 1)) =
                 2 ^ K * 3 ^ K * 5 ^ K * 7 ^ K
            rw [← rearrange4, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, e2, e3, e5, e7]
        rw [sumNat_map_eq _ (fun i7 => 2 ^ (i2 + 1) * 3 ^ (i3 + 1) * 5 ^ (i5 + 1) * 7 ^ (i7 + 1)) _
            hstep4]
        rw [sumNat_map_mul_left]
        rfl
      rw [sumNat_map_eq _ _ _ hstep3]
      have hpull : ∀ i5 : Nat,
          2 ^ (i2 + 1) * 3 ^ (i3 + 1) * 5 ^ (i5 + 1) * powSum 7 (K - lo7) =
          (2 ^ (i2 + 1) * 3 ^ (i3 + 1) * powSum 7 (K - lo7)) * 5 ^ (i5 + 1) := by
        intro i5
        rw [Nat.mul_right_comm]
      rw [sumNat_map_eq _ _ _ (fun i5 _ => hpull i5), sumNat_map_mul_left]
      show 2 ^ (i2 + 1) * 3 ^ (i3 + 1) * powSum 7 (K - lo7) * powSum 5 (K - lo5) =
           2 ^ (i2 + 1) * 3 ^ (i3 + 1) * powSum 5 (K - lo5) * powSum 7 (K - lo7)
      rw [Nat.mul_right_comm]
    rw [sumNat_map_eq _ _ _ hstep2]
    have hpull : ∀ i3 : Nat,
        2 ^ (i2 + 1) * 3 ^ (i3 + 1) * powSum 5 (K - lo5) * powSum 7 (K - lo7) =
        (2 ^ (i2 + 1) * powSum 5 (K - lo5) * powSum 7 (K - lo7)) * 3 ^ (i3 + 1) := by
      intro i3
      simp only [Nat.mul_assoc]
      rw [Nat.mul_left_comm (3 ^ (i3 + 1)), Nat.mul_comm (3 ^ (i3 + 1))]
    rw [sumNat_map_eq _ _ _ (fun i3 _ => hpull i3), sumNat_map_mul_left]
    show 2 ^ (i2 + 1) * powSum 5 (K - lo5) * powSum 7 (K - lo7) * powSum 3 (K - lo3) =
         2 ^ (i2 + 1) * powSum 3 (K - lo3) * powSum 5 (K - lo5) * powSum 7 (K - lo7)
    simp only [Nat.mul_assoc]
    rw [Nat.mul_comm (powSum 7 (K - lo7)) (powSum 3 (K - lo3)),
        Nat.mul_left_comm (powSum 5 (K - lo5)) (powSum 3 (K - lo3))]
  rw [sumNat_map_eq _ _ _ hstep1]
  have hpull : ∀ i2 : Nat,
      2 ^ (i2 + 1) * powSum 3 (K - lo3) * powSum 5 (K - lo5) * powSum 7 (K - lo7) =
      2 ^ (i2 + 1) * (powSum 3 (K - lo3) * powSum 5 (K - lo5) * powSum 7 (K - lo7)) := by
    intro i2; simp only [Nat.mul_assoc]
  rw [sumNat_map_eq _ _ _ (fun i2 _ => hpull i2), sumNat_map_mul_right]
  show powSum 2 (K - lo2) * (powSum 3 (K - lo3) * powSum 5 (K - lo5) * powSum 7 (K - lo7)) =
       powSum 2 (K - lo2) * powSum 3 (K - lo3) * powSum 5 (K - lo5) * powSum 7 (K - lo7)
  simp only [Nat.mul_assoc]

private theorem mem_boxSlice {K lo2 lo3 lo5 lo7 a b c d : Nat}
    (ha1 : lo2 ≤ a) (ha2 : a < K)
    (hb1 : lo3 ≤ b) (hb2 : b < K)
    (hc1 : lo5 ≤ c) (hc2 : c < K)
    (hd1 : lo7 ≤ d) (hd2 : d < K) :
    2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d ∈ boxSlice K lo2 lo3 lo5 lo7 := by
  unfold boxSlice
  refine List.mem_flatMap.mpr ⟨K - 1 - a, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨K - 1 - b, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨K - 1 - c, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_map.mpr ⟨K - 1 - d, List.mem_range.mpr (by omega), ?_⟩
  have ea : K - 1 - (K - 1 - a) = a := by omega
  have eb : K - 1 - (K - 1 - b) = b := by omega
  have ec : K - 1 - (K - 1 - c) = c := by omega
  have ed : K - 1 - (K - 1 - d) = d := by omega
  rw [ea, eb, ec, ed]

private theorem odd_pow_odd (p k : Nat) (hp : p % 2 = 1) : (p ^ k) % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, hp]

private theorem even_smooth_pos_a {a b c d : Nat}
    (heven : (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) % 2 = 0) : 1 ≤ a := by
  cases a with
  | zero =>
    have h3 := odd_pow_odd 3 b (by decide)
    have h5 := odd_pow_odd 5 c (by decide)
    have h7 := odd_pow_odd 7 d (by decide)
    have hodd : (2 ^ 0 * 3 ^ b * 5 ^ c * 7 ^ d) % 2 = 1 := by
      simp [Nat.mul_mod, h3, h5, h7]
    omega
  | succ _ => omega

private def maxList : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.max x (maxList xs)

private theorem le_maxList {x : Nat} {xs : List Nat} (hx : x ∈ xs) : x ≤ maxList xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp [maxList]
    cases hx with
    | head => exact Nat.le_max_left _ _
    | tail _ h => exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

private theorem mul_four_le {a1 a2 b1 b2 c1 c2 d1 d2 : Nat}
    (ha : a1 ≤ a2) (hb : b1 ≤ b2) (hc : c1 ≤ c2) (hd : d1 ≤ d2) :
    a1 * b1 * c1 * d1 ≤ a2 * b2 * c2 * d2 :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd

private theorem seven_smooth_box_tail_bound_general (A B C D : Nat) (hA : 1 ≤ A)
    (T : List Nat) (M : Nat)
    (hnd : T.Nodup)
    (hmem : ∀ n ∈ T, n % 2 = 0 ∧ IsSevenSmooth n ∧ ¬ InEven7Box A B C D n)
    (hdvd : ∀ n ∈ T, n ∣ M) :
    16 * 2 ^ A * 3 ^ B * 5 ^ C * 7 ^ D * sumNat (T.map (fun n => M / n)) ≤
      35 * M * (2 * 3 ^ B * 5 ^ C * 7 ^ D + 2 ^ A * 5 ^ C * 7 ^ D +
                2 ^ A * 3 ^ B * 7 ^ D + 2 ^ A * 3 ^ B * 5 ^ C) := by
  let K := Nat.max (Nat.max A B) (Nat.max C (Nat.max D (maxList T + 1)))
  have hAK : A ≤ K := Nat.le_trans (Nat.le_max_left A B) (Nat.le_max_left _ _)
  have hBK : B ≤ K := Nat.le_trans (Nat.le_max_right A B) (Nat.le_max_left _ _)
  have hCK : C ≤ K := Nat.le_trans (Nat.le_max_left C _) (Nat.le_max_right _ _)
  have hDK : D ≤ K := Nat.le_trans (Nat.le_trans (Nat.le_max_left D _) (Nat.le_max_right C _))
    (Nat.le_max_right _ _)
  have hTK : maxList T + 1 ≤ K :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_right D _) (Nat.le_max_right C _))
      (Nat.le_max_right _ _)
  have h1K : 1 ≤ K := Nat.le_trans hA hAK
  let P := 2 ^ K * 3 ^ K * 5 ^ K * 7 ^ K
  have hPpos : 0 < P :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (pow_pos_of_pos 2 K (by omega)) (pow_pos_of_pos 3 K (by omega)))
      (pow_pos_of_pos 5 K (by omega))) (pow_pos_of_pos 7 K (by omega))
  -- Every n ∈ T divides P and lies in the union of the 4 tail slices
  let U := boxSlice K A 0 0 0 ++ boxSlice K 1 B 0 0 ++ boxSlice K 1 0 C 0 ++ boxSlice K 1 0 0 D
  have hT_info : ∀ n ∈ T, n ∣ P ∧ n ∈ U ∧ 0 < n := by
    intro n hnT
    obtain ⟨heven, ⟨a, b, c, d, rfl⟩, hnot⟩ := hmem n hnT
    have ha1 : 1 ≤ a := even_smooth_pos_a heven
    have hn_le : 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d ≤ maxList T := le_maxList hnT
    have ha_lt : a < K := by
      have h1 : a < 2 ^ a := lt_pow_self 2 a (by omega)
      have h2 : 2 ^ a ≤ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
        have hp3 := pow_pos_of_pos 3 b (by omega)
        have hp5 := pow_pos_of_pos 5 c (by omega)
        have hp7 := pow_pos_of_pos 7 d (by omega)
        have : 1 ≤ 3 ^ b * 5 ^ c * 7 ^ d := Nat.mul_pos (Nat.mul_pos hp3 hp5) hp7
        calc 2 ^ a = 2 ^ a * 1 := (Nat.mul_one _).symm
          _ ≤ 2 ^ a * (3 ^ b * 5 ^ c * 7 ^ d) := Nat.mul_le_mul_left _ this
          _ = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by simp [Nat.mul_assoc]
      omega
    have hb_lt : b < K := by
      have h1 : b < 3 ^ b := lt_pow_self 3 b (by omega)
      have h2 : 3 ^ b ≤ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
        have hp2 := pow_pos_of_pos 2 a (by omega)
        have hp5 := pow_pos_of_pos 5 c (by omega)
        have hp7 := pow_pos_of_pos 7 d (by omega)
        have : 1 ≤ 2 ^ a * 5 ^ c * 7 ^ d := Nat.mul_pos (Nat.mul_pos hp2 hp5) hp7
        calc 3 ^ b = 3 ^ b * 1 := (Nat.mul_one _).symm
          _ ≤ 3 ^ b * (2 ^ a * 5 ^ c * 7 ^ d) := Nat.mul_le_mul_left _ this
          _ = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
            simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm (3 ^ b)]
      omega
    have hc_lt : c < K := by
      have h1 : c < 5 ^ c := lt_pow_self 5 c (by omega)
      have h2 : 5 ^ c ≤ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
        have hp2 := pow_pos_of_pos 2 a (by omega)
        have hp3 := pow_pos_of_pos 3 b (by omega)
        have hp7 := pow_pos_of_pos 7 d (by omega)
        have : 1 ≤ 2 ^ a * 3 ^ b * 7 ^ d := Nat.mul_pos (Nat.mul_pos hp2 hp3) hp7
        calc 5 ^ c = 5 ^ c * 1 := (Nat.mul_one _).symm
          _ ≤ 5 ^ c * (2 ^ a * 3 ^ b * 7 ^ d) := Nat.mul_le_mul_left _ this
          _ = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
            simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm (5 ^ c), Nat.mul_left_comm (5 ^ c)]
      omega
    have hd_lt : d < K := by
      have h1 : d < 7 ^ d := lt_pow_self 7 d (by omega)
      have h2 : 7 ^ d ≤ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
        have hp2 := pow_pos_of_pos 2 a (by omega)
        have hp3 := pow_pos_of_pos 3 b (by omega)
        have hp5 := pow_pos_of_pos 5 c (by omega)
        have : 1 ≤ 2 ^ a * 3 ^ b * 5 ^ c := Nat.mul_pos (Nat.mul_pos hp2 hp3) hp5
        calc 7 ^ d = 1 * 7 ^ d := (Nat.one_mul _).symm
          _ ≤ (2 ^ a * 3 ^ b * 5 ^ c) * 7 ^ d := Nat.mul_le_mul_right _ this
      omega
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨2 ^ (K - a) * 3 ^ (K - b) * 5 ^ (K - c) * 7 ^ (K - d), ?_⟩
      show 2 ^ K * 3 ^ K * 5 ^ K * 7 ^ K =
           (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) * (2 ^ (K - a) * 3 ^ (K - b) * 5 ^ (K - c) * 7 ^ (K - d))
      rw [← rearrange4, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
      have ea : a + (K - a) = K := by omega
      have eb : b + (K - b) = K := by omega
      have ec : c + (K - c) = K := by omega
      have ed : d + (K - d) = K := by omega
      rw [ea, eb, ec, ed]
    · by_cases hA_lt : a < A
      · by_cases hB_lt : b < B
        · by_cases hC_lt : c < C
          · by_cases hD_lt : d < D
            · exact False.elim (hnot ⟨a, b, c, d, ha1, hA_lt, hB_lt, hC_lt, hD_lt, rfl⟩)
            · exact List.mem_append.mpr (Or.inr
                (mem_boxSlice ha1 ha_lt (Nat.zero_le _) hb_lt (Nat.zero_le _) hc_lt (by omega) hd_lt))
          · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
              (mem_boxSlice ha1 ha_lt (Nat.zero_le _) hb_lt (by omega) hc_lt (Nat.zero_le _) hd_lt))))
        · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
            (mem_boxSlice ha1 ha_lt (by omega) hb_lt (Nat.zero_le _) hc_lt (Nat.zero_le _) hd_lt))))))
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
          (mem_boxSlice (by omega) ha_lt (Nat.zero_le _) hb_lt (Nat.zero_le _) hc_lt (Nat.zero_le _) hd_lt))))))
    · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
        (pow_pos_of_pos 2 a (by omega)) (pow_pos_of_pos 3 b (by omega)))
        (pow_pos_of_pos 5 c (by omega))) (pow_pos_of_pos 7 d (by omega))
  -- Core P-sum bound on U
  have hT_le_U : sumNat (T.map (fun n => P / n)) ≤ sumNat (U.map (fun n => P / n)) :=
    sumNat_map_le_of_nodup_subset (fun n => P / n) hnd (fun n hn => (hT_info n hn).2.1)
  have hU_eq : sumNat (U.map (fun n => P / n)) =
      powSum 2 (K - A) * powSum 3 K * powSum 5 K * powSum 7 K +
      powSum 2 (K - 1) * powSum 3 (K - B) * powSum 5 K * powSum 7 K +
      powSum 2 (K - 1) * powSum 3 K * powSum 5 (K - C) * powSum 7 K +
      powSum 2 (K - 1) * powSum 3 K * powSum 5 K * powSum 7 (K - D) := by
    simp only [U, List.map_append, sumNat_append]
    have h1 := boxSlice_div_sum K A 0 0 0
    have h2 := boxSlice_div_sum K 1 B 0 0
    have h3 := boxSlice_div_sum K 1 0 C 0
    have h4 := boxSlice_div_sum K 1 0 0 D
    simp only [Nat.sub_zero] at h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  -- Single-prime bounds
  have g2A : 2 ^ A * powSum 2 (K - A) ≤ 2 * 2 ^ K := by
    have := powSum_shift_bound 2 K A (by omega) hAK
    simpa using this
  have g21 : 2 * powSum 2 (K - 1) ≤ 2 * 2 ^ K := by
    have := powSum_shift_bound 2 K 1 (by omega) h1K
    simpa using this
  have g21' : powSum 2 (K - 1) ≤ 2 ^ K := by omega
  have g30 : 2 * powSum 3 K ≤ 3 * 3 ^ K := by
    have := powSum_shift_bound 3 K 0 (by omega) (Nat.zero_le _)
    simpa using this
  have g3B : 2 * 3 ^ B * powSum 3 (K - B) ≤ 3 * 3 ^ K := by
    have := powSum_shift_bound 3 K B (by omega) hBK
    simpa using this
  have g50 : 4 * powSum 5 K ≤ 5 * 5 ^ K := by
    have := powSum_shift_bound 5 K 0 (by omega) (Nat.zero_le _)
    simpa using this
  have g5C : 4 * 5 ^ C * powSum 5 (K - C) ≤ 5 * 5 ^ K := by
    have := powSum_shift_bound 5 K C (by omega) hCK
    simpa using this
  have g70 : 6 * powSum 7 K ≤ 7 * 7 ^ K := by
    have := powSum_shift_bound 7 K 0 (by omega) (Nat.zero_le _)
    simpa using this
  have g7D : 6 * 7 ^ D * powSum 7 (K - D) ≤ 7 * 7 ^ K := by
    have := powSum_shift_bound 7 K D (by omega) hDK
    simpa using this
  -- Four slice bounds
  have hs2 : 16 * 2 ^ A * (powSum 2 (K - A) * powSum 3 K * powSum 5 K * powSum 7 K) ≤ 70 * P := by
    have hmul := mul_four_le g2A g30 g50 g70
    rw [rearrange4 (2 ^ A) 2 4 6, rearrange4 2 3 5 7] at hmul
    have hL : 2 ^ A * 2 * 4 * 6 = 3 * (16 * 2 ^ A) := by omega
    have hR : 2 * 3 * 5 * 7 = 3 * 70 := by decide
    rw [hL, hR] at hmul
    rw [Nat.mul_assoc 3 (16 * 2 ^ A), Nat.mul_assoc 3 70] at hmul
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hs3 : 16 * 3 ^ B * (powSum 2 (K - 1) * powSum 3 (K - B) * powSum 5 K * powSum 7 K) ≤ 35 * P := by
    have hmul := mul_four_le g21' g3B g50 g70
    rw [← Nat.one_mul (powSum 2 (K - 1)), ← Nat.one_mul (2 ^ K)] at hmul
    rw [rearrange4 1 (2 * 3 ^ B) 4 6, rearrange4 1 3 5 7] at hmul
    have hL : 1 * (2 * 3 ^ B) * 4 * 6 = 3 * (16 * 3 ^ B) := by omega
    have hR : 1 * 3 * 5 * 7 = 3 * 35 := by decide
    rw [hL, hR] at hmul
    rw [Nat.mul_assoc 3 (16 * 3 ^ B), Nat.mul_assoc 3 35] at hmul
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hs5 : 16 * 5 ^ C * (powSum 2 (K - 1) * powSum 3 K * powSum 5 (K - C) * powSum 7 K) ≤ 35 * P := by
    have hmul := mul_four_le g21' g30 g5C g70
    rw [← Nat.one_mul (powSum 2 (K - 1)), ← Nat.one_mul (2 ^ K)] at hmul
    rw [rearrange4 1 2 (4 * 5 ^ C) 6, rearrange4 1 3 5 7] at hmul
    have hL : 1 * 2 * (4 * 5 ^ C) * 6 = 3 * (16 * 5 ^ C) := by omega
    have hR : 1 * 3 * 5 * 7 = 3 * 35 := by decide
    rw [hL, hR] at hmul
    rw [Nat.mul_assoc 3 (16 * 5 ^ C), Nat.mul_assoc 3 35] at hmul
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hs7 : 16 * 7 ^ D * (powSum 2 (K - 1) * powSum 3 K * powSum 5 K * powSum 7 (K - D)) ≤ 35 * P := by
    have hmul := mul_four_le g21' g30 g50 g7D
    rw [← Nat.one_mul (powSum 2 (K - 1)), ← Nat.one_mul (2 ^ K)] at hmul
    rw [rearrange4 1 2 4 (6 * 7 ^ D), rearrange4 1 3 5 7] at hmul
    have hL : 1 * 2 * 4 * (6 * 7 ^ D) = 3 * (16 * 7 ^ D) := by omega
    have hR : 1 * 3 * 5 * 7 = 3 * 35 := by decide
    rw [hL, hR] at hmul
    rw [Nat.mul_assoc 3 (16 * 7 ^ D), Nat.mul_assoc 3 35] at hmul
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  -- Scale each slice to common coefficient C0 = 16 * 2^A * 3^B * 5^C * 7^D
  let C0 := 16 * 2 ^ A * 3 ^ B * 5 ^ C * 7 ^ D
  have hb2 : C0 * (powSum 2 (K - A) * powSum 3 K * powSum 5 K * powSum 7 K) ≤
      35 * P * (2 * 3 ^ B * 5 ^ C * 7 ^ D) := by
    have h := Nat.mul_le_mul_right (3 ^ B * 5 ^ C * 7 ^ D) hs2
    have hL : 16 * 2 ^ A * (powSum 2 (K - A) * powSum 3 K * powSum 5 K * powSum 7 K) *
              (3 ^ B * 5 ^ C * 7 ^ D) =
              C0 * (powSum 2 (K - A) * powSum 3 K * powSum 5 K * powSum 7 K) := by
      show 16 * 2 ^ A * _ * (3 ^ B * 5 ^ C * 7 ^ D) =
           16 * 2 ^ A * 3 ^ B * 5 ^ C * 7 ^ D * _
      rw [Nat.mul_right_comm (16 * 2 ^ A)]
      simp only [Nat.mul_assoc]
    have hR : 70 * P * (3 ^ B * 5 ^ C * 7 ^ D) = 35 * P * (2 * 3 ^ B * 5 ^ C * 7 ^ D) := by
      have : 70 = 35 * 2 := by decide
      rw [this]; simp only [Nat.mul_assoc]
      rw [Nat.mul_left_comm 2 P]
    rw [hL, hR] at h
    exact h
  have hb3 : C0 * (powSum 2 (K - 1) * powSum 3 (K - B) * powSum 5 K * powSum 7 K) ≤
      35 * P * (2 ^ A * 5 ^ C * 7 ^ D) := by
    have h := Nat.mul_le_mul_right (2 ^ A * 5 ^ C * 7 ^ D) hs3
    have hL : 16 * 3 ^ B * (powSum 2 (K - 1) * powSum 3 (K - B) * powSum 5 K * powSum 7 K) *
              (2 ^ A * 5 ^ C * 7 ^ D) =
              C0 * (powSum 2 (K - 1) * powSum 3 (K - B) * powSum 5 K * powSum 7 K) := by
      show 16 * 3 ^ B * _ * (2 ^ A * 5 ^ C * 7 ^ D) =
           16 * 2 ^ A * 3 ^ B * 5 ^ C * 7 ^ D * _
      rw [Nat.mul_right_comm (16 * 3 ^ B)]
      congr 1
      simp only [Nat.mul_assoc]
      rw [Nat.mul_left_comm (3 ^ B) (2 ^ A)]
    rw [hL] at h
    exact h
  have hb5 : C0 * (powSum 2 (K - 1) * powSum 3 K * powSum 5 (K - C) * powSum 7 K) ≤
      35 * P * (2 ^ A * 3 ^ B * 7 ^ D) := by
    have h := Nat.mul_le_mul_right (2 ^ A * 3 ^ B * 7 ^ D) hs5
    have hL : 16 * 5 ^ C * (powSum 2 (K - 1) * powSum 3 K * powSum 5 (K - C) * powSum 7 K) *
              (2 ^ A * 3 ^ B * 7 ^ D) =
              C0 * (powSum 2 (K - 1) * powSum 3 K * powSum 5 (K - C) * powSum 7 K) := by
      show 16 * 5 ^ C * _ * (2 ^ A * 3 ^ B * 7 ^ D) =
           16 * 2 ^ A * 3 ^ B * 5 ^ C * 7 ^ D * _
      rw [Nat.mul_right_comm (16 * 5 ^ C)]
      congr 1
      simp only [Nat.mul_assoc]
      rw [Nat.mul_left_comm (5 ^ C) (2 ^ A), Nat.mul_left_comm (5 ^ C) (3 ^ B)]
    rw [hL] at h
    exact h
  have hb7 : C0 * (powSum 2 (K - 1) * powSum 3 K * powSum 5 K * powSum 7 (K - D)) ≤
      35 * P * (2 ^ A * 3 ^ B * 5 ^ C) := by
    have h := Nat.mul_le_mul_right (2 ^ A * 3 ^ B * 5 ^ C) hs7
    have hL : 16 * 7 ^ D * (powSum 2 (K - 1) * powSum 3 K * powSum 5 K * powSum 7 (K - D)) *
              (2 ^ A * 3 ^ B * 5 ^ C) =
              C0 * (powSum 2 (K - 1) * powSum 3 K * powSum 5 K * powSum 7 (K - D)) := by
      show 16 * 7 ^ D * _ * (2 ^ A * 3 ^ B * 5 ^ C) =
           16 * 2 ^ A * 3 ^ B * 5 ^ C * 7 ^ D * _
      rw [Nat.mul_right_comm (16 * 7 ^ D)]
      congr 1
      simp only [Nat.mul_assoc]
      rw [Nat.mul_left_comm (7 ^ D) (2 ^ A), Nat.mul_left_comm (7 ^ D) (3 ^ B),
          Nat.mul_comm (7 ^ D) (5 ^ C)]
    rw [hL] at h
    exact h
  -- Sum all 4 bounds for P
  have hP_bound : C0 * sumNat (T.map (fun n => P / n)) ≤
      35 * P * (2 * 3 ^ B * 5 ^ C * 7 ^ D + 2 ^ A * 5 ^ C * 7 ^ D +
                2 ^ A * 3 ^ B * 7 ^ D + 2 ^ A * 3 ^ B * 5 ^ C) := by
    calc C0 * sumNat (T.map (fun n => P / n))
        ≤ C0 * sumNat (U.map (fun n => P / n)) := Nat.mul_le_mul_left C0 hT_le_U
      _ = C0 * (powSum 2 (K - A) * powSum 3 K * powSum 5 K * powSum 7 K) +
          C0 * (powSum 2 (K - 1) * powSum 3 (K - B) * powSum 5 K * powSum 7 K) +
          C0 * (powSum 2 (K - 1) * powSum 3 K * powSum 5 (K - C) * powSum 7 K) +
          C0 * (powSum 2 (K - 1) * powSum 3 K * powSum 5 K * powSum 7 (K - D)) := by
            rw [hU_eq, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      _ ≤ 35 * P * (2 * 3 ^ B * 5 ^ C * 7 ^ D) +
          35 * P * (2 ^ A * 5 ^ C * 7 ^ D) +
          35 * P * (2 ^ A * 3 ^ B * 7 ^ D) +
          35 * P * (2 ^ A * 3 ^ B * 5 ^ C) := by omega
      _ = 35 * P * (2 * 3 ^ B * 5 ^ C * 7 ^ D + 2 ^ A * 5 ^ C * 7 ^ D +
                    2 ^ A * 3 ^ B * 7 ^ D + 2 ^ A * 3 ^ B * 5 ^ C) := by
            rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
  -- Transfer from P to M via P * (M / n) = M * (P / n)
  have hswap : P * sumNat (T.map (fun n => M / n)) = M * sumNat (T.map (fun n => P / n)) := by
    rw [← sumNat_map_mul_left, ← sumNat_map_mul_left]
    apply sumNat_map_eq
    intro n hnT
    have hnM : n ∣ M := hdvd n hnT
    have hnP : n ∣ P := (hT_info n hnT).1
    have hnPos : 0 < n := (hT_info n hnT).2.2
    have hmul1 : (P * (M / n)) * n = P * M := by
      rw [Nat.mul_assoc P (M / n) n, Nat.div_mul_cancel hnM]
    have hmul2 : (M * (P / n)) * n = M * P := by
      rw [Nat.mul_assoc M (P / n) n, Nat.div_mul_cancel hnP]
    have hmul : (P * (M / n)) * n = (M * (P / n)) * n := by
      rw [hmul1, hmul2, Nat.mul_comm]
    exact Nat.eq_of_mul_eq_mul_right hnPos hmul
  have hfinal := Nat.mul_le_mul_left M hP_bound
  have hL_eq : M * (C0 * sumNat (T.map (fun n => P / n))) =
      P * (C0 * sumNat (T.map (fun n => M / n))) := by
    rw [Nat.mul_left_comm M C0, ← hswap, Nat.mul_left_comm C0 P]
  have hR_eq : M * (35 * P * (2 * 3 ^ B * 5 ^ C * 7 ^ D + 2 ^ A * 5 ^ C * 7 ^ D +
                              2 ^ A * 3 ^ B * 7 ^ D + 2 ^ A * 3 ^ B * 5 ^ C)) =
      P * (35 * M * (2 * 3 ^ B * 5 ^ C * 7 ^ D + 2 ^ A * 5 ^ C * 7 ^ D +
                     2 ^ A * 3 ^ B * 7 ^ D + 2 ^ A * 3 ^ B * 5 ^ C)) := by
    have hswap3 : ∀ x : Nat, M * (35 * P * x) = P * (35 * M * x) := by
      intro x
      simp only [Nat.mul_assoc]
      rw [Nat.mul_left_comm M 35, Nat.mul_left_comm M P, Nat.mul_left_comm 35 P]
    exact hswap3 _
  rw [hL_eq, hR_eq] at hfinal
  exact Nat.le_of_mul_le_mul_left hfinal hPpos

theorem seven_smooth_box_tail_bound (T : List Nat) (M : Nat)
    (hnd : T.Nodup)
    (hmem : ∀ n ∈ T, n % 2 = 0 ∧ IsSevenSmooth n ∧ ¬ InEven7Box 10 6 4 4 n)
    (hdvd : ∀ n ∈ T, n ∣ M) :
    16 * 2 ^ 10 * 3 ^ 6 * 5 ^ 4 * 7 ^ 4 * sumNat (T.map (fun n => M / n)) ≤
      35 * M * (2 * 3 ^ 6 * 5 ^ 4 * 7 ^ 4 + 2 ^ 10 * 5 ^ 4 * 7 ^ 4 +
                2 ^ 10 * 3 ^ 6 * 7 ^ 4 + 2 ^ 10 * 3 ^ 6 * 5 ^ 4) :=
  seven_smooth_box_tail_bound_general 10 6 4 4 (by omega) T M hnd hmem hdvd

/-! ## Section 5: Theorem 5 (Parity-Weighted Residue-Density Dual) -/

private theorem foldl_max_ge_init (xs : List α) (f : α → Nat) (init : Nat) :
    init ≤ xs.foldl (fun best x => Nat.max best (f x)) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left init (f x)) (ih _)

private theorem foldl_max_ge_mem (xs : List α) (f : α → Nat) (init : Nat) {x : α} (hx : x ∈ xs) :
    f x ≤ xs.foldl (fun best y => Nat.max best (f y)) init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    cases hx with
    | head =>
      exact Nat.le_trans (Nat.le_max_right init (f x)) (foldl_max_ge_init ys f _)
    | tail _ h =>
      exact ih _ h

private theorem maxHit_ge (E : List Nat) (gh c : Nat) (hc : c < gh) :
    (E.filter (fun x => x % gh == c)).length ≤ maxHit E gh :=
  foldl_max_ge_mem (List.range gh) (fun r => (E.filter (fun x => x % gh == r)).length) 0
    (List.mem_range.mpr hc)

private theorem coveredBy_mod (Core : List (Nat × Nat)) (L n : Nat)
    (hCoreDvd : ∀ p ∈ Core, p.2 ∣ L) :
    coveredBy Core (n % L) = coveredBy Core n := by
  induction Core with
  | nil => rfl
  | cons p ps ih =>
    simp only [coveredBy, List.any_cons]
    have hp : p.2 ∣ L := hCoreDvd p (List.mem_cons_self ..)
    have hps := ih (fun q hq => hCoreDvd q (List.mem_cons_of_mem _ hq))
    rw [mod_mod_of_dvd n L p.2 hp]
    simpa [coveredBy] using congrArg (decide (n % p.2 = p.1 % p.2) || ·) hps

private theorem coveredBy_add_mul (Core : List (Nat × Nat)) (L q r : Nat)
    (hCoreDvd : ∀ p ∈ Core, p.2 ∣ L) :
    coveredBy Core (q * L + r) = coveredBy Core r := by
  rw [← coveredBy_mod Core L (q * L + r) hCoreDvd,
      ← coveredBy_mod Core L r hCoreDvd,
      Nat.mul_comm q L, Nat.mul_add_mod]

private theorem gcd_even_of_even {m L : Nat} (hm : m % 2 = 0) (hL : L % 2 = 0) :
    2 ∣ Nat.gcd m L :=
  Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hm) (Nat.dvd_of_mod_eq_zero hL)

private theorem mul_div_lcm_eq (M m L : Nat) (hm : 0 < m) (hL : 0 < L)
    (hmM : m ∣ M) (hLM : L ∣ M) :
    L * (M / Nat.lcm m L) = Nat.gcd m L * (M / m) := by
  let K := Nat.lcm m L
  let g := Nat.gcd m L
  have hKM : K ∣ M := Nat.lcm_dvd hmM hLM
  have hKg : K * g = m * L := by
    have := Nat.gcd_mul_lcm m L
    rw [Nat.mul_comm] at this
    exact this
  have hKpos : 0 < K := by
    have hmL : 0 < m * L := Nat.mul_pos hm hL
    cases hK : K with
    | zero => rw [hK] at hKg; simp at hKg; omega
    | succ _ => omega
  apply Nat.eq_of_mul_eq_mul_left hKpos
  calc K * (L * (M / K))
      = L * (K * (M / K)) := Nat.mul_left_comm K L _
    _ = L * M := by rw [Nat.mul_div_cancel' hKM]
    _ = L * (m * (M / m)) := by rw [Nat.mul_div_cancel' hmM]
    _ = (m * L) * (M / m) := by rw [← Nat.mul_assoc, Nat.mul_comm L m]
    _ = (K * g) * (M / m) := by rw [hKg]
    _ = K * (g * (M / m)) := Nat.mul_assoc K g _

private theorem mod_half_eq_of_even_mod_eq {x y gh : Nat}
    (h : (2 * x) % (2 * gh) = (2 * y) % (2 * gh)) :
    x % gh = y % gh := by
  rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h
  omega

private theorem mod_half_eq_of_odd_mod_eq {x y gh : Nat} (hgh : 0 < gh)
    (h : (2 * x + 1) % (2 * gh) = (2 * y + 1) % (2 * gh)) :
    x % gh = y % gh := by
  have hx : (2 * x + 1) % (2 * gh) = 2 * (x % gh) + 1 := by
    have h1 := Nat.div_add_mod x gh
    have h2 : 2 * x + 1 = (2 * gh) * (x / gh) + (2 * (x % gh) + 1) := by
      rw [Nat.mul_assoc 2 gh]; omega
    have hlt : 2 * (x % gh) + 1 < 2 * gh := by
      have := Nat.mod_lt x hgh
      omega
    rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hy : (2 * y + 1) % (2 * gh) = 2 * (y % gh) + 1 := by
    have h1 := Nat.div_add_mod y gh
    have h2 : 2 * y + 1 = (2 * gh) * (y / gh) + (2 * (y % gh) + 1) := by
      rw [Nat.mul_assoc 2 gh]; omega
    have hlt : 2 * (y % gh) + 1 < 2 * gh := by
      have := Nat.mod_lt y hgh
      omega
    rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  omega

private theorem mul_rearr_5 (a f g m : Nat) :
    a * f * (2 * g * m) = m * (2 * a * (g * f)) := by
  rw [Nat.mul_comm (2 * g) m, ← Nat.mul_assoc, Nat.mul_comm (a * f) m]
  simp only [Nat.mul_assoc]
  rw [Nat.mul_left_comm f 2, Nat.mul_left_comm a 2, Nat.mul_comm f g]

theorem parity_dual_covering_ineq
    (Core BoxRest TailRest : List (Nat × Nat)) (Lh M a b : Nat)
    (hLh : 0 < Lh)
    (hLM : 2 * Lh ∣ M)
    (hcov : IsCoveringSystem (Core ++ BoxRest ++ TailRest))
    (hCoreDvd : ∀ p ∈ Core, p.2 ∣ 2 * Lh)
    (hBoxEven : ∀ p ∈ BoxRest, p.2 % 2 = 0)
    (hDvdM : ∀ p ∈ BoxRest ++ TailRest, p.2 ∣ M) :
    let L := 2 * Lh
    let E0 := uncovList Core Lh 0
    let E1 := uncovList Core Lh 1
    M * (a * E0.length + b * E1.length) ≤
      sumNat (BoxRest.map (fun p =>
        let g := Nat.gcd p.2 L
        (M / p.2) * Nat.max (2 * a * mxVal E0 g) (2 * b * mxVal E1 g))) +
      L * Nat.max a b * sumNat (TailRest.map (fun p => M / p.2)) := by
  intro L E0 E1
  have hLpos : 0 < L := by omega
  let wt : Nat → Nat := fun n =>
    if coveredBy Core n then 0 else if n % 2 = 0 then a else b
  -- Step 1: Exact total weight over [0, M)
  have hQ : M = (M / L) * L := by
    have := Nat.mul_div_cancel' hLM
    rw [Nat.mul_comm] at this
    exact this.symm
  have hwt_per : ∀ q r, wt (q * L + r) = wt r := by
    intro q r
    simp only [wt, coveredBy_add_mul Core L q r hCoreDvd]
    have hpar : (q * L + r) % 2 = r % 2 := by
      show (q * (2 * Lh) + r) % 2 = r % 2
      have : q * (2 * Lh) + r = 2 * (q * Lh) + r := by
        rw [Nat.mul_left_comm]
      rw [this, Nat.mul_add_mod]
    rw [hpar]
  have hwt_L : sumNat ((List.range L).map wt) = a * E0.length + b * E1.length := by
    show sumNat ((List.range (2 * Lh)).map wt) = a * E0.length + b * E1.length
    rw [sumNat_range_two_mul]
    have h0 : sumNat ((List.range Lh).map (fun x => wt (2 * x))) = a * E0.length := by
      have heq : ∀ x ∈ List.range Lh,
          wt (2 * x) = if !coveredBy Core (2 * x + 0) then a else 0 := by
        intro x _
        simp only [wt, Nat.add_zero]
        have h2x : (2 * x) % 2 = 0 := by omega
        cases hcb : coveredBy Core (2 * x) <;> simp [h2x]
      rw [sumNat_map_eq _ _ _ heq, sumNat_filter_ite]
      rfl
    have h1 : sumNat ((List.range Lh).map (fun x => wt (2 * x + 1))) = b * E1.length := by
      have heq : ∀ x ∈ List.range Lh,
          wt (2 * x + 1) = if !coveredBy Core (2 * x + 1) then b else 0 := by
        intro x _
        simp only [wt]
        have h2x1 : (2 * x + 1) % 2 = 1 := by omega
        cases hcb : coveredBy Core (2 * x + 1) <;> simp [h2x1]
      rw [sumNat_map_eq _ _ _ heq, sumNat_filter_ite]
      rfl
    rw [h0, h1]
  have htotal : L * sumNat ((List.range M).map wt) = M * (a * E0.length + b * E1.length) := by
    calc L * sumNat ((List.range M).map wt)
        = L * sumNat ((List.range ((M / L) * L)).map wt) := by rw [← hQ]
      _ = L * sumNat ((List.range (M / L)).map (fun q =>
            sumNat ((List.range L).map (fun r => wt (q * L + r))))) := by rw [sumNat_range_mul]
      _ = L * sumNat ((List.range (M / L)).map (fun _ => a * E0.length + b * E1.length)) := by
            congr 1
            apply sumNat_map_eq
            intro q _
            rw [sumNat_map_eq _ wt _ (fun r _ => hwt_per q r), hwt_L]
      _ = L * ((a * E0.length + b * E1.length) * (M / L)) := by
            rw [sumNat_map_const, List.length_range]
      _ = (L * (M / L)) * (a * E0.length + b * E1.length) := by
            rw [Nat.mul_comm (a * E0.length + b * E1.length), ← Nat.mul_assoc L]
      _ = M * (a * E0.length + b * E1.length) := by
            rw [Nat.mul_div_cancel' hLM]
  -- Step 2: Covering upper bound
  have hcov_le :
      sumNat ((List.range M).map wt) ≤
      sumNat (BoxRest.map (fun p =>
        sumNat ((List.range M).map (fun n => if n % p.2 = p.1 % p.2 then wt n else 0)))) +
      sumNat (TailRest.map (fun p =>
        sumNat ((List.range M).map (fun n => if n % p.2 = p.1 % p.2 then wt n else 0)))) := by
    rw [← sumNat_append, ← List.map_append, ← sumNat_map_swap]
    apply sumNat_map_le
    intro n _
    cases hcb : coveredBy Core n with
    | true =>
      simp only [wt, hcb, ite_true]
      exact Nat.zero_le _
    | false =>
      obtain ⟨p, hpAll, hpm⟩ := hcov.2.2 n
      have hpRest : p ∈ BoxRest ++ TailRest := by
        rcases List.mem_append.mp hpAll with hCB | hT
        · rcases List.mem_append.mp hCB with hC | hB
          · have htrue : coveredBy Core n = true :=
              List.any_eq_true.mpr ⟨p, hC, decide_eq_true hpm⟩
            rw [hcb] at htrue
            cases htrue
          · exact List.mem_append.mpr (Or.inl hB)
        · exact List.mem_append.mpr (Or.inr hT)
      have hle := le_sumNat_map_of_mem
        (fun q : Nat × Nat => if n % q.2 = q.1 % q.2 then wt n else 0) hpRest
      simpa [hpm] using hle
  -- Step 3: Tail bound
  have htail_le :
      L * sumNat (TailRest.map (fun p =>
        sumNat ((List.range M).map (fun n => if n % p.2 = p.1 % p.2 then wt n else 0)))) ≤
      L * Nat.max a b * sumNat (TailRest.map (fun p => M / p.2)) := by
    rw [← sumNat_map_mul_left L, ← sumNat_map_mul_left (L * Nat.max a b)]
    apply sumNat_map_le
    intro p hpT
    have hpAll : p ∈ Core ++ BoxRest ++ TailRest := List.mem_append.mpr (Or.inr hpT)
    have hpPos : 0 < p.2 := hcov.1 p hpAll
    have hpM : p.2 ∣ M := hDvdM p (List.mem_append.mpr (Or.inr hpT))
    rw [Nat.mul_assoc L]
    apply Nat.mul_le_mul_left L
    have h1 :
        sumNat ((List.range M).map (fun n => if n % p.2 = p.1 % p.2 then wt n else 0)) ≤
        sumNat ((List.range M).map (fun n =>
          if decide (n % p.2 = p.1 % p.2) then Nat.max a b else 0)) := by
      apply sumNat_map_le
      intro n _
      by_cases hmod : n % p.2 = p.1 % p.2
      · simp only [hmod, ite_true, decide_true, wt]
        cases coveredBy Core n with
        | true => simp
        | false =>
          by_cases h2 : n % 2 = 0
          · simp [h2, Nat.le_max_left]
          · simp [h2, Nat.le_max_right]
      · simp [hmod]
    rw [sumNat_filter_ite] at h1
    have h2 : ((List.range M).filter (fun n => decide (n % p.2 = p.1 % p.2))).length ≤ M / p.2 := by
      apply length_filter_spaced_le M p.2 _ hpM
      intro x y _ _ hx hy hxy
      exact dvd_sub_of_mod_eq (Nat.le_of_lt hxy)
        ((of_decide_eq_true hx).trans (of_decide_eq_true hy).symm)
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ h2)
  -- Step 4: Box bound
  have hbox_le :
      L * sumNat (BoxRest.map (fun p =>
        sumNat ((List.range M).map (fun n => if n % p.2 = p.1 % p.2 then wt n else 0)))) ≤
      sumNat (BoxRest.map (fun p =>
        let g := Nat.gcd p.2 L
        (M / p.2) * Nat.max (2 * a * mxVal E0 g) (2 * b * mxVal E1 g))) := by
    rw [← sumNat_map_mul_left]
    apply sumNat_map_le
    intro p hpB
    have hpAll : p ∈ Core ++ BoxRest ++ TailRest :=
      List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hpB)))
    have hmPos : 0 < p.2 := hcov.1 p hpAll
    have hmEven : p.2 % 2 = 0 := hBoxEven p hpB
    have hmM : p.2 ∣ M := hDvdM p (List.mem_append.mpr (Or.inl hpB))
    let m := p.2
    let r := p.1 % m
    let g := Nat.gcd m L
    let gh := g / 2
    let K := Nat.lcm m L
    have hg_even : 2 ∣ g := gcd_even_of_even hmEven (by omega)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left L hmPos
    have hg_eq : g = 2 * gh := (Nat.mul_div_cancel' hg_even).symm
    have hgh_pos : 0 < gh := by omega
    have hKM : K ∣ M := Nat.lcm_dvd hmM hLM
    have hKpos : 0 < K := by
      have hKg := Nat.gcd_mul_lcm m L
      have hmL : 0 < m * L := Nat.mul_pos hmPos hLpos
      show 0 < Nat.lcm m L
      cases hK : Nat.lcm m L with
      | zero => rw [hK] at hKg; simp at hKg; omega
      | succ _ => omega
    have hLMK : L * (M / K) = 2 * gh * (M / m) := by
      rw [← hg_eq]
      exact mul_div_lcm_eq M m L hmPos hLpos hmM hLM
    have hg_dvd_m : g ∣ m := Nat.gcd_dvd_left m L
    have hg_dvd_L : g ∣ L := Nat.gcd_dvd_right m L
    -- Helper bound: for fixed target residue t, at most M / K hits in [0, M)
    have hhit_t : ∀ t : Nat,
        ((List.range M).filter (fun n => decide (n % m = r) && decide (n % L = t))).length ≤ M / K := by
      intro t
      apply length_filter_spaced_le M K _ hKM
      intro n1 n2 _ _ h1 h2 hlt
      have h1' := Bool.and_eq_true_iff.mp h1
      have h2' := Bool.and_eq_true_iff.mp h2
      have hm_d : m ∣ (n2 - n1) :=
        dvd_sub_of_mod_eq (Nat.le_of_lt hlt)
          ((of_decide_eq_true h1'.1).trans (of_decide_eq_true h2'.1).symm)
      have hL_d : L ∣ (n2 - n1) :=
        dvd_sub_of_mod_eq (Nat.le_of_lt hlt)
          ((of_decide_eq_true h1'.2).trans (of_decide_eq_true h2'.2).symm)
      exact Nat.lcm_dvd hm_d hL_d
    have hr_cases : r % 2 = 0 ∨ r % 2 = 1 := by omega
    rcases hr_cases with hr0 | hr1
    · -- Even congruence: all hits are even
      let c := (r / 2) % gh
      let F0 := E0.filter (fun x => x % gh == c)
      have hpt : ∀ n ∈ List.range M,
          (if n % m = r then wt n else 0) ≤
          sumNat (F0.map (fun x =>
            if decide (n % m = r) && decide (n % L = 2 * x) then a else 0)) := by
        intro n _
        by_cases hnm : n % m = r
        · cases hcb : coveredBy Core n with
          | true => simp [hnm, wt, hcb]
          | false =>
            have hn_even : n % 2 = 0 := by
              have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero hmEven
              have := mod_mod_of_dvd n m 2 h2m
              rw [hnm] at this
              omega
            have hwt_eq : wt n = a := by simp [wt, hcb, hn_even]
            simp only [hnm, ite_true, hwt_eq]
            let x := (n % L) / 2
            have hnL_even : (n % L) % 2 = 0 := by
              have := mod_mod_of_dvd n L 2 (by exact ⟨Lh, rfl⟩)
              omega
            have hnL_eq : n % L = 2 * x := by omega
            have hx_lt : x < Lh := by
              have := Nat.mod_lt n hLpos
              omega
            have hx_uncov : coveredBy Core (2 * x + 0) = false := by
              rw [Nat.add_zero, ← hnL_eq, coveredBy_mod Core L n hCoreDvd, hcb]
            have hxE0 : x ∈ E0 := by
              exact List.mem_filter.mpr ⟨List.mem_range.mpr hx_lt, by simpa [Nat.add_zero] using hx_uncov⟩
            have hx_mod : x % gh = c := by
              have hng1 : (n % m) % g = n % g := mod_mod_of_dvd n m g hg_dvd_m
              have hng2 : (n % L) % g = n % g := mod_mod_of_dvd n L g hg_dvd_L
              have h2x_eq : (2 * x) % (2 * gh) = (2 * (r / 2)) % (2 * gh) := by
                have hr_eq : 2 * (r / 2) = r := by omega
                rw [hr_eq, ← hg_eq, ← hnL_eq, hng2, ← hng1, hnm]
              exact mod_half_eq_of_even_mod_eq h2x_eq
            have hxF0 : x ∈ F0 := List.mem_filter.mpr ⟨hxE0, by simp [hx_mod]⟩
            have hle := le_sumNat_map_of_mem
              (fun y => if decide (n % m = r) && decide (n % L = 2 * y) then a else 0) hxF0
            simpa [hnm, hnL_eq] using hle
        · simp [hnm]
      have hsum_le :
          sumNat ((List.range M).map (fun n => if n % m = r then wt n else 0)) ≤
          a * F0.length * (M / K) := by
        calc sumNat ((List.range M).map (fun n => if n % m = r then wt n else 0))
            ≤ sumNat ((List.range M).map (fun n =>
                sumNat (F0.map (fun x =>
                  if decide (n % m = r) && decide (n % L = 2 * x) then a else 0)))) :=
              sumNat_map_le _ _ _ hpt
          _ = sumNat (F0.map (fun x =>
                sumNat ((List.range M).map (fun n =>
                  if decide (n % m = r) && decide (n % L = 2 * x) then a else 0)))) :=
              sumNat_map_swap _ _ _
          _ ≤ sumNat (F0.map (fun _ => a * (M / K))) := by
              apply sumNat_map_le
              intro x _
              rw [sumNat_filter_ite]
              exact Nat.mul_le_mul_left a (hhit_t (2 * x))
          _ = a * (M / K) * F0.length := sumNat_map_const _ _
          _ = a * F0.length * (M / K) := by
              rw [Nat.mul_assoc, Nat.mul_comm (M / K), ← Nat.mul_assoc]
      have hF0_le : F0.length ≤ maxHit E0 gh := maxHit_ge E0 gh c (Nat.mod_lt _ hgh_pos)
      calc L * sumNat ((List.range M).map (fun n => if n % m = r then wt n else 0))
          ≤ L * (a * F0.length * (M / K)) := Nat.mul_le_mul_left L hsum_le
        _ = a * F0.length * (L * (M / K)) := by
              rw [Nat.mul_left_comm L (a * F0.length)]
        _ = a * F0.length * (2 * gh * (M / m)) := by rw [hLMK]
        _ = (M / m) * (2 * a * (gh * F0.length)) := mul_rearr_5 a F0.length gh (M / m)
        _ ≤ (M / m) * (2 * a * (gh * maxHit E0 gh)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hF0_le))
        _ ≤ (M / m) * Nat.max (2 * a * mxVal E0 g) (2 * b * mxVal E1 g) :=
              Nat.mul_le_mul_left _ (Nat.le_max_left _ _)
    · -- Odd congruence: all hits are odd
      let c := (r / 2) % gh
      let F1 := E1.filter (fun x => x % gh == c)
      have hpt : ∀ n ∈ List.range M,
          (if n % m = r then wt n else 0) ≤
          sumNat (F1.map (fun x =>
            if decide (n % m = r) && decide (n % L = 2 * x + 1) then b else 0)) := by
        intro n _
        by_cases hnm : n % m = r
        · cases hcb : coveredBy Core n with
          | true => simp [hnm, wt, hcb]
          | false =>
            have hn_odd : n % 2 = 1 := by
              have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero hmEven
              have := mod_mod_of_dvd n m 2 h2m
              rw [hnm] at this
              omega
            have hwt_eq : wt n = b := by simp [wt, hcb, hn_odd]
            simp only [hnm, ite_true, hwt_eq]
            let x := (n % L) / 2
            have hnL_odd : (n % L) % 2 = 1 := by
              have := mod_mod_of_dvd n L 2 (by exact ⟨Lh, rfl⟩)
              omega
            have hnL_eq : n % L = 2 * x + 1 := by omega
            have hx_lt : x < Lh := by
              have := Nat.mod_lt n hLpos
              omega
            have hx_uncov : coveredBy Core (2 * x + 1) = false := by
              rw [← hnL_eq, coveredBy_mod Core L n hCoreDvd, hcb]
            have hxE1 : x ∈ E1 := by
              exact List.mem_filter.mpr ⟨List.mem_range.mpr hx_lt, by simp [hx_uncov]⟩
            have hx_mod : x % gh = c := by
              have hng1 : (n % m) % g = n % g := mod_mod_of_dvd n m g hg_dvd_m
              have hng2 : (n % L) % g = n % g := mod_mod_of_dvd n L g hg_dvd_L
              have h2x_eq : (2 * x + 1) % (2 * gh) = (2 * (r / 2) + 1) % (2 * gh) := by
                have hr_eq : 2 * (r / 2) + 1 = r := by omega
                rw [hr_eq, ← hg_eq, ← hnL_eq, hng2, ← hng1, hnm]
              exact mod_half_eq_of_odd_mod_eq hgh_pos h2x_eq
            have hxF1 : x ∈ F1 := List.mem_filter.mpr ⟨hxE1, by simp [hx_mod]⟩
            have hle := le_sumNat_map_of_mem
              (fun y => if decide (n % m = r) && decide (n % L = 2 * y + 1) then b else 0) hxF1
            simpa [hnm, hnL_eq] using hle
        · simp [hnm]
      have hsum_le :
          sumNat ((List.range M).map (fun n => if n % m = r then wt n else 0)) ≤
          b * F1.length * (M / K) := by
        calc sumNat ((List.range M).map (fun n => if n % m = r then wt n else 0))
            ≤ sumNat ((List.range M).map (fun n =>
                sumNat (F1.map (fun x =>
                  if decide (n % m = r) && decide (n % L = 2 * x + 1) then b else 0)))) :=
              sumNat_map_le _ _ _ hpt
          _ = sumNat (F1.map (fun x =>
                sumNat ((List.range M).map (fun n =>
                  if decide (n % m = r) && decide (n % L = 2 * x + 1) then b else 0)))) :=
              sumNat_map_swap _ _ _
          _ ≤ sumNat (F1.map (fun _ => b * (M / K))) := by
              apply sumNat_map_le
              intro x _
              rw [sumNat_filter_ite]
              exact Nat.mul_le_mul_left b (hhit_t (2 * x + 1))
          _ = b * (M / K) * F1.length := sumNat_map_const _ _
          _ = b * F1.length * (M / K) := by
              rw [Nat.mul_assoc, Nat.mul_comm (M / K), ← Nat.mul_assoc]
      have hF1_le : F1.length ≤ maxHit E1 gh := maxHit_ge E1 gh c (Nat.mod_lt _ hgh_pos)
      calc L * sumNat ((List.range M).map (fun n => if n % m = r then wt n else 0))
          ≤ L * (b * F1.length * (M / K)) := Nat.mul_le_mul_left L hsum_le
        _ = b * F1.length * (L * (M / K)) := by
              rw [Nat.mul_left_comm L (b * F1.length)]
        _ = b * F1.length * (2 * gh * (M / m)) := by rw [hLMK]
        _ = (M / m) * (2 * b * (gh * F1.length)) := mul_rearr_5 b F1.length gh (M / m)
        _ ≤ (M / m) * (2 * b * (gh * maxHit E1 gh)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hF1_le))
        _ ≤ (M / m) * Nat.max (2 * a * mxVal E0 g) (2 * b * mxVal E1 g) :=
              Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
  -- Combine Steps 1-4
  have hmul := Nat.mul_le_mul_left L hcov_le
  rw [htotal, Nat.mul_add L] at hmul
  exact Nat.le_trans hmul (Nat.add_le_add hbox_le htail_le)

/-! ## Section 6: Theorem 6 (Unconditional 7-Smooth Non-Existence) -/

private def box7Wits : List (List (List Nat)) := [
  [
    [0, 3, 3, 3, 0, 0, 0, 47, 3, 3, 3, 3, 0, 17, 0, 0],
    [0, 0, 5, 29, 0, 0, 0, 41, 0, 0, 0, 23, 0, 59, 11, 173],
    [0, 0, 0, 5, 7, 0, 11, 0, 11, 23, 0, 0, 0, 19, 0, 79],
    [5, 0, 0, 0, 0, 31, 101, 37, 7, 13, 83, 61, 43, 0, 113, 433],
    [0, 5, 17, 181, 0, 53, 19, 17, 0, 0, 11, 1123, 7, 229, 13, 37],
    [0, 41, 5, 13, 11, 0, 23, 0, 29, 17, 0, 0, 79, 0, 17, 0]
  ],
  [
    [0, 0, 0, 0, 3, 3, 3, 3, 0, 0, 13, 0, 3, 3, 3, 3],
    [0, 5, 19, 23, 0, 0, 17, 11, 7, 11, 61, 17, 19, 0, 31, 13],
    [0, 11, 5, 53, 0, 13, 0, 29, 17, 0, 0, 0, 7, 17, 23, 0],
    [0, 0, 67, 5, 0, 19, 47, 0, 37, 41, 13, 11, 23, 11, 139, 31],
    [5, 0, 0, 11, 0, 11, 163, 0, 0, 0, 73, 71, 101, 0, 103, 13],
    [7, 5, 0, 0, 0, 13, 0, 43, 19, 0, 0, 19, 0, 83, 2239, 11]
  ],
  [
    [3, 3, 3, 3, 0, 0, 37, 0, 3, 3, 3, 3, 7, 0, 19, 71],
    [5, 13, 11, 0, 11, 29, 0, 0, 0, 0, 0, 131, 0, 0, 29, 0],
    [0, 5, 0, 0, 19, 0, 13, 19, 0, 0, 193, 0, 0, 251, 11, 1597],
    [7, 17, 5, 43, 23, 0, 11, 0, 11, 103, 0, 13, 13, 331, 0, 211],
    [11, 13, 113, 5, 7, 37, 0, 941, 17, 151, 19, 83, 0, 17, 0, 367],
    [5, 31, 0, 23, 0, 0, 13, 0, 7, 0, 11, 59, 11, 31, 43, 47]
  ],
  [
    [0, 0, 5, 11, 3, 3, 3, 3, 0, 0, 17, 0, 3, 3, 3, 3],
    [7, 0, 13, 5, 0, 41, 19, 191, 0, 31, 127, 523, 17, 97, 0, 11],
    [5, 0, 0, 0, 7, 71, 0, 11, 13, 11, 0, 23, 47, 0, 107, 0],
    [0, 5, 0, 71, 0, 0, 53, 179, 7, 19, 31, 1459, 0, 13, 0, 509],
    [0, 43, 5, 0, 0, 0, 29, 223, 0, 337, 349, 11, 7, 11, 587, 29],
    [0, 17, 19, 5, 0, 11, 17, 13, 13, 0, 0, 17, 19, 47, 1697, 19]
  ],
  [
    [3, 3, 3, 3, 7, 19, 0, 0, 3, 3, 3, 3, 0, 0, 13, 43],
    [0, 0, 5, 13, 13, 0, 43, 31, 7, 53, 11, 0, 11, 167, 617, 97],
    [17, 0, 11, 5, 11, 17, 41, 151, 19, 13, 17, 19, 7, 0, 0, 17],
    [5, 23, 0, 0, 29, 0, 0, 89, 0, 0, 59, 1811, 17, 29, 11, 0],
    [0, 5, 107, 13, 13, 257, 11, 0, 11, 0, 769, 3163, 23, 0, 19, 0],
    [7, 29, 5, 163, 59, 127, 0, 0, 31, 13, 29, 0, 0, 61, 0, 15809]
  ],
  [
    [5, 0, 0, 29, 3, 3, 3, 3, 0, 23, 0, 11, 3, 3, 3, 3],
    [0, 5, 97, 11, 31, 11, 0, 0, 0, 0, 19, 101, 0, 43, 109, 0],
    [0, 37, 5, 0, 43, 0, 0, 659, 0, 0, 13, 149, 89, 0, 0, 11],
    [7, 0, 0, 5, 0, 31, 23, 11, 0, 11, 0, 0, 61, 19, 0, 13],
    [5, 11, 389, 67, 7, 13, 47, 239, 29, 53, 17, 137, 149, 73, 0, 17],
    [103, 5, 0, 0, 0, 113, 19, 0, 7, 1523, 13, 11, 17, 11, 107, 73]
  ],
  [
    [3, 3, 3, 3, 0, 0, 11, 17, 3, 3, 3, 3, 0, 47, 23, 0],
    [5, 0, 31, 0, 17, 0, 13, 29, 0, 17, 103, 0, 23, 277, 17, 37],
    [0, 5, 19, 0, 7, 61, 0, 53, 83, 449, 11, 13, 11, 0, 179, 19],
    [0, 13, 5, 31, 11, 73, 0, 271, 7, 0, 0, 23, 0, 137, 47, 31],
    [0, 0, 0, 5, 47, 19, 13, 73, 0, 23, 331, 0, 7, 67, 11, 0],
    [5, 239, 0, 17, 0, 0, 11, 661, 11, 41, 6007, 13, 13, 0, 37, 983]
  ],
  [
    [0, 11, 5, 277, 3, 3, 3, 3, 37, 71, 53, 0, 3, 3, 3, 3],
    [0, 19, 0, 5, 23, 0, 83, 13, 7, 0, 0, 11, 0, 11, 19, 0],
    [5, 127, 17, 11, 41, 11, 509, 17, 0, 191, 113, 29, 7, 13, 167, 0],
    [31, 5, 13, 23, 17, 0, 0, 19, 0, 17, 0, 0, 31, 2297, 17, 11],
    [89, 23, 5, 79, 0, 293, 43, 11, 13, 11, 101, 0, 307, 0, 23, 4787],
    [7, 11, 283, 5, 0, 0, 0, 53, 97, 0, 19, 103, 23, 13, 0, 139]
  ],
  [
    [3, 3, 3, 3, 13, 0, 0, 163, 3, 3, 3, 3, 7, 17, 11, 281],
    [29, 0, 5, 251, 0, 37, 11, 0, 11, 13, 0, 43, 101, 229, 1693, 73],
    [11, 0, 43, 5, 0, 0, 19, 47, 0, 431, 0, 0, 0, 37, 13, 1553],
    [5, 0, 439, 13, 13, 41, 29, 823, 0, 83, 11, 0, 11, 0, 0, 29],
    [67, 5, 11, 131, 7, 0, 23, 17, 139, 13, 0, 0, 0, 43, 0, 71],
    [83, 853, 5, 29, 17, 0, 241, 59, 7, 17, 97, 31, 0, 0, 11, 0]
  ]
]

private def enumRow (i b : Nat) : List Nat :=
  (List.range 4).flatMap fun c =>
  (List.range 4).map fun d =>
    2 ^ (i + 1) * 3 ^ b * 5 ^ c * 7 ^ d

private def checkRow (i b : Nat) (wrow : List Nat) : Bool :=
  let erow := enumRow i b
  (erow.length == wrow.length) &&
  (erow.zip wrow).all fun p =>
    decide (p.1 < 4) || decide (p.2 = 0) ||
      (decide (1 < p.2) && decide (p.2 < p.1 + 1) && decide ((p.1 + 1) % p.2 = 0))

private def checkSub (i : Nat) (wsub : List (List Nat)) : Bool :=
  (wsub.length == 6) &&
  ((List.range 6).zip wsub).all fun p => checkRow i p.1 p.2

private def checkBox7Cert : Bool :=
  (box7Wits.length == 9) &&
  ((List.range 9).zip box7Wits).all fun p => checkSub p.1 p.2

private theorem checkBox7Cert_true : checkBox7Cert = true := by decide

private def validBox7 : List Nat :=
  ((List.range 9).zip box7Wits).flatMap fun pi =>
  ((List.range 6).zip pi.2).flatMap fun pb =>
  ((enumRow pi.1 pb.1).zip pb.2).filterMap fun p =>
    if decide (4 ≤ p.1) && decide (p.2 = 0) then some p.1 else none

private theorem mem_zip_of_mem_left {α β : Type} :
    ∀ {xs : List α} {ys : List β} {x : α},
      xs.length = ys.length → x ∈ xs → ∃ y, (x, y) ∈ xs.zip ys
  | [], [], _, _, h => nomatch h
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | x' :: xs, y' :: ys, x, hlen, hmem => by
    simp only [List.length_cons] at hlen
    cases hmem with
    | head => exact ⟨y', List.mem_cons_self ..⟩
    | tail _ h =>
      obtain ⟨y, hy⟩ := mem_zip_of_mem_left (xs := xs) (ys := ys) (by omega) h
      exact ⟨y, List.mem_cons_of_mem _ hy⟩

private theorem box7_classification (n : Nat)
    (hbox : InEven7Box 10 6 4 4 n) (h273 : IsErdos273Modulus n) :
    n ∈ validBox7 := by
  obtain ⟨a, b, c, d, ha1, ha10, hb6, hc4, hd4, rfl⟩ := hbox
  have hcert := Bool.and_eq_true_iff.mp checkBox7Cert_true
  have hlen9 : (List.range 9).length = box7Wits.length := by
    rw [List.length_range]
    exact (beq_iff_eq.mp hcert.1).symm
  have hi_mem : a - 1 ∈ List.range 9 := List.mem_range.mpr (by omega)
  obtain ⟨wsub, hwsub⟩ := mem_zip_of_mem_left hlen9 hi_mem
  have hsub_ok := List.all_eq_true.mp hcert.2 (a - 1, wsub) hwsub
  have hsub_p := Bool.and_eq_true_iff.mp hsub_ok
  have hlen6 : (List.range 6).length = wsub.length := by
    rw [List.length_range]
    exact (beq_iff_eq.mp hsub_p.1).symm
  obtain ⟨wrow, hwrow⟩ := mem_zip_of_mem_left hlen6 (List.mem_range.mpr hb6)
  have hrow_ok := List.all_eq_true.mp hsub_p.2 (b, wrow) hwrow
  have hrow_p := Bool.and_eq_true_iff.mp hrow_ok
  have hlenR : (enumRow (a - 1) b).length = wrow.length := beq_iff_eq.mp hrow_p.1
  have hn_row : 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d ∈ enumRow (a - 1) b := by
    unfold enumRow
    refine List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc4, ?_⟩
    refine List.mem_map.mpr ⟨d, List.mem_range.mpr hd4, ?_⟩
    have ha_eq : a - 1 + 1 = a := by omega
    rw [ha_eq]
  obtain ⟨wit, hwit⟩ := mem_zip_of_mem_left hlenR hn_row
  have hchk := List.all_eq_true.mp hrow_p.2 (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d, wit) hwit
  have hwit0 : wit = 0 := by
    rcases Bool.or_eq_true_iff.mp hchk with hlt4_or_0 | hcomp
    · rcases Bool.or_eq_true_iff.mp hlt4_or_0 with hlt4 | h0
      · have : 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d < 4 := of_decide_eq_true hlt4
        have := h273.1
        omega
      · exact of_decide_eq_true h0
    · have hp1 := Bool.and_eq_true_iff.mp hcomp
      have hp2 := Bool.and_eq_true_iff.mp hp1.1
      have hgt1 : 1 < wit := of_decide_eq_true hp2.1
      have hltp : wit < 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d + 1 := of_decide_eq_true hp2.2
      have hmod0 : (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d + 1) % wit = 0 := of_decide_eq_true hp1.2
      have hdvd : wit ∣ (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d + 1) := Nat.dvd_of_mod_eq_zero hmod0
      rcases h273.2.2 wit hdvd with h1 | h2 <;> omega
  unfold validBox7
  refine List.mem_flatMap.mpr ⟨(a - 1, wsub), hwsub, ?_⟩
  refine List.mem_flatMap.mpr ⟨(b, wrow), hwrow, ?_⟩
  refine List.mem_filterMap.mpr ⟨(2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d, wit), hwit, ?_⟩
  have h4 : 4 ≤ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := h273.1
  simp [h4, hwit0]

private def Dscale : Nat := 1000000

private def qCeil (m : Nat) : Nat := (Dscale + m - 1) / m

private theorem scale_div_le (M m : Nat) (hm : 0 < m) (hdvd : m ∣ M) :
    Dscale * (M / m) ≤ qCeil m * M := by
  have hq : Dscale ≤ m * qCeil m := by
    unfold qCeil
    have h1 := Nat.div_add_mod (Dscale + m - 1) m
    have h2 : (Dscale + m - 1) % m < m := Nat.mod_lt _ hm
    omega
  calc Dscale * (M / m)
      ≤ (m * qCeil m) * (M / m) := Nat.mul_le_mul_right _ hq
    _ = qCeil m * (m * (M / m)) := by
          rw [Nat.mul_comm m (qCeil m), Nat.mul_assoc]
    _ = qCeil m * M := by rw [Nat.mul_div_cancel' hdvd]

private def rowBucketSum (g i b : Nat) (wrow : List Nat) : Nat :=
  sumNat (((enumRow i b).zip wrow).map fun p =>
    if decide (4 ≤ p.1) && decide (p.2 = 0) then
      if Nat.gcd p.1 60 = g then qCeil p.1 else 0
    else 0)

private def subBucketSum (g i : Nat) (wsub : List (List Nat)) : Nat :=
  sumNat (((List.range 6).zip wsub).map fun p => rowBucketSum g i p.1 p.2)

private def bucketSum (g : Nat) : Nat :=
  sumNat (((List.range 9).zip box7Wits).map fun p => subBucketSum g p.1 p.2)

private theorem validBox7_bucket_eq (g : Nat) :
    sumNat (validBox7.map (fun m => if Nat.gcd m 60 = g then qCeil m else 0)) = bucketSum g := by
  unfold validBox7 bucketSum subBucketSum rowBucketSum
  rw [sumNat_flatMap]
  apply sumNat_map_eq
  intro pi _
  rw [sumNat_flatMap]
  apply sumNat_map_eq
  intro pb _
  rw [sumNat_filterMap_ite]

private theorem bucketSum_vals :
    bucketSum 2 = 0 ∧ bucketSum 4 = 369435 ∧ bucketSum 6 = 266413 ∧
    bucketSum 10 = 120421 ∧ bucketSum 12 = 167090 ∧ bucketSum 20 = 46100 ∧
    bucketSum 30 = 55309 ∧ bucketSum 60 = 39218 := by
  decide

private theorem validBox7_weighted_sum (w : Nat → Nat) :
    sumNat (validBox7.map (fun m => qCeil m * w (Nat.gcd m 60))) =
    bucketSum 2 * w 2 + bucketSum 4 * w 4 + bucketSum 6 * w 6 + bucketSum 10 * w 10 +
    bucketSum 12 * w 12 + bucketSum 20 * w 20 + bucketSum 30 * w 30 + bucketSum 60 * w 60 := by
  have hmem_even : ∀ m ∈ validBox7, m % 2 = 0 := by
    intro m hm
    unfold validBox7 at hm
    obtain ⟨pi, _, h1⟩ := List.mem_flatMap.mp hm
    obtain ⟨pb, _, h2⟩ := List.mem_flatMap.mp h1
    obtain ⟨p, hpz, hfilt⟩ := List.mem_filterMap.mp h2
    have hm_eq : p.1 = m := by
      cases hcond : (decide (4 ≤ p.1) && decide (p.2 = 0)) <;> simp [hcond] at hfilt
      exact hfilt
    have hmem_row : p.1 ∈ enumRow pi.1 pb.1 := (List.of_mem_zip hpz).1
    unfold enumRow at hmem_row
    obtain ⟨c, _, h3⟩ := List.mem_flatMap.mp hmem_row
    obtain ⟨d, _, h4⟩ := List.mem_map.mp h3
    rw [← hm_eq, ← h4]
    have h2pow : 2 ^ (pi.1 + 1) = 2 * 2 ^ pi.1 := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [h2pow]
    simp only [Nat.mul_assoc]
    exact Nat.mul_mod_right 2 _
  have hgcd_cases : ∀ m, m % 2 = 0 →
      Nat.gcd m 60 = 2 ∨ Nat.gcd m 60 = 4 ∨ Nat.gcd m 60 = 6 ∨ Nat.gcd m 60 = 10 ∨
      Nat.gcd m 60 = 12 ∨ Nat.gcd m 60 = 20 ∨ Nat.gcd m 60 = 30 ∨ Nat.gcd m 60 = 60 := by
    intro m hm
    have hd60 : Nat.gcd m 60 ∣ 60 := Nat.gcd_dvd_right m 60
    have hd2 : 2 ∣ Nat.gcd m 60 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hm) (by decide)
    have hle : Nat.gcd m 60 ≤ 60 := Nat.le_of_dvd (by omega) hd60
    have hmod60 : 60 % Nat.gcd m 60 = 0 := Nat.mod_eq_zero_of_dvd hd60
    have hmod2 : Nat.gcd m 60 % 2 = 0 := Nat.mod_eq_zero_of_dvd hd2
    have hpos : 0 < Nat.gcd m 60 := Nat.gcd_pos_of_pos_right m (by omega)
    have hcheck :
        (List.range 61).all (fun g =>
          decide (g = 0 ∨ 60 % g ≠ 0 ∨ g % 2 ≠ 0 ∨
            g = 2 ∨ g = 4 ∨ g = 6 ∨ g = 10 ∨ g = 12 ∨ g = 20 ∨ g = 30 ∨ g = 60)) = true := by
      decide
    have hmem := List.all_eq_true.mp hcheck (Nat.gcd m 60) (List.mem_range.mpr (by omega))
    have hor := of_decide_eq_true hmem
    rcases hor with h0 | h60' | h2' | hrest
    · omega
    · exact False.elim (h60' hmod60)
    · exact False.elim (h2' hmod2)
    · exact hrest
  have hpt : ∀ m ∈ validBox7,
      qCeil m * w (Nat.gcd m 60) =
      (if Nat.gcd m 60 = 2 then qCeil m else 0) * w 2 +
      (if Nat.gcd m 60 = 4 then qCeil m else 0) * w 4 +
      (if Nat.gcd m 60 = 6 then qCeil m else 0) * w 6 +
      (if Nat.gcd m 60 = 10 then qCeil m else 0) * w 10 +
      (if Nat.gcd m 60 = 12 then qCeil m else 0) * w 12 +
      (if Nat.gcd m 60 = 20 then qCeil m else 0) * w 20 +
      (if Nat.gcd m 60 = 30 then qCeil m else 0) * w 30 +
      (if Nat.gcd m 60 = 60 then qCeil m else 0) * w 60 := by
    intro m hm
    rcases hgcd_cases m (hmem_even m hm) with h | h | h | h | h | h | h | h <;> simp [h]
  rw [sumNat_map_eq _ _ _ hpt]
  simp only [sumNat_map_add, sumNat_map_mul_right, validBox7_bucket_eq]

private theorem tail_scaled_bound (T : List Nat) (M : Nat)
    (hnd : T.Nodup)
    (hmem : ∀ n ∈ T, n % 2 = 0 ∧ IsSevenSmooth n ∧ ¬ InEven7Box 10 6 4 4 n)
    (hdvd : ∀ n ∈ T, n ∣ M) :
    Dscale * sumNat (T.map (fun n => M / n)) ≤ 11685 * M := by
  have hraw := seven_smooth_box_tail_bound T M hnd hmem hdvd
  let den := 16 * 2 ^ 10 * 3 ^ 6 * 5 ^ 4 * 7 ^ 4
  let num := 35 * (2 * 3 ^ 6 * 5 ^ 4 * 7 ^ 4 + 2 ^ 10 * 5 ^ 4 * 7 ^ 4 +
                   2 ^ 10 * 3 ^ 6 * 7 ^ 4 + 2 ^ 10 * 3 ^ 6 * 5 ^ 4)
  have hden_pos : 0 < den := by decide
  have hnum_le : Dscale * num ≤ 11685 * den := by decide
  have h1 : den * (Dscale * sumNat (T.map (fun n => M / n))) ≤ den * (11685 * M) := by
    calc den * (Dscale * sumNat (T.map (fun n => M / n)))
        = Dscale * (den * sumNat (T.map (fun n => M / n))) := Nat.mul_left_comm _ _ _
      _ ≤ Dscale * (num * M) := by
            apply Nat.mul_le_mul_left Dscale
            have hR : 35 * M * (2 * 3 ^ 6 * 5 ^ 4 * 7 ^ 4 + 2 ^ 10 * 5 ^ 4 * 7 ^ 4 +
                                2 ^ 10 * 3 ^ 6 * 7 ^ 4 + 2 ^ 10 * 3 ^ 6 * 5 ^ 4) = num * M := by
              show 35 * M * _ = 35 * _ * M
              rw [Nat.mul_right_comm]
            rw [← hR]
            exact hraw
      _ = (Dscale * num) * M := (Nat.mul_assoc _ _ _).symm
      _ ≤ (11685 * den) * M := Nat.mul_le_mul_right M hnum_le
      _ = den * (11685 * M) := by
            rw [Nat.mul_comm 11685 den, Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_left h1 hden_pos

private def lcmList : List Nat → Nat
  | [] => 1
  | x :: xs => Nat.lcm x (lcmList xs)

private theorem dvd_lcmList {x : Nat} {xs : List Nat} (hx : x ∈ xs) : x ∣ lcmList xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [lcmList]
    cases hx with
    | head => exact Nat.dvd_lcm_left _ _
    | tail _ h => exact Nat.dvd_trans (ih h) (Nat.dvd_lcm_right _ _)

private theorem lcmList_pos {xs : List Nat} (hpos : ∀ x ∈ xs, 0 < x) : 0 < lcmList xs := by
  induction xs with
  | nil => simp [lcmList]
  | cons y ys ih =>
    simp only [lcmList]
    have hy : 0 < y := hpos y (List.mem_cons_self ..)
    have hys : 0 < lcmList ys := ih (fun z hz => hpos z (List.mem_cons_of_mem _ hz))
    have hgl := Nat.gcd_mul_lcm y (lcmList ys)
    have hmul : 0 < y * lcmList ys := Nat.mul_pos hy hys
    cases h : Nat.lcm y (lcmList ys) with
    | zero => rw [h] at hgl; simp at hgl; omega
    | succ _ => omega

private def shiftCover (k : Nat) (S : List (Nat × Nat)) : List (Nat × Nat) :=
  S.map (fun p => ((p.1 + p.2 - k % p.2) % p.2, p.2))

private theorem shiftCover_mods (k : Nat) (S : List (Nat × Nat)) :
    (shiftCover k S).map Prod.snd = S.map Prod.snd := by
  unfold shiftCover
  rw [List.map_map]
  rfl

private theorem shiftCover_isCovering (k : Nat) (S : List (Nat × Nat))
    (hcov : IsCoveringSystem S) : IsCoveringSystem (shiftCover k S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hpS, rfl⟩ := List.mem_map.mp hq
    exact hcov.1 p hpS
  · rw [shiftCover_mods]
    exact hcov.2.1
  · intro n
    obtain ⟨p, hpS, hpm⟩ := hcov.2.2 (n + k)
    refine ⟨((p.1 + p.2 - k % p.2) % p.2, p.2), List.mem_map.mpr ⟨p, hpS, rfl⟩, ?_⟩
    have hm : 0 < p.2 := hcov.1 p hpS
    have h1 : (n + k) % p.2 = p.1 % p.2 := hpm
    have h2 : k % p.2 < p.2 := Nat.mod_lt k hm
    have h3 : n % p.2 < p.2 := Nat.mod_lt n hm
    have h4 : p.1 % p.2 < p.2 := Nat.mod_lt p.1 hm
    have h5 : (n % p.2 + k % p.2) % p.2 = p.1 % p.2 := by
      rw [← Nat.add_mod, h1]
    have h6 : ((p.1 + p.2 - k % p.2) % p.2) % p.2 = (p.1 + p.2 - k % p.2) % p.2 := Nat.mod_mod _ _
    rw [h6]
    have h7 : p.1 + p.2 - k % p.2 = p.2 * (p.1 / p.2) + (p.1 % p.2 + p.2 - k % p.2) := by
      have := Nat.div_add_mod p.1 p.2
      omega
    rw [h7, Nat.mul_add_mod]
    have h8 : n % p.2 + k % p.2 < p.2 ∨ p.2 ≤ n % p.2 + k % p.2 := by omega
    rcases h8 with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at h5
      have h9 : p.1 % p.2 + p.2 - k % p.2 = p.2 * 1 + n % p.2 := by omega
      rw [h9, Nat.mul_add_mod, Nat.mod_eq_of_lt h3]
    · have hlt2 : n % p.2 + k % p.2 - p.2 < p.2 := by omega
      have h9 : n % p.2 + k % p.2 = p.2 * 1 + (n % p.2 + k % p.2 - p.2) := by omega
      rw [h9, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2] at h5
      have h10 : p.1 % p.2 + p.2 - k % p.2 = n % p.2 := by omega
      rw [h10, Nat.mod_eq_of_lt h3]

private theorem shiftCover_preserves_prop (k : Nat) (S : List (Nat × Nat)) (P : Nat → Prop)
    (h : ∀ p ∈ S, P p.2) : ∀ q ∈ shiftCover k S, P q.2 := by
  intro q hq
  obtain ⟨p, hpS, rfl⟩ := List.mem_map.mp hq
  exact h p hpS

private theorem mem_validBox7_4 : 4 ∈ validBox7 :=
  box7_classification 4 ⟨2, 0, 0, 0, by omega, by omega, by omega, by omega, by omega, by decide⟩
    ⟨by omega, isPrimeBool_sound 5 (by decide)⟩

private theorem mem_validBox7_6 : 6 ∈ validBox7 :=
  box7_classification 6 ⟨1, 1, 0, 0, by omega, by omega, by omega, by omega, by omega, by decide⟩
    ⟨by omega, isPrimeBool_sound 7 (by decide)⟩

private theorem mem_validBox7_10 : 10 ∈ validBox7 :=
  box7_classification 10 ⟨1, 0, 1, 0, by omega, by omega, by omega, by omega, by omega, by decide⟩
    ⟨by omega, isPrimeBool_sound 11 (by decide)⟩

private theorem nodup_filter_map_snd {S : List (Nat × Nat)} (P : Nat × Nat → Bool)
    (hnd : (S.map Prod.snd).Nodup) :
    ((S.filter P).map Prod.snd).Nodup := by
  induction S with
  | nil => simp
  | cons p ps ih =>
    have hp_not : p.2 ∉ ps.map Prod.snd := (List.nodup_cons.mp hnd).1
    have hnd_ps : (ps.map Prod.snd).Nodup := (List.nodup_cons.mp hnd).2
    cases hP : P p with
    | false =>
      simp only [List.filter_cons, hP]
      exact ih hnd_ps
    | true =>
      simp only [List.filter_cons, hP]
      refine List.nodup_cons.mpr ⟨?_, ih hnd_ps⟩
      intro hmem
      obtain ⟨q, hq, hqm⟩ := List.mem_map.mp hmem
      have hqps : q ∈ ps := (List.mem_filter.mp hq).1
      exact hp_not (List.mem_map.mpr ⟨q, hqps, hqm⟩)

private theorem nodup_append_of_disjoint {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hdisj : ∀ a ∈ xs, a ∉ ys) :
    (xs ++ ys).Nodup := by
  induction xs with
  | nil => simpa using hy
  | cons x xs ih =>
    have hx_not : x ∉ xs := (List.nodup_cons.mp hx).1
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hx).2
    refine List.nodup_cons.mpr ⟨?_, ih hnd_xs (fun a ha => hdisj a (List.mem_cons_of_mem _ ha))⟩
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hx_not h1
    · exact hdisj x (List.mem_cons_self ..) h2

private def inValidBox7Bool (m : Nat) : Bool :=
  validBox7.contains m

private theorem refute_leaf (S Core : List (Nat × Nat)) (excl : List Nat) (a b : Nat)
    (hcov : IsCoveringSystem S)
    (h273 : ∀ p ∈ S, IsErdos273Modulus p.2)
    (hsm : ∀ p ∈ S, IsSevenSmooth p.2)
    (hCoreDvd : ∀ p ∈ Core, p.2 ∣ 60)
    (hCoreNodup : (Core.map Prod.snd).Nodup)
    (hCoreSub : ∀ p ∈ Core, p ∈ S ∧ p.2 ∈ excl)
    (hExclOnly : ∀ p ∈ S, p.2 ∈ excl → p ∈ Core)
    (hExclNodup : excl.Nodup)
    (hExclBox : ∀ m ∈ excl, m ∈ validBox7)
    (hleaf :
      let E0 := uncovList Core 30 0
      let E1 := uncovList Core 30 1
      let w : Nat → Nat := fun g => Nat.max (2 * a * mxVal E0 g) (2 * b * mxVal E1 g)
      let boxTot :=
        bucketSum 2 * w 2 + bucketSum 4 * w 4 + bucketSum 6 * w 6 + bucketSum 10 * w 10 +
        bucketSum 12 * w 12 + bucketSum 20 * w 20 + bucketSum 30 * w 30 + bucketSum 60 * w 60
      let exclTot := sumNat (excl.map (fun m => qCeil m * w (Nat.gcd m 60)))
      boxTot + 60 * Nat.max a b * 11685 < Dscale * (a * E0.length + b * E1.length) + exclTot) :
    False := by
  let NonCore := S.filter (fun p => !excl.contains p.2)
  let BoxRest := NonCore.filter (fun p => inValidBox7Bool p.2)
  let TailRest := NonCore.filter (fun p => !inValidBox7Bool p.2)
  let M := Nat.lcm 60 (lcmList (S.map Prod.snd))
  have hMpos : 0 < M := by
    have hLpos : 0 < lcmList (S.map Prod.snd) := by
      apply lcmList_pos
      intro m hm
      obtain ⟨p, hpS, rfl⟩ := List.mem_map.mp hm
      exact hcov.1 p hpS
    have hgl := Nat.gcd_mul_lcm 60 (lcmList (S.map Prod.snd))
    have hmul : 0 < 60 * lcmList (S.map Prod.snd) := Nat.mul_pos (by omega) hLpos
    cases h : Nat.lcm 60 (lcmList (S.map Prod.snd)) with
    | zero => rw [h] at hgl; simp at hgl; omega
    | succ _ => omega
  have h60M : 60 ∣ M := Nat.dvd_lcm_left _ _
  have hSDvdM : ∀ p ∈ S, p.2 ∣ M := fun p hpS =>
    Nat.dvd_trans (dvd_lcmList (List.mem_map.mpr ⟨p, hpS, rfl⟩)) (Nat.dvd_lcm_right _ _)
  have hBoxSubS : ∀ p ∈ BoxRest, p ∈ S := fun p hp =>
    (List.mem_filter.mp (List.mem_filter.mp hp).1).1
  have hTailSubS : ∀ p ∈ TailRest, p ∈ S := fun p hp =>
    (List.mem_filter.mp (List.mem_filter.mp hp).1).1
  -- Show Core ++ BoxRest ++ TailRest is a covering system
  have hBR_nd : (BoxRest.map Prod.snd).Nodup :=
    nodup_filter_map_snd _ (nodup_filter_map_snd _ hcov.2.1)
  have hTR_nd : (TailRest.map Prod.snd).Nodup :=
    nodup_filter_map_snd _ (nodup_filter_map_snd _ hcov.2.1)
  have hcov_part : IsCoveringSystem (Core ++ BoxRest ++ TailRest) := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hCB | hT
      · rcases List.mem_append.mp hCB with hC | hB
        · exact hcov.1 p (hCoreSub p hC).1
        · exact hcov.1 p (hBoxSubS p hB)
      · exact hcov.1 p (hTailSubS p hT)
    · simp only [List.map_append]
      apply nodup_append_of_disjoint
      · apply nodup_append_of_disjoint hCoreNodup hBR_nd
        intro m hmC hmB
        obtain ⟨p, hpC, rfl⟩ := List.mem_map.mp hmC
        obtain ⟨q, hqB, hqm⟩ := List.mem_map.mp hmB
        have hpE : p.2 ∈ excl := (hCoreSub p hpC).2
        have hqNC := (List.mem_filter.mp hqB).1
        have hqNotE := (List.mem_filter.mp hqNC).2
        have hq_not_mem : q.2 ∉ excl := by simpa using hqNotE
        exact hq_not_mem (hqm ▸ hpE)
      · exact hTR_nd
      · intro m hmCB hmT
        obtain ⟨q, hqT, hqm⟩ := List.mem_map.mp hmT
        have hqNC := (List.mem_filter.mp hqT).1
        have hqNotE := (List.mem_filter.mp hqNC).2
        have hqNotV := (List.mem_filter.mp hqT).2
        rcases List.mem_append.mp hmCB with hmC | hmB
        · obtain ⟨p, hpC, rfl⟩ := List.mem_map.mp hmC
          have hpE : p.2 ∈ excl := (hCoreSub p hpC).2
          have hq_not_mem : q.2 ∉ excl := by simpa using hqNotE
          exact hq_not_mem (hqm ▸ hpE)
        · obtain ⟨p, hpB, rfl⟩ := List.mem_map.mp hmB
          have hpV := (List.mem_filter.mp hpB).2
          rw [hqm] at hqNotV
          simp [hpV] at hqNotV
    · intro n
      obtain ⟨p, hpS, hpm⟩ := hcov.2.2 n
      by_cases hE : excl.contains p.2 = true
      · exact ⟨p, List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
          (hExclOnly p hpS (List.contains_iff_mem.mp hE))))), hpm⟩
      · have hpNC : p ∈ NonCore := List.mem_filter.mpr ⟨hpS, by
          cases hc : excl.contains p.2 with
          | true => exact False.elim (hE hc)
          | false => rfl⟩
        by_cases hV : inValidBox7Bool p.2 = true
        · exact ⟨p, List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
            (List.mem_filter.mpr ⟨hpNC, hV⟩)))), hpm⟩
        · exact ⟨p, List.mem_append.mpr (Or.inr
            (List.mem_filter.mpr ⟨hpNC, by
              cases hv : inValidBox7Bool p.2 with
              | true => exact False.elim (hV hv)
              | false => rfl⟩)), hpm⟩
  -- Apply Theorem 5 (parity_dual_covering_ineq) with Lh = 30
  have hdual := parity_dual_covering_ineq Core BoxRest TailRest 30 M a b
    (by omega) h60M hcov_part hCoreDvd
    (fun p hpB => erdos273_modulus_even p.2 (h273 p (hBoxSubS p hpB)))
    (fun p hpBT => by
      rcases List.mem_append.mp hpBT with hpB | hpT
      · exact hSDvdM p (hBoxSubS p hpB)
      · exact hSDvdM p (hTailSubS p hpT))
  let E0 := uncovList Core 30 0
  let E1 := uncovList Core 30 1
  let w : Nat → Nat := fun g => Nat.max (2 * a * mxVal E0 g) (2 * b * mxVal E1 g)
  -- Scale hdual by Dscale
  have hdual_D :
      Dscale * (M * (a * E0.length + b * E1.length)) ≤
      Dscale * sumNat (BoxRest.map (fun p => (M / p.2) * w (Nat.gcd p.2 60))) +
      Dscale * (60 * Nat.max a b * sumNat (TailRest.map (fun p => M / p.2))) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left Dscale hdual
  -- Bound the BoxRest term
  have hBox_D :
      Dscale * sumNat (BoxRest.map (fun p => (M / p.2) * w (Nat.gcd p.2 60))) ≤
      M * sumNat ((BoxRest.map Prod.snd).map (fun m => qCeil m * w (Nat.gcd m 60))) := by
    rw [← sumNat_map_mul_left, ← sumNat_map_mul_left, List.map_map]
    apply sumNat_map_le
    intro p hpB
    have hmPos : 0 < p.2 := hcov.1 p (hBoxSubS p hpB)
    have hmM : p.2 ∣ M := hSDvdM p (hBoxSubS p hpB)
    calc Dscale * ((M / p.2) * w (Nat.gcd p.2 60))
        = (Dscale * (M / p.2)) * w (Nat.gcd p.2 60) := (Nat.mul_assoc _ _ _).symm
      _ ≤ (qCeil p.2 * M) * w (Nat.gcd p.2 60) :=
            Nat.mul_le_mul_right _ (scale_div_le M p.2 hmPos hmM)
      _ = M * (qCeil p.2 * w (Nat.gcd p.2 60)) := by
            rw [Nat.mul_comm (qCeil p.2) M, Nat.mul_assoc]
  -- Add excl to BoxRest.map Prod.snd and bound by validBox7
  have hExclDisj : ∀ m ∈ excl, m ∉ BoxRest.map Prod.snd := by
    intro m hmE hmB
    obtain ⟨q, hqB, rfl⟩ := List.mem_map.mp hmB
    have hqNotE := (List.mem_filter.mp (List.mem_filter.mp hqB).1).2
    have hq_not_mem : q.2 ∉ excl := by simpa using hqNotE
    exact hq_not_mem hmE
  have hBox_plus_excl :
      sumNat (excl.map (fun m => qCeil m * w (Nat.gcd m 60))) +
      sumNat ((BoxRest.map Prod.snd).map (fun m => qCeil m * w (Nat.gcd m 60))) ≤
      sumNat (validBox7.map (fun m => qCeil m * w (Nat.gcd m 60))) := by
    rw [← sumNat_append, ← List.map_append]
    apply sumNat_map_le_of_nodup_subset _ (nodup_append_of_disjoint hExclNodup hBR_nd hExclDisj)
    intro m hm
    rcases List.mem_append.mp hm with hmE | hmB
    · exact hExclBox m hmE
    · obtain ⟨q, hqB, rfl⟩ := List.mem_map.mp hmB
      exact List.contains_iff_mem.mp (List.mem_filter.mp hqB).2
  -- Bound the TailRest term via tail_scaled_bound
  have hTail_mem : ∀ m ∈ TailRest.map Prod.snd,
      m % 2 = 0 ∧ IsSevenSmooth m ∧ ¬ InEven7Box 10 6 4 4 m := by
    intro m hm
    obtain ⟨p, hpT, rfl⟩ := List.mem_map.mp hm
    have hpS := hTailSubS p hpT
    refine ⟨erdos273_modulus_even p.2 (h273 p hpS), hsm p hpS, ?_⟩
    intro hbox
    have hinV : p.2 ∈ validBox7 := box7_classification p.2 hbox (h273 p hpS)
    have hnotV := (List.mem_filter.mp hpT).2
    have : inValidBox7Bool p.2 = true := List.contains_iff_mem.mpr hinV
    simp [this] at hnotV
  have hTail_D :
      Dscale * (60 * Nat.max a b * sumNat (TailRest.map (fun p => M / p.2))) ≤
      M * (60 * Nat.max a b * 11685) := by
    have htb := tail_scaled_bound (TailRest.map Prod.snd) M hTR_nd hTail_mem
      (fun m hm => by
        obtain ⟨p, hpT, rfl⟩ := List.mem_map.mp hm
        exact hSDvdM p (hTailSubS p hpT))
    rw [List.map_map] at htb
    calc Dscale * (60 * Nat.max a b * sumNat (TailRest.map (fun p => M / p.2)))
        = 60 * Nat.max a b * (Dscale * sumNat (TailRest.map (fun p => M / p.2))) :=
            Nat.mul_left_comm _ _ _
      _ ≤ 60 * Nat.max a b * (11685 * M) := Nat.mul_le_mul_left _ htb
      _ = M * (60 * Nat.max a b * 11685) := by
            rw [Nat.mul_comm 11685 M, ← Nat.mul_assoc, Nat.mul_comm _ M, Nat.mul_assoc]
  -- Combine and cancel M > 0
  let exclTot := sumNat (excl.map (fun m => qCeil m * w (Nat.gcd m 60)))
  let boxTot :=
    bucketSum 2 * w 2 + bucketSum 4 * w 4 + bucketSum 6 * w 6 + bucketSum 10 * w 10 +
    bucketSum 12 * w 12 + bucketSum 20 * w 20 + bucketSum 30 * w 30 + bucketSum 60 * w 60
  have hvalid_eq : sumNat (validBox7.map (fun m => qCeil m * w (Nat.gcd m 60))) = boxTot :=
    validBox7_weighted_sum w
  have hcomb :
      M * (Dscale * (a * E0.length + b * E1.length) + exclTot) ≤
      M * (boxTot + 60 * Nat.max a b * 11685) := by
    calc M * (Dscale * (a * E0.length + b * E1.length) + exclTot)
        = Dscale * (M * (a * E0.length + b * E1.length)) + M * exclTot := by
            rw [Nat.mul_add, Nat.mul_left_comm M Dscale]
      _ ≤ (Dscale * sumNat (BoxRest.map (fun p => (M / p.2) * w (Nat.gcd p.2 60))) +
           Dscale * (60 * Nat.max a b * sumNat (TailRest.map (fun p => M / p.2)))) +
          M * exclTot := Nat.add_le_add_right hdual_D _
      _ ≤ (M * sumNat ((BoxRest.map Prod.snd).map (fun m => qCeil m * w (Nat.gcd m 60))) +
           M * (60 * Nat.max a b * 11685)) + M * exclTot :=
            Nat.add_le_add_right (Nat.add_le_add hBox_D hTail_D) _
      _ = M * (exclTot + sumNat ((BoxRest.map Prod.snd).map (fun m => qCeil m * w (Nat.gcd m 60)))) +
          M * (60 * Nat.max a b * 11685) := by
            rw [Nat.mul_add]
            omega
      _ ≤ M * boxTot + M * (60 * Nat.max a b * 11685) := by
            apply Nat.add_le_add_right
            rw [← hvalid_eq]
            exact Nat.mul_le_mul_left M hBox_plus_excl
      _ = M * (boxTot + 60 * Nat.max a b * 11685) := (Nat.mul_add _ _ _).symm
  have hle_final := Nat.le_of_mul_le_mul_left hcomb hMpos
  exact Nat.not_lt_of_ge hle_final hleaf

private def checkLeaf (Core : List (Nat × Nat)) (excl : List Nat) (a b : Nat) : Bool :=
  let E0 := uncovList Core 30 0
  let E1 := uncovList Core 30 1
  let w : Nat → Nat := fun g => Nat.max (2 * a * mxVal E0 g) (2 * b * mxVal E1 g)
  let boxTot :=
    0 * w 2 + 369435 * w 4 + 266413 * w 6 + 120421 * w 10 +
    167090 * w 12 + 46100 * w 20 + 55309 * w 30 + 39218 * w 60
  let exclTot := sumNat (excl.map (fun m => qCeil m * w (Nat.gcd m 60)))
  decide (boxTot + 60 * Nat.max a b * 11685 < Dscale * (a * E0.length + b * E1.length) + exclTot)

private theorem leaf1_ok : checkLeaf [] [4] 1 1 = true := by decide
private theorem leaf2_ok : checkLeaf [(0, 4)] [4, 6] 1 1 = true := by decide
private theorem leaf3_ok : checkLeaf [(0, 4), (0, 6)] [4, 6] 1 1 = true := by decide
private theorem leaf4_ok : checkLeaf [(0, 4), (1, 6)] [4, 6, 10] 1 1 = true := by decide
private theorem leaf5_ok : checkLeaf [(0, 4), (1, 6), (0, 10)] [4, 6, 10] 1 1 = true := by decide
private theorem leaf6_ok : checkLeaf [(0, 4), (1, 6), (1, 10)] [4, 6, 10] 4 5 = true := by decide

private theorem checkLeaf_sound (Core : List (Nat × Nat)) (excl : List Nat) (a b : Nat)
    (h : checkLeaf Core excl a b = true) :
    let E0 := uncovList Core 30 0
    let E1 := uncovList Core 30 1
    let w : Nat → Nat := fun g => Nat.max (2 * a * mxVal E0 g) (2 * b * mxVal E1 g)
    let boxTot :=
      bucketSum 2 * w 2 + bucketSum 4 * w 4 + bucketSum 6 * w 6 + bucketSum 10 * w 10 +
      bucketSum 12 * w 12 + bucketSum 20 * w 20 + bucketSum 30 * w 30 + bucketSum 60 * w 60
    let exclTot := sumNat (excl.map (fun m => qCeil m * w (Nat.gcd m 60)))
    boxTot + 60 * Nat.max a b * 11685 < Dscale * (a * E0.length + b * E1.length) + exclTot := by
  rcases bucketSum_vals with ⟨h2, h4, h6, h10, h12, h20, h30, h60⟩
  dsimp only
  rw [h2, h4, h6, h10, h12, h20, h30, h60]
  exact of_decide_eq_true h

private theorem find_mod_or_absent (S : List (Nat × Nat)) (m : Nat) :
    (∃ r, (r, m) ∈ S) ∨ (∀ p ∈ S, p.2 ≠ m) := by
  induction S with
  | nil => exact Or.inr (fun _ h => nomatch h)
  | cons p ps ih =>
    by_cases hm : p.2 = m
    · left
      refine ⟨p.1, ?_⟩
      cases p with
      | mk r m' =>
        simp at hm
        subst hm
        exact List.mem_cons_self ..
    · rcases ih with ⟨r, hr⟩ | hall
      · exact Or.inl ⟨r, List.mem_cons_of_mem _ hr⟩
      · refine Or.inr ?_
        intro q hq
        cases hq with
        | head => exact hm
        | tail _ h => exact hall q h

private theorem unique_of_nodup_snd {S : List (Nat × Nat)} (hnd : (S.map Prod.snd).Nodup)
    {p q : Nat × Nat} (hp : p ∈ S) (hq : q ∈ S) (heq : p.2 = q.2) : p = q := by
  induction S with
  | nil => cases hp
  | cons x xs ih =>
    have hx_not : x.2 ∉ xs.map Prod.snd := (List.nodup_cons.mp hnd).1
    have hnd_xs : (xs.map Prod.snd).Nodup := (List.nodup_cons.mp hnd).2
    cases hp with
    | head =>
      cases hq with
      | head => rfl
      | tail _ hq' =>
        exact False.elim (hx_not (List.mem_map.mpr ⟨q, hq', heq.symm⟩))
    | tail _ hp' =>
      cases hq with
      | head =>
        exact False.elim (hx_not (List.mem_map.mpr ⟨p, hp', heq⟩))
      | tail _ hq' =>
        exact ih hnd_xs hp' hq'

private theorem shift_entry (k r m : Nat) (S : List (Nat × Nat)) (h : (r, m) ∈ S) :
    ((r + m - k % m) % m, m) ∈ shiftCover k S :=
  List.mem_map.mpr ⟨(r, m), h, rfl⟩

private theorem shift_mod_val (r m k : Nat) (hm : 0 < m) :
    ((r + m - k % m) % m) = (r % m + m - k % m) % m := by
  have hk : k % m < m := Nat.mod_lt k hm
  have h1 := Nat.div_add_mod r m
  have h2 : r + m - k % m = m * (r / m) + (r % m + m - k % m) := by omega
  rw [h2, Nat.mul_add_mod]

theorem no_7smooth_erdos273_covering (S : List (Nat × Nat))
    (hcov : IsCoveringSystem S)
    (h273 : ∀ p ∈ S, IsErdos273Modulus p.2)
    (hsm : ∀ p ∈ S, IsSevenSmooth p.2) : False := by
  -- Case 1: 4 is absent from S
  rcases find_mod_or_absent S 4 with ⟨r4, hr4⟩ | hno4
  · -- Shift S by (r4 % 2) so 4 lies on parity 0
    let S1 := shiftCover (r4 % 2) S
    have hcov1 : IsCoveringSystem S1 := shiftCover_isCovering _ S hcov
    have h273_1 : ∀ p ∈ S1, IsErdos273Modulus p.2 := shiftCover_preserves_prop _ S _ h273
    have hsm_1 : ∀ p ∈ S1, IsSevenSmooth p.2 := shiftCover_preserves_prop _ S _ hsm
    let r4' := (r4 + 4 - (r4 % 2) % 4) % 4
    have hr4' : (r4', 4) ∈ S1 := shift_entry (r4 % 2) r4 4 S hr4
    have hr4'_even : r4' % 2 = 0 := by omega
    -- Case 2: 6 is absent from S1
    rcases find_mod_or_absent S1 6 with ⟨r6, hr6⟩ | hno6
    · -- Both 4 and 6 are present in S1
      have hr6_par : r6 % 2 = 0 ∨ r6 % 2 = 1 := by omega
      rcases hr6_par with hr6_0 | hr6_1
      · -- Case 3: 4 on parity 0, 6 on parity 0
        let t := (15 * ((r4' / 2) % 2) + 10 * ((r6 / 2) % 3)) % 30
        let S2 := shiftCover (2 * t) S1
        have hcov2 : IsCoveringSystem S2 := shiftCover_isCovering _ S1 hcov1
        have h273_2 : ∀ p ∈ S2, IsErdos273Modulus p.2 := shiftCover_preserves_prop _ S1 _ h273_1
        have hsm_2 : ∀ p ∈ S2, IsSevenSmooth p.2 := shiftCover_preserves_prop _ S1 _ hsm_1
        have h04 : (0, 4) ∈ S2 := by
          have h := shift_entry (2 * t) r4' 4 S1 hr4'
          have hv : (r4' + 4 - (2 * t) % 4) % 4 = 0 := by omega
          rwa [hv] at h
        have h06 : (0, 6) ∈ S2 := by
          have h := shift_entry (2 * t) r6 6 S1 hr6
          have hv : (r6 + 6 - (2 * t) % 6) % 6 = 0 := by
            rw [shift_mod_val r6 6 (2 * t) (by omega)]
            omega
          rwa [hv] at h
        exact refute_leaf S2 [(0, 4), (0, 6)] [4, 6] 1 1 hcov2 h273_2 hsm_2
          (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> decide)
          (by decide)
          (by intro p hp; simp at hp; rcases hp with rfl | rfl
              · exact ⟨h04, by decide⟩
              · exact ⟨h06, by decide⟩)
          (by intro p hpS2 hpE
              simp at hpE
              rcases hpE with h4 | h6
              · have := unique_of_nodup_snd hcov2.2.1 hpS2 h04 h4
                simp [this]
              · have := unique_of_nodup_snd hcov2.2.1 hpS2 h06 h6
                simp [this])
          (by decide)
          (by intro m hm; simp at hm; rcases hm with rfl | rfl
              · exact mem_validBox7_4
              · exact mem_validBox7_6)
          (checkLeaf_sound _ _ _ _ leaf3_ok)
      · -- 4 on parity 0, 6 on parity 1; check 10
        rcases find_mod_or_absent S1 10 with ⟨r10, hr10⟩ | hno10
        · -- 10 is present in S1
          let t := (15 * ((r4' / 2) % 2) + 10 * ((r6 / 2) % 3) + 6 * ((r10 / 2) % 5)) % 30
          let S2 := shiftCover (2 * t) S1
          have hcov2 : IsCoveringSystem S2 := shiftCover_isCovering _ S1 hcov1
          have h273_2 : ∀ p ∈ S2, IsErdos273Modulus p.2 := shiftCover_preserves_prop _ S1 _ h273_1
          have hsm_2 : ∀ p ∈ S2, IsSevenSmooth p.2 := shiftCover_preserves_prop _ S1 _ hsm_1
          have h04 : (0, 4) ∈ S2 := by
            have h := shift_entry (2 * t) r4' 4 S1 hr4'
            have hv : (r4' + 4 - (2 * t) % 4) % 4 = 0 := by omega
            rwa [hv] at h
          have h16 : (1, 6) ∈ S2 := by
            have h := shift_entry (2 * t) r6 6 S1 hr6
            have hv : (r6 + 6 - (2 * t) % 6) % 6 = 1 := by
              rw [shift_mod_val r6 6 (2 * t) (by omega)]
              omega
            rwa [hv] at h
          have hr10_par : r10 % 2 = 0 ∨ r10 % 2 = 1 := by omega
          rcases hr10_par with hr10_0 | hr10_1
          · -- Case 5: 4=0, 6=1, 10=0
            have h010 : (0, 10) ∈ S2 := by
              have h := shift_entry (2 * t) r10 10 S1 hr10
              have hv : (r10 + 10 - (2 * t) % 10) % 10 = 0 := by
                rw [shift_mod_val r10 10 (2 * t) (by omega)]
                omega
              rwa [hv] at h
            exact refute_leaf S2 [(0, 4), (1, 6), (0, 10)] [4, 6, 10] 1 1 hcov2 h273_2 hsm_2
              (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> decide)
              (by decide)
              (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl
                  · exact ⟨h04, by decide⟩
                  · exact ⟨h16, by decide⟩
                  · exact ⟨h010, by decide⟩)
              (by intro p hpS2 hpE
                  simp at hpE
                  rcases hpE with h4 | h6 | h10
                  · have := unique_of_nodup_snd hcov2.2.1 hpS2 h04 h4; simp [this]
                  · have := unique_of_nodup_snd hcov2.2.1 hpS2 h16 h6; simp [this]
                  · have := unique_of_nodup_snd hcov2.2.1 hpS2 h010 h10; simp [this])
              (by decide)
              (by intro m hm; simp at hm; rcases hm with rfl | rfl | rfl
                  · exact mem_validBox7_4
                  · exact mem_validBox7_6
                  · exact mem_validBox7_10)
              (checkLeaf_sound _ _ _ _ leaf5_ok)
          · -- Case 6: 4=0, 6=1, 10=1 (weights (4, 5))
            have h110 : (1, 10) ∈ S2 := by
              have h := shift_entry (2 * t) r10 10 S1 hr10
              have hv : (r10 + 10 - (2 * t) % 10) % 10 = 1 := by
                rw [shift_mod_val r10 10 (2 * t) (by omega)]
                omega
              rwa [hv] at h
            exact refute_leaf S2 [(0, 4), (1, 6), (1, 10)] [4, 6, 10] 4 5 hcov2 h273_2 hsm_2
              (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> decide)
              (by decide)
              (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl
                  · exact ⟨h04, by decide⟩
                  · exact ⟨h16, by decide⟩
                  · exact ⟨h110, by decide⟩)
              (by intro p hpS2 hpE
                  simp at hpE
                  rcases hpE with h4 | h6 | h10
                  · have := unique_of_nodup_snd hcov2.2.1 hpS2 h04 h4; simp [this]
                  · have := unique_of_nodup_snd hcov2.2.1 hpS2 h16 h6; simp [this]
                  · have := unique_of_nodup_snd hcov2.2.1 hpS2 h110 h10; simp [this])
              (by decide)
              (by intro m hm; simp at hm; rcases hm with rfl | rfl | rfl
                  · exact mem_validBox7_4
                  · exact mem_validBox7_6
                  · exact mem_validBox7_10)
              (checkLeaf_sound _ _ _ _ leaf6_ok)
        · -- Case 4: 4=0, 6=1, 10 absent
          let t := (15 * ((r4' / 2) % 2) + 10 * ((r6 / 2) % 3)) % 30
          let S2 := shiftCover (2 * t) S1
          have hcov2 : IsCoveringSystem S2 := shiftCover_isCovering _ S1 hcov1
          have h273_2 : ∀ p ∈ S2, IsErdos273Modulus p.2 := shiftCover_preserves_prop _ S1 _ h273_1
          have hsm_2 : ∀ p ∈ S2, IsSevenSmooth p.2 := shiftCover_preserves_prop _ S1 _ hsm_1
          have h04 : (0, 4) ∈ S2 := by
            have h := shift_entry (2 * t) r4' 4 S1 hr4'
            have hv : (r4' + 4 - (2 * t) % 4) % 4 = 0 := by omega
            rwa [hv] at h
          have h16 : (1, 6) ∈ S2 := by
            have h := shift_entry (2 * t) r6 6 S1 hr6
            have hv : (r6 + 6 - (2 * t) % 6) % 6 = 1 := by
              rw [shift_mod_val r6 6 (2 * t) (by omega)]
              omega
            rwa [hv] at h
          have hno10_2 : ∀ p ∈ S2, p.2 ≠ 10 :=
            shiftCover_preserves_prop (2 * t) S1 (fun m => m ≠ 10) hno10
          exact refute_leaf S2 [(0, 4), (1, 6)] [4, 6, 10] 1 1 hcov2 h273_2 hsm_2
            (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> decide)
            (by decide)
            (by intro p hp; simp at hp; rcases hp with rfl | rfl
                · exact ⟨h04, by decide⟩
                · exact ⟨h16, by decide⟩)
            (by intro p hpS2 hpE
                simp at hpE
                rcases hpE with h4 | h6 | h10
                · have := unique_of_nodup_snd hcov2.2.1 hpS2 h04 h4; simp [this]
                · have := unique_of_nodup_snd hcov2.2.1 hpS2 h16 h6; simp [this]
                · exact False.elim (hno10_2 p hpS2 h10))
            (by decide)
            (by intro m hm; simp at hm; rcases hm with rfl | rfl | rfl
                · exact mem_validBox7_4
                · exact mem_validBox7_6
                · exact mem_validBox7_10)
            (checkLeaf_sound _ _ _ _ leaf4_ok)
    · -- Case 2: 4=0, 6 absent
      let S2 := shiftCover (2 * ((r4' / 2) % 2)) S1
      have hcov2 : IsCoveringSystem S2 := shiftCover_isCovering _ S1 hcov1
      have h273_2 : ∀ p ∈ S2, IsErdos273Modulus p.2 := shiftCover_preserves_prop _ S1 _ h273_1
      have hsm_2 : ∀ p ∈ S2, IsSevenSmooth p.2 := shiftCover_preserves_prop _ S1 _ hsm_1
      have h04 : (0, 4) ∈ S2 := by
        have h := shift_entry (2 * ((r4' / 2) % 2)) r4' 4 S1 hr4'
        have hv : (r4' + 4 - (2 * ((r4' / 2) % 2)) % 4) % 4 = 0 := by omega
        rwa [hv] at h
      have hno6_2 : ∀ p ∈ S2, p.2 ≠ 6 :=
        shiftCover_preserves_prop (2 * ((r4' / 2) % 2)) S1 (fun m => m ≠ 6) hno6
      exact refute_leaf S2 [(0, 4)] [4, 6] 1 1 hcov2 h273_2 hsm_2
        (by intro p hp; simp at hp; rcases hp with rfl; decide)
        (by decide)
        (by intro p hp; simp at hp; rcases hp with rfl; exact ⟨h04, by decide⟩)
        (by intro p hpS2 hpE
            simp at hpE
            rcases hpE with h4 | h6
            · have := unique_of_nodup_snd hcov2.2.1 hpS2 h04 h4; simp [this]
            · exact False.elim (hno6_2 p hpS2 h6))
        (by decide)
        (by intro m hm; simp at hm; rcases hm with rfl | rfl
            · exact mem_validBox7_4
            · exact mem_validBox7_6)
        (checkLeaf_sound _ _ _ _ leaf2_ok)
  · -- Case 1: 4 absent
    exact refute_leaf S [] [4] 1 1 hcov h273 hsm
      (by intro p hp; cases hp)
      (by decide)
      (by intro p hp; cases hp)
      (by intro p hpS hpE; simp at hpE; exact False.elim (hno4 p hpS hpE))
      (by decide)
      (by intro m hm; simp at hm; subst hm; exact mem_validBox7_4)
      (checkLeaf_sound _ _ _ _ leaf1_ok)

end Erdos273Smooth
