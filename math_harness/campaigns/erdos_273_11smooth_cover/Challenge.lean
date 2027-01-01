import Init

namespace Erdos273ElevenSmooth

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def IsElevenSmooth (n : Nat) : Prop :=
  ∃ a b c d e, n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e

def InEven11Box (A B C D E n : Nat) : Prop :=
  ∃ a b c d e, 1 ≤ a ∧ a < A ∧ b < B ∧ c < C ∧ d < D ∧ e < E ∧
    n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e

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

/-! ## Elementary `sumNat`, `List`, and arithmetic helpers -/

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

/-! ## Parity and the reciprocal bound -/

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

private theorem mod_mod_of_dvd (n L m : Nat) (h : m ∣ L) : (n % L) % m = n % m := by
  rcases h with ⟨k, rfl⟩
  have h1 := Nat.div_add_mod n (m * k)
  have h2 : n = m * (k * (n / (m * k))) + n % (m * k) := by
    rw [← Nat.mul_assoc]
    exact h1.symm
  conv => rhs; rw [h2]
  rw [Nat.mul_add_mod]

private theorem odd_pow_odd (p k : Nat) (hp : p % 2 = 1) : (p ^ k) % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, hp]

private theorem even_smooth_pos_a {a b c d e : Nat}
    (heven : (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e) % 2 = 0) : 1 ≤ a := by
  cases a with
  | zero =>
    have h3 := odd_pow_odd 3 b (by decide)
    have h5 := odd_pow_odd 5 c (by decide)
    have h7 := odd_pow_odd 7 d (by decide)
    have h11 := odd_pow_odd 11 e (by decide)
    have hodd : (2 ^ 0 * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e) % 2 = 1 := by
      simp [Nat.mul_mod, h3, h5, h7, h11]
    omega
  | succ _ => omega

/-! ## Parity-weighted residue-density dual -/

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


/- A mass estimate is uniform in the numerator, even with rounded-down
   divisions. Splitting by the first factor reduces the numerator. -/
private def mass (M : Nat) (T : List Nat) := sumNat (T.map (fun n => M / n))
private def Bound (M : Nat) (P : Nat → Prop) (d c : Nat) :=
  ∀ T : List Nat, T.Nodup → (∀ n ∈ T, P n) → d * mass M T ≤ c * M

private def Times (p : Nat) (P : Nat → Prop) (n : Nat) := ∃ m, P m ∧ n = p*m
private def Powers (p : Nat) (P : Nat → Prop) (n : Nat) := ∃ i m : Nat, P m ∧ n = p^i*m

private theorem scaleBound {M P d c b a} (h : Bound M P d c) (hd : 0 < d)
    (he : b*c ≤ d*a) : Bound M P b a := by
  intro T ht hp
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [Nat.mul_left_comm, ← Nat.mul_assoc d a]
  exact Nat.le_trans (Nat.mul_le_mul_left b (h T ht hp))
    (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right M he)

private theorem timesBound {M p P d c} (hp : 0 < p) (h : Bound (M/p) P d c) :
    Bound M (Times p P) (p*d) c := by
  intro T ht hs
  have divs : ∀ n ∈ T, p ∣ n ∧ P (n/p) := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := hs n hn
    rw [Nat.mul_div_cancel_left _ hp]
    exact ⟨Nat.dvd_mul_right _ _,hm⟩
  have nd : (T.map (fun n => n/p)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ ht
    intro x y hx hy hxy he
    apply hxy
    exact (Nat.mul_div_cancel' (divs x hx).1).symm.trans
      ((congrArg (p * ·) he).trans (Nat.mul_div_cancel' (divs y hy).1))
  have hb := h _ nd (by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hn
    exact (divs m hm).2)
  have eq : mass M T = mass (M/p) (T.map (fun n => n/p)) := by
    unfold mass
    rw [List.map_map]
    apply sumNat_map_eq
    intro n hn
    simp only [Function.comp_def, Nat.div_div_eq_div_mul, Nat.mul_div_cancel' (divs n hn).1]
  rw [eq, Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left p hb)
    (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left c (Nat.mul_div_le _ _))

open Classical in
private theorem unionBound {M P Q d a b} (hp : Bound M P d a) (hq : Bound M Q d b) :
    Bound M (fun n => P n ∨ Q n) d (a+b) := by
  intro T ht hs
  let f := fun n => decide (P n)
  have split : mass M T = mass M (T.filter f) + mass M (T.filter (fun n => !f n)) := by
    clear ht hs
    induction T with
    | nil => rfl
    | cons x xs ih =>
      unfold mass at *
      cases e : f x <;> simp [e, sumNat, ih, Nat.add_assoc, Nat.add_left_comm]
  rw [split, Nat.mul_add, Nat.add_mul]
  apply Nat.add_le_add
  · exact hp _ (List.Pairwise.filter _ ht) (fun n hn => of_decide_eq_true (List.mem_filter.mp hn).2)
  · apply hq _ (List.Pairwise.filter _ ht)
    intro n hn
    obtain ⟨hm,hnot⟩ := List.mem_filter.mp hn
    exact (hs n hm).resolve_left (fun h => by simp [f,h] at hnot)

private theorem geom {P d c} (p : Nat) (hp : 1 < p) (hd : 0 < d)
    (h : ∀ M, Bound M P d c) : ∀ M, Bound M (Powers p P) ((p-1)*d) (p*c) := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    by_cases hz : M = 0
    · subst M
      intro T _ _
      have he : mass 0 T = 0 := by
        unfold mass
        simp only [Nat.zero_div, sumNat_map_const, Nat.zero_mul]
      rw [he, Nat.mul_zero, Nat.mul_zero]
      exact Nat.le_refl _
    have hp0 : 0 < p := by omega
    have right := timesBound (M := M) hp0 (ih (M/p) (Nat.div_lt_self (by omega) hp))
    have left := scaleBound (b := p*((p-1)*d)) (a := p*((p-1)*c)) (h M) hd
      (Nat.le_of_eq (by ac_rfl))
    have both := unionBound left right
    intro T ht hs
    apply Nat.le_of_mul_le_mul_left _ hp0
    rw [← Nat.mul_assoc p ((p-1)*d), ← Nat.mul_assoc p (p*c)]
    have eq : p*((p-1)*c) + p*c = p*(p*c) := by
      rw [← Nat.mul_add, Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left c hp0)]
    rw [← eq]
    apply both T ht
    intro n hn
    obtain ⟨i,m,hm,rfl⟩ := hs n hn
    cases i with
    | zero => left; simpa using hm
    | succ i =>
      right
      exact ⟨p^i*m,⟨i,m,hm,rfl⟩,by rw [Nat.pow_succ]; ac_rfl⟩

private def Cone := Powers 2 (Powers 3 (Powers 5 (Powers 7 (Powers 11 (fun n => n = 1)))))

private theorem cone_bound : ∀ M, Bound M Cone 32 154 := by
  have unit : ∀ M, Bound M (fun n => n = 1) 1 1 := by
    intro M T ht hs
    have h := sumNat_map_le_of_nodup_subset (fun n => M/n) (U := [1]) ht
      (fun n hn => by simp [hs n hn])
    simpa [mass, sumNat] using h
  have h11 := geom 11 (by decide) (by decide) unit
  have h7 := geom 7 (by decide) (by decide) h11
  have h5 := geom 5 (by decide) (by decide) h7
  have h3 := geom 3 (by decide) (by decide) h5
  have h2 := geom 2 (by decide) (by decide) h3
  exact fun M => scaleBound (h2 M) (by decide) (by decide)

private theorem cone_mem (a b c d e : Nat) : Cone (2^a*3^b*5^c*7^d*11^e) := by
  refine ⟨a,_,⟨b,_,⟨c,_,⟨d,_,⟨e,1,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,?_⟩
  simp only [Nat.mul_one, Nat.mul_assoc]

private def den := 32 * 2^12 * 3^8 * 5^5 * 7^5 * 11^4
private def num := 77 * (2 * 3^8 * 5^5 * 7^5 * 11^4 + 2^12 * 5^5 * 7^5 * 11^4 +
  2^12 * 3^8 * 7^5 * 11^4 + 2^12 * 3^8 * 5^5 * 11^4 + 2^12 * 3^8 * 5^5 * 7^5)

theorem eleven_smooth_box_tail_bound (T : List Nat) (M : Nat)
    (hnd : T.Nodup)
    (hmem : ∀ n ∈ T, n % 2 = 0 ∧ IsElevenSmooth n ∧ ¬ InEven11Box 12 8 5 5 4 n) :
    32 * 2^12 * 3^8 * 5^5 * 7^5 * 11^4 * sumNat (T.map (fun n => M / n)) ≤
      77 * (2 * 3^8 * 5^5 * 7^5 * 11^4 + 2^12 * 5^5 * 7^5 * 11^4 +
        2^12 * 3^8 * 7^5 * 11^4 + 2^12 * 3^8 * 5^5 * 11^4 + 2^12 * 3^8 * 5^5 * 7^5) * M := by
  have h2 := scaleBound (b := den) (a := 776965474865868750)
    (timesBound (M := M) (p := 4096) (by decide) (cone_bound _)) (by decide) (by decide)
  have h3 := scaleBound (b := den) (a := 242527860467200000)
    (timesBound (M := M) (p := 13122) (by decide) (cone_bound _)) (by decide) (by decide)
  have h5 := scaleBound (b := den) (a := 509192093608095744)
    (timesBound (M := M) (p := 6250) (by decide) (cone_bound _)) (by decide) (by decide)
  have h7 := scaleBound (b := den) (a := 94676342745600000)
    (timesBound (M := M) (p := 33614) (by decide) (cone_bound _)) (by decide) (by decide)
  have h11 := scaleBound (b := den) (a := 108682828531200000)
    (timesBound (M := M) (p := 29282) (by decide) (cone_bound _)) (by decide) (by decide)
  have hu := unionBound h2 (unionBound h3 (unionBound h5 (unionBound h7 h11)))
  apply hu T hnd
  intro n hn
  obtain ⟨he,⟨a,b,c,d,e,rfl⟩,hout⟩ := hmem n hn
  have ha := even_smooth_pos_a he
  by_cases z2 : 12 ≤ a
  · left
    refine ⟨_,cone_mem (a-12) b c d e,?_⟩
    have e2 : 2^a = 2^12 * 2^(a-12) := by rw [← Nat.pow_add, Nat.add_sub_of_le z2]
    rw [e2]
    change _ = 2^12 * _
    ac_rfl
  by_cases z3 : 8 ≤ b
  · right; left
    refine ⟨_,cone_mem (a-1) (b-8) c d e,?_⟩
    have e3 : 3^b = 3^8 * 3^(b-8) := by rw [← Nat.pow_add, Nat.add_sub_of_le z3]
    have e2 : 2^a = 2 * 2^(a-1) := by rw [show 2^a = 2^(1+(a-1)) from congrArg (2^·) (Nat.add_sub_of_le ha).symm, Nat.pow_add, Nat.pow_one]
    rw [e3, e2]
    change _ = (3^8 * 2) * _
    ac_rfl
  by_cases z5 : 5 ≤ c
  · right; right; left
    refine ⟨_,cone_mem (a-1) b (c-5) d e,?_⟩
    have e5 : 5^c = 5^5 * 5^(c-5) := by rw [← Nat.pow_add, Nat.add_sub_of_le z5]
    have e2 : 2^a = 2 * 2^(a-1) := by rw [show 2^a = 2^(1+(a-1)) from congrArg (2^·) (Nat.add_sub_of_le ha).symm, Nat.pow_add, Nat.pow_one]
    rw [e5, e2]
    change _ = (5^5 * 2) * _
    ac_rfl
  by_cases z7 : 5 ≤ d
  · right; right; right; left
    refine ⟨_,cone_mem (a-1) b c (d-5) e,?_⟩
    have e7 : 7^d = 7^5 * 7^(d-5) := by rw [← Nat.pow_add, Nat.add_sub_of_le z7]
    have e2 : 2^a = 2 * 2^(a-1) := by rw [show 2^a = 2^(1+(a-1)) from congrArg (2^·) (Nat.add_sub_of_le ha).symm, Nat.pow_add, Nat.pow_one]
    rw [e7, e2]
    change _ = (7^5 * 2) * _
    ac_rfl
  have z11 : 4 ≤ e := by
    apply Classical.byContradiction
    intro hn'
    exact hout ⟨a,b,c,d,e,ha,by omega,by omega,by omega,by omega,by omega,rfl⟩
  right; right; right; right; refine ⟨_,cone_mem (a-1) b c d (e-4),?_⟩
  have e11 : 11^e = 11^4 * 11^(e-4) := by rw [← Nat.pow_add, Nat.add_sub_of_le z11]
  have e2 : 2^a = 2 * 2^(a-1) := by rw [show 2^a = 2^(1+(a-1)) from congrArg (2^·) (Nat.add_sub_of_le ha).symm, Nat.pow_add, Nat.pow_one]
  rw [e11, e2]
  change _ = (11^4 * 2) * _
  ac_rfl


/- Zero retains a candidate. Every rejected entry above the threshold
   comes with a checked proper factor and complementary quotient. -/
set_option maxHeartbeats 80000000
set_option maxRecDepth 20000
private def box11Wits : List (List (List Nat)) := [
  [
    [0, 0, 3, 0, 3, 5, 3, 5, 3, 13, 3, 0, 3, 0, 3, 0, 3, 101, 3, 13, 0, 3, 7, 3, 0, 3, 43, 3, 0, 3, 211, 3, 47, 3, 0, 3, 13, 3, 47, 3, 3, 19, 3, 61, 3, 0, 3, 17, 3, 0, 3, 19, 3, 19, 3, 149, 3, 293, 3, 0, 0, 3, 13, 3, 17, 3, 37, 3, 0, 3, 53, 3, 0, 3, 0, 3, 37, 3, 23, 3, 3, 0, 3, 23, 3, 29, 3, 0, 3, 13, 3, 0, 3, 563, 3, 17, 3, 139, 3, 13],
    [0, 0, 0, 7, 0, 0, 13, 0, 5, 5, 5, 5, 29, 0, 227, 53, 0, 107, 0, 23, 0, 0, 0, 73, 0, 0, 0, 0, 0, 103, 17, 659, 41, 13, 0, 223, 0, 257, 29, 61, 0, 13, 7, 53, 0, 0, 0, 0, 0, 233, 0, 13, 23, 89, 17, 43, 11, 0, 0, 0, 0, 37, 151, 293, 59, 0, 0, 0, 11, 0, 23, 0, 173, 0, 431, 337, 199, 43, 13, 541, 11, 7, 587, 17, 0, 0, 13, 109, 53, 0, 1321, 373, 83, 0, 0, 443, 317, 4021, 0, 227],
    [0, 0, 0, 13, 0, 19, 79, 29, 0, 31, 19, 23, 5, 5, 5, 5, 11, 19, 1667, 47, 7, 0, 0, 7, 0, 29, 0, 37, 11, 139, 13, 73, 0, 43, 0, 0, 0, 17, 2927, 67, 11, 0, 17, 31, 23, 0, 563, 127, 0, 0, 0, 29, 0, 41, 0, 0, 0, 13, 2833, 0, 0, 53, 7, 101, 19, 13, 17, 19, 0, 19, 103, 0, 79, 0, 19, 13, 19, 0, 0, 19, 0, 47, 43, 13, 61, 137, 0, 47, 97, 0, 17, 0, 13, 151, 0, 29, 41, 647, 0, 0],
    [5, 5, 5, 5, 0, 0, 53, 263, 0, 13, 127, 593, 0, 73, 0, 0, 5, 5, 5, 5, 0, 0, 37, 79, 31, 17, 71, 13, 101, 0, 67, 41, 37, 0, 59, 103, 13, 443, 0, 73, 7, 0, 0, 7, 13, 0, 419, 0, 83, 17, 0, 0, 61, 157, 13, 0, 107, 71, 31, 0, 43, 41, 13, 0, 0, 307, 0, 23, 113, 0, 0, 131, 433, 17, 41, 109, 11, 37, 0, 2293, 0, 0, 7, 0, 31, 0, 0, 0, 11, 13, 59, 53, 389, 0, 0, 0, 1571, 17, 4373, 13],
    [0, 0, 0, 257, 5, 5, 5, 5, 17, 29, 0, 109, 181, 31, 71, 17, 0, 463, 43, 659, 0, 7, 0, 0, 53, 97, 19, 0, 19, 0, 0, 19, 17, 13, 0, 29, 11, 101, 19, 17, 0, 13, 523, 0, 0, 197, 0, 31, 11, 1163, 0, 13, 1123, 29, 23, 0, 17, 211, 0, 0, 7, 17, 37, 7, 229, 1193, 0, 43, 13, 0, 0, 0, 37, 31, 0, 0, 2797, 0, 13, 29, 19, 0, 41, 19, 0, 17, 13, 4079, 59, 43, 19, 0, 19, 179, 293, 19, 0, 19, 0, 0],
    [0, 0, 7, 13, 41, 0, 59, 1831, 5, 5, 5, 5, 13, 0, 181, 257, 103, 41, 0, 0, 11, 0, 29, 43, 0, 0, 0, 17, 23, 809, 13, 0, 0, 0, 0, 0, 0, 79, 37, 197, 29, 7, 0, 0, 17, 43, 23, 3371, 0, 163, 3989, 17, 0, 0, 53, 0, 2719, 13, 0, 23, 79, 491, 31, 0, 0, 13, 29, 0, 17, 61, 887, 71, 0, 1093, 127, 13, 0, 157, 0, 463, 7, 0, 53, 7, 29, 47, 0, 0, 31, 2801, 83, 47, 13, 0, 0, 263, 11, 61, 1499, 17],
    [0, 43, 0, 0, 59, 131, 101, 683, 0, 13, 17, 2437, 5, 5, 5, 5, 577, 31, 0, 13, 23, 0, 7, 37, 0, 41, 0, 13, 0, 0, 0, 211, 139, 23, 17, 0, 13, 29, 41, 0, 0, 547, 19, 47, 13, 0, 139, 19, 241, 19, 67, 23, 0, 2411, 13, 0, 11, 103, 17, 19, 59, 7, 13, 17, 0, 0, 449, 0, 11, 0, 0, 157, 53, 0, 43, 3391, 167, 31, 37, 2347, 11, 0, 4259, 101, 23, 0, 239, 17, 0, 13, 0, 1931, 863, 1237, 0, 449, 43, 23, 163, 13],
    [5, 5, 5, 5, 67, 0, 13, 0, 79, 0, 0, 439, 0, 353, 239, 101, 5, 5, 5, 5, 0, 0, 17, 1091, 29, 23, 0, 0, 11, 509, 43, 0, 31, 13, 0, 409, 0, 331, 23, 0, 11, 13, 7, 23, 71, 53, 17, 389, 101, 131, 29, 13, 43, 0, 337, 1123, 59, 83, 227, 41, 47, 73, 0, 37, 617, 661, 31, 97, 13, 1709, 17, 79, 0, 37, 137, 0, 0, 457, 13, 0, 97, 7, 0, 1361, 0, 4787, 13, 73, 0, 23, 0, 0, 31, 0, 17, 0, 0, 0, 103, 109]
  ],
  [
    [0, 3, 5, 3, 0, 3, 0, 3, 0, 3, 37, 3, 0, 3, 0, 3, 5, 3, 5, 3, 3, 13, 3, 7, 3, 23, 3, 31, 3, 0, 3, 13, 3, 59, 3, 0, 3, 167, 3, 199, 0, 3, 0, 3, 0, 3, 0, 3, 13, 3, 41, 3, 0, 3, 0, 3, 0, 3, 13, 3, 3, 0, 3, 0, 3, 0, 3, 151, 3, 17, 3, 0, 3, 421, 3, 0, 3, 197, 3, 563, 41, 3, 113, 3, 11, 3, 0, 3, 0, 3, 0, 3, 29, 3, 0, 3, 2381, 3, 181, 3],
    [0, 7, 0, 0, 5, 5, 5, 5, 19, 0, 13, 17, 23, 19, 139, 0, 0, 557, 19, 0, 0, 0, 53, 0, 0, 0, 0, 239, 17, 0, 23, 163, 11, 0, 113, 17, 0, 13, 0, 83, 7, 0, 31, 7, 11, 13, 103, 0, 61, 101, 37, 251, 17, 47, 1621, 13, 0, 0, 1399, 17, 19, 29, 0, 13, 0, 19, 359, 113, 31, 367, 19, 41, 13, 127, 0, 19, 17, 19, 0, 53, 13, 17, 7, 523, 0, 271, 283, 29, 0, 0, 13, 43, 443, 73, 23, 37, 0, 0, 151, 467],
    [0, 0, 0, 0, 11, 47, 0, 13, 5, 5, 5, 5, 53, 0, 29, 0, 13, 23, 17, 113, 0, 7, 23, 17, 13, 83, 0, 197, 0, 0, 0, 31, 29, 739, 13, 23, 41, 0, 0, 4679, 17, 0, 13, 0, 0, 37, 401, 17, 0, 0, 0, 0, 0, 0, 67, 0, 137, 31, 29, 59, 7, 59, 0, 7, 17, 0, 0, 1753, 23, 13, 2081, 17, 0, 349, 2711, 491, 29, 107, 0, 13, 0, 0, 173, 163, 239, 0, 23, 13, 17, 977, 37, 31, 11, 0, 0, 17, 13, 53, 1153, 23],
    [0, 29, 7, 43, 0, 0, 17, 0, 67, 23, 0, 37, 5, 5, 5, 5, 0, 0, 3169, 547, 0, 13, 19, 0, 19, 43, 0, 19, 47, 19, 17, 13, 0, 173, 19, 0, 19, 0, 263, 19, 37, 7, 0, 0, 41, 29, 31, 607, 13, 0, 3187, 0, 11, 0, 17, 701, 0, 41, 13, 3853, 23, 0, 317, 0, 11, 61, 13, 271, 139, 2609, 53, 29, 31, 23, 0, 601, 557, 0, 17, 0, 7, 19, 67, 7, 89, 37, 19, 0, 19, 29, 0, 19, 643, 13, 457, 733, 571, 311, 19, 139],
    [5, 5, 5, 5, 0, 61, 37, 0, 0, 0, 13, 3323, 11, 17, 23, 53, 5, 5, 5, 5, 0, 71, 7, 0, 11, 79, 149, 101, 163, 661, 0, 59, 0, 61, 0, 31, 0, 13, 0, 0, 0, 0, 17, 53, 0, 13, 0, 0, 73, 181, 0, 37, 71, 0, 43, 13, 0, 47, 389, 1433, 101, 7, 0, 13, 0, 23, 17, 83, 103, 0, 2027, 89, 13, 0, 73, 373, 43, 1609, 23, 0, 13, 0, 89, 23, 179, 0, 2237, 59, 53, 0, 13, 0, 0, 0, 0, 31, 113, 1171, 313, 1879],
    [7, 17, 337, 7, 5, 5, 5, 5, 0, 47, 43, 29, 0, 0, 613, 47, 13, 139, 0, 23, 0, 193, 0, 0, 13, 17, 521, 281, 0, 29, 2477, 139, 43, 53, 13, 0, 383, 67, 167, 0, 19, 0, 7, 19, 0, 19, 37, 0, 0, 17, 19, 181, 19, 0, 0, 19, 37, 19, 673, 0, 0, 53, 0, 0, 83, 0, 97, 0, 2239, 13, 23, 193, 11, 17, 67, 0, 31, 163, 0, 13, 163, 7, 61, 47, 11, 59, 41, 13, 2473, 0, 283, 37, 0, 0, 0, 0, 13, 17, 0, 29],
    [0, 0, 0, 59, 137, 31, 53, 151, 5, 5, 5, 5, 263, 13, 0, 17, 0, 0, 4261, 0, 7, 13, 61, 7, 0, 283, 1019, 0, 67, 673, 0, 13, 11, 0, 83, 0, 0, 277, 47, 17, 0, 37, 29, 1637, 11, 137, 197, 73, 13, 317, 61, 383, 0, 431, 107, 0, 17, 23, 13, 1049, 29, 17, 7, 0, 0, 31, 13, 0, 0, 347, 0, 0, 2903, 233, 103, 23, 89, 419, 61, 0, 0, 631, 0, 3433, 0, 17, 29, 0, 109, 0, 0, 53, 151, 13, 0, 1409, 37, 71, 953, 31],
    [13, 7, 19, 17, 11, 257, 1499, 19, 193, 19, 13, 0, 5, 5, 5, 5, 19, 37, 61, 19, 17, 0, 107, 71, 53, 0, 163, 17, 0, 41, 0, 271, 1009, 157, 0, 317, 0, 13, 151, 29, 7, 0, 0, 7, 17, 13, 0, 353, 0, 23, 1051, 17, 521, 0, 31, 13, 79, 29, 193, 4211, 113, 19, 0, 13, 1997, 359, 19, 23, 17, 2531, 0, 19, 13, 19, 89, 17, 0, 0, 19, 1637, 13, 37, 7, 0, 0, 89, 0, 281, 43, 0, 13, 0, 11, 3307, 2879, 0, 769, 947, 0, 17]
  ],
  [
    [3, 0, 3, 23, 3, 0, 3, 19, 3, 19, 3, 0, 3, 5, 3, 5, 3, 13, 3, 19, 0, 3, 47, 3, 0, 3, 17, 3, 37, 3, 0, 3, 0, 3, 0, 3, 11, 3, 0, 3, 3, 31, 3, 13, 3, 0, 3, 0, 3, 23, 3, 131, 3, 73, 3, 1097, 3, 223, 3, 1697, 7, 3, 0, 3, 0, 3, 19, 3, 19, 3, 13, 3, 71, 3, 17, 3, 41, 3, 19, 3, 3, 0, 3, 0, 3, 0, 3, 311, 3, 631, 3, 599, 3, 47, 3, 0, 3, 13, 3, 47],
    [5, 5, 5, 5, 13, 43, 29, 311, 11, 17, 0, 41, 0, 83, 13, 0, 5, 5, 5, 5, 11, 0, 13, 0, 29, 0, 0, 0, 0, 71, 31, 0, 0, 17, 137, 0, 23, 0, 1103, 37, 0, 7, 79, 97, 0, 47, 593, 0, 0, 13, 29, 47, 131, 0, 23, 0, 31, 17, 53, 13, 0, 61, 17, 103, 0, 0, 0, 13, 29, 887, 157, 0, 0, 1153, 4973, 137, 13, 113, 43, 0, 7, 0, 0, 7, 13, 0, 17, 1979, 0, 61, 31, 191, 89, 233, 13, 131, 11, 41, 107, 83],
    [0, 13, 0, 47, 5, 5, 5, 5, 0, 197, 0, 13, 0, 0, 239, 821, 17, 71, 673, 31, 19, 17, 7, 19, 0, 19, 73, 0, 13, 61, 19, 53, 19, 0, 37, 19, 0, 19, 13, 0, 0, 0, 353, 1489, 0, 17, 13, 0, 193, 0, 0, 0, 0, 139, 3529, 229, 11, 61, 0, 23, 0, 7, 41, 29, 251, 487, 107, 139, 11, 17, 223, 0, 1597, 13, 47, 41, 53, 0, 197, 31, 11, 13, 19, 43, 19, 83, 71, 19, 0, 19, 89, 13, 23, 17, 19, 113, 19, 0, 193, 19],
    [7, 0, 59, 7, 17, 0, 0, 769, 5, 5, 5, 5, 43, 101, 563, 373, 11, 13, 131, 0, 23, 109, 0, 0, 0, 13, 47, 0, 11, 37, 0, 0, 0, 23, 29, 13, 251, 0, 0, 599, 11, 191, 7, 13, 103, 0, 0, 0, 0, 53, 0, 23, 13, 0, 0, 83, 79, 907, 149, 17, 13, 43, 0, 331, 331, 97, 4337, 0, 0, 0, 13, 0, 211, 0, 37, 2311, 17, 1087, 29, 281, 127, 7, 751, 41, 23, 0, 0, 619, 173, 0, 101, 317, 739, 0, 31, 0, 29, 13, 0, 613],
    [11, 0, 89, 29, 13, 41, 457, 79, 113, 103, 0, 149, 5, 5, 5, 5, 73, 107, 17, 43, 7, 29, 13, 7, 37, 23, 1289, 1249, 0, 131, 0, 71, 941, 0, 0, 0, 0, 0, 23, 0, 17, 19, 0, 23, 151, 0, 19, 17, 19, 13, 0, 19, 83, 19, 59, 47, 163, 0, 19, 13, 0, 0, 7, 0, 17, 29, 151, 13, 0, 37, 419, 17, 367, 79, 61, 233, 11, 0, 0, 53, 0, 0, 0, 31, 13, 103, 127, 367, 11, 23, 43, 29, 997, 0, 13, 17, 307, 0, 67, 101],
    [5, 5, 5, 5, 31, 0, 17, 47, 0, 109, 0, 13, 23, 0, 61, 0, 5, 5, 5, 5, 0, 0, 0, 137, 0, 0, 41, 0, 13, 0, 17, 4397, 0, 2887, 0, 37, 11, 0, 13, 41, 7, 0, 0, 7, 0, 0, 13, 0, 11, 127, 103, 0, 59, 2053, 17, 0, 0, 0, 0, 0, 11, 397, 0, 0, 31, 0, 149, 0, 43, 41, 877, 167, 47, 13, 97, 107, 23, 1583, 17, 0, 947, 13, 7, 17, 0, 0, 0, 0, 3821, 67, 79, 13, 191, 89, 23, 0, 271, 53, 31, 311],
    [19, 0, 43, 19, 5, 5, 5, 5, 11, 449, 19, 113, 19, 17, 2029, 19, 137, 13, 0, 311, 11, 7, 23, 67, 43, 13, 59, 31, 197, 503, 37, 29, 0, 0, 0, 13, 0, 17, 449, 0, 211, 0, 17, 13, 79, 0, 229, 41, 0, 29, 0, 0, 13, 31, 263, 127, 107, 137, 0, 0, 7, 0, 19, 7, 19, 353, 17, 19, 23, 19, 13, 0, 223, 0, 19, 29, 19, 0, 317, 19, 67, 1951, 59, 83, 131, 0, 23, 31, 0, 0, 17, 61, 0, 29, 83, 0, 11, 13, 137, 23],
    [0, 17, 7, 61, 13, 89, 131, 0, 5, 5, 5, 5, 41, 0, 13, 53, 457, 0, 127, 0, 0, 379, 13, 0, 59, 17, 277, 23, 863, 557, 3461, 43, 229, 101, 0, 0, 233, 0, 79, 131, 0, 7, 31, 53, 149, 109, 0, 0, 0, 13, 823, 0, 0, 43, 163, 2237, 11, 1873, 0, 13, 23, 71, 29, 1061, 677, 1783, 0, 13, 11, 0, 37, 3701, 0, 17, 359, 0, 13, 0, 59, 0, 7, 0, 73, 7, 13, 0, 0, 0, 53, 2731, 727, 23, 71, 229, 13, 179, 97, 17, 173, 0]
  ],
  [
    [0, 3, 13, 3, 0, 3, 0, 3, 5, 3, 5, 3, 11, 3, 43, 3, 41, 3, 97, 3, 3, 0, 3, 233, 3, 61, 3, 23, 3, 13, 3, 17, 3, 0, 3, 0, 3, 853, 3, 13, 0, 3, 29, 3, 0, 3, 137, 3, 17, 3, 313, 3, 0, 3, 491, 3, 13, 3, 0, 3, 3, 7, 3, 31, 3, 0, 3, 1951, 3, 0, 3, 3307, 3, 23, 3, 0, 3, 1409, 3, 17, 73, 3, 13, 3, 0, 3, 29, 3, 0, 3, 449, 3, 53, 3, 0, 3, 17, 3, 89, 3],
    [7, 23, 37, 7, 0, 0, 109, 0, 13, 0, 0, 0, 5, 5, 5, 5, 0, 839, 13, 2447, 0, 19, 113, 0, 41, 0, 13, 0, 19, 0, 0, 19, 191, 19, 101, 0, 211, 41, 17, 29, 0, 43, 7, 17, 31, 0, 0, 37, 127, 683, 229, 97, 523, 13, 2131, 0, 67, 29, 0, 0, 17, 13, 83, 0, 97, 23, 0, 17, 0, 599, 647, 13, 11, 83, 4391, 0, 1861, 0, 23, 0, 19, 7, 1531, 19, 11, 19, 2423, 107, 13, 0, 19, 17, 19, 67, 0, 19, 937, 19, 13, 461],
    [5, 5, 5, 5, 0, 13, 23, 31, 0, 0, 53, 0, 0, 0, 1607, 13, 5, 5, 5, 5, 7, 89, 0, 7, 71, 0, 17, 59, 0, 0, 0, 0, 11, 31, 257, 0, 229, 0, 2729, 0, 13, 199, 37, 223, 11, 41, 0, 0, 0, 0, 13, 0, 23, 0, 127, 0, 233, 0, 41, 1291, 47, 389, 7, 419, 0, 257, 47, 31, 107, 1063, 23, 937, 0, 239, 17, 0, 101, 13, 4903, 0, 0, 0, 1181, 59, 67, 13, 347, 37, 29, 3037, 0, 0, 43, 31, 0, 13, 73, 37, 17, 0],
    [0, 7, 13, 101, 5, 5, 5, 5, 0, 17, 61, 23, 71, 0, 857, 0, 0, 127, 37, 157, 0, 0, 31, 41, 0, 59, 43, 1783, 53, 13, 0, 0, 179, 17, 1031, 2591, 0, 181, 61, 13, 7, 0, 19, 7, 19, 557, 0, 13, 31, 19, 2347, 0, 1459, 601, 19, 251, 13, 17, 0, 19, 0, 73, 17, 0, 13, 0, 41, 1373, 0, 3407, 1427, 151, 509, 97, 13, 23, 227, 257, 0, 41, 0, 59, 7, 29, 1217, 197, 17, 73, 0, 47, 0, 0, 11, 0, 0, 47, 787, 0, 0, 43],
    [0, 53, 0, 23, 43, 0, 107, 619, 5, 5, 5, 5, 0, 37, 179, 727, 17, 599, 13, 67, 0, 7, 0, 0, 0, 0, 13, 0, 29, 193, 0, 0, 223, 2677, 2803, 0, 1487, 31, 0, 181, 0, 47, 0, 0, 337, 17, 1933, 47, 349, 23, 0, 641, 11, 13, 29, 43, 157, 2113, 37, 0, 7, 13, 0, 7, 11, 2069, 0, 23, 587, 17, 0, 13, 29, 0, 397, 0, 67, 43, 0, 193, 241, 0, 0, 0, 113, 0, 53, 41, 13, 0, 541, 0, 0, 17, 109, 73, 0, 31, 13, 89],
    [0, 19, 7, 0, 17, 13, 19, 929, 19, 41, 67, 17, 5, 5, 5, 5, 0, 0, 19, 0, 0, 281, 0, 13, 11, 433, 31, 61, 17, 0, 109, 53, 13, 43, 0, 17, 23, 0, 233, 0, 13, 7, 1327, 37, 0, 0, 0, 67, 0, 173, 13, 59, 17, 37, 23, 61, 0, 71, 0, 17, 19, 263, 0, 19, 47, 19, 0, 29, 1697, 113, 19, 83, 19, 0, 0, 19, 17, 13, 0, 4937, 7, 17, 43, 7, 0, 13, 31, 491, 2647, 2039, 349, 0, 0, 0, 0, 13, 0, 0, 37, 1571],
    [5, 5, 5, 5, 0, 0, 0, 0, 521, 823, 881, 89, 29, 0, 71, 31, 5, 5, 5, 5, 0, 0, 7, 17, 0, 251, 79, 4861, 23, 13, 41, 0, 167, 163, 0, 1669, 0, 401, 29, 13, 17, 31, 73, 97, 0, 107, 23, 13, 37, 53, 0, 0, 0, 0, 113, 389, 13, 727, 0, 23, 41, 7, 269, 0, 13, 409, 0, 523, 83, 0, 0, 17, 11, 41, 13, 31, 149, 0, 0, 0, 0, 0, 13, 37, 11, 4297, 0, 113, 17, 691, 0, 0, 23, 37, 0, 17, 101, 647, 0, 47],
    [7, 0, 0, 7, 5, 5, 5, 5, 13, 0, 1303, 1549, 2857, 0, 37, 107, 2593, 0, 13, 97, 23, 0, 19, 59, 19, 29, 13, 19, 0, 19, 17, 0, 11, 23, 19, 313, 19, 211, 83, 19, 61, 0, 7, 79, 11, 47, 0, 239, 103, 1553, 73, 23, 0, 13, 17, 257, 31, 1787, 877, 37, 0, 13, 0, 0, 0, 0, 109, 43, 61, 29, 0, 13, 0, 2297, 157, 0, 3271, 0, 17, 53, 613, 7, 0, 17, 23, 163, 19, 307, 13, 43, 31, 19, 0, 19, 41, 29, 61, 23, 13, 0]
  ],
  [
    [3, 0, 3, 191, 3, 5, 3, 5, 3, 47, 3, 577, 3, 0, 3, 47, 3, 31, 3, 0, 7, 3, 19, 3, 19, 3, 53, 3, 0, 3, 263, 3, 0, 3, 19, 3, 19, 3, 0, 3, 3, 13, 3, 0, 3, 229, 3, 0, 3, 29, 3, 13, 3, 17, 3, 41, 3, 727, 3, 0, 0, 3, 7, 3, 0, 3, 61, 3, 13, 3, 37, 3, 43, 3, 73, 3, 11, 3, 13, 3, 3, 19, 3, 47, 3, 41, 3, 0, 3, 71, 3, 19, 3, 19, 3, 0, 3, 23, 3, 137],
    [0, 7, 0, 13, 0, 0, 31, 277, 5, 5, 5, 5, 13, 281, 67, 0, 53, 0, 0, 17, 13, 0, 241, 151, 0, 23, 0, 89, 43, 0, 13, 2777, 31, 0, 61, 2129, 11, 367, 23, 103, 7, 17, 149, 7, 53, 181, 71, 0, 11, 1013, 0, 67, 0, 0, 0, 0, 73, 13, 1063, 97, 11, 0, 29, 41, 167, 13, 31, 197, 617, 0, 0, 0, 97, 0, 2251, 13, 59, 71, 0, 43, 29, 0, 7, 13, 0, 0, 0, 0, 821, 17, 3313, 271, 13, 211, 0, 2729, 0, 0, 251, 607],
    [17, 0, 0, 71, 0, 67, 83, 17, 11, 13, 251, 1861, 5, 5, 5, 5, 0, 83, 0, 13, 11, 7, 0, 0, 17, 0, 79, 13, 41, 881, 23, 17, 151, 29, 71, 43, 13, 0, 3049, 0, 19, 0, 67, 19, 13, 19, 0, 73, 17, 0, 19, 0, 19, 131, 13, 17, 0, 19, 227, 29, 7, 0, 13, 7, 0, 233, 101, 1033, 0, 0, 0, 0, 17, 0, 53, 0, 23, 29, 173, 17, 0, 23, 0, 61, 967, 0, 787, 0, 0, 13, 0, 139, 79, 409, 23, 0, 11, 0, 0, 13],
    [5, 5, 5, 5, 23, 0, 13, 0, 0, 97, 31, 0, 0, 43, 17, 109, 5, 5, 5, 5, 29, 0, 23, 61, 0, 0, 37, 107, 0, 73, 4507, 0, 89, 13, 0, 23, 31, 1733, 17, 2543, 0, 7, 0, 17, 0, 239, 29, 53, 59, 41, 0, 13, 1811, 241, 0, 73, 11, 0, 4153, 331, 17, 0, 43, 109, 29, 0, 0, 17, 11, 0, 31, 37, 0, 271, 181, 101, 0, 0, 13, 61, 7, 47, 0, 7, 17, 839, 13, 47, 0, 83, 29, 17, 41, 0, 547, 0, 31, 131, 587, 23],
    [0, 0, 17, 13, 5, 5, 5, 5, 107, 19, 1489, 0, 13, 1301, 19, 0, 11, 29, 457, 19, 13, 37, 7, 139, 257, 31, 17, 23, 11, 0, 13, 443, 0, 199, 67, 0, 47, 53, 0, 263, 11, 89, 97, 103, 0, 277, 0, 137, 769, 2371, 17, 0, 3163, 0, 3511, 0, 4481, 13, 0, 31, 23, 7, 1259, 0, 0, 13, 19, 0, 19, 0, 41, 19, 0, 19, 17, 13, 37, 167, 19, 71, 0, 137, 241, 13, 691, 31, 911, 0, 0, 0, 571, 23, 13, 0, 1607, 199, 0, 1193, 17, 2399],
    [7, 23, 73, 7, 29, 173, 1553, 0, 5, 5, 5, 5, 163, 0, 23, 0, 0, 317, 59, 13, 59, 0, 0, 523, 127, 67, 4513, 13, 0, 0, 29, 0, 0, 17, 0, 0, 13, 467, 0, 4253, 31, 0, 7, 0, 13, 83, 0, 43, 29, 0, 1657, 109, 0, 2437, 13, 271, 83, 17, 0, 0, 0, 37, 13, 0, 61, 23, 107, 127, 0, 43, 0, 0, 0, 0, 29, 0, 11, 0, 23, 0, 79, 7, 0, 23, 0, 0, 17, 0, 11, 13, 337, 41, 29, 0, 419, 53, 0, 0, 1303, 13],
    [41, 0, 0, 31, 61, 307, 13, 1117, 0, 101, 73, 197, 5, 5, 5, 5, 17, 47, 0, 23, 7, 17, 0, 7, 103, 19, 0, 37, 53, 31, 19, 3529, 19, 13, 1091, 19, 11, 19, 0, 0, 643, 13, 2659, 29, 0, 17, 1583, 0, 11, 929, 1249, 13, 23, 0, 0, 401, 41, 0, 521, 461, 11, 29, 7, 31, 97, 167, 751, 0, 13, 17, 23, 941, 59, 313, 79, 0, 1579, 0, 13, 0, 683, 0, 19, 0, 19, 47, 13, 19, 0, 19, 4561, 47, 2111, 17, 19, 947, 19, 113, 43, 19],
    [5, 5, 5, 5, 17, 0, 157, 227, 11, 71, 173, 17, 13, 263, 29, 0, 5, 5, 5, 5, 11, 41, 37, 0, 0, 181, 0, 0, 17, 1181, 13, 0, 29, 89, 41, 17, 389, 271, 0, 109, 7, 0, 3803, 7, 23, 0, 59, 0, 151, 3467, 0, 0, 17, 0, 43, 0, 0, 13, 29, 17, 0, 0, 23, 0, 41, 13, 0, 37, 0, 0, 151, 0, 643, 1163, 2903, 13, 17, 37, 31, 0, 199, 17, 7, 13, 0, 131, 53, 83, 127, 0, 701, 67, 13, 0, 193, 101, 11, 857, 83, 0]
  ],
  [
    [5, 3, 5, 3, 0, 3, 151, 3, 0, 3, 13, 3, 29, 3, 37, 3, 5, 3, 5, 3, 3, 7, 3, 59, 3, 41, 3, 1069, 3, 173, 3, 1447, 3, 449, 3, 457, 3, 13, 3, 31, 0, 3, 0, 3, 23, 3, 463, 3, 0, 3, 1061, 3, 11, 3, 0, 3, 29, 3, 17, 3, 3, 0, 3, 7, 3, 31, 3, 233, 3, 547, 3, 0, 3, 4051, 3, 23, 3, 0, 3, 0, 13, 3, 1193, 3, 0, 3, 43, 3, 37, 3, 13, 3, 0, 3, 277, 3, 0, 3, 0, 3],
    [0, 0, 7, 23, 5, 5, 5, 5, 97, 37, 0, 1531, 11, 269, 0, 0, 13, 17, 0, 59, 31, 59, 17, 0, 11, 29, 0, 149, 0, 67, 47, 211, 0, 0, 13, 53, 0, 151, 0, 223, 0, 7, 13, 157, 0, 139, 17, 61, 19, 23, 193, 19, 101, 19, 31, 0, 0, 79, 19, 41, 0, 227, 0, 53, 43, 223, 67, 23, 109, 13, 17, 761, 0, 317, 167, 59, 0, 503, 3631, 13, 7, 191, 181, 7, 71, 0, 3361, 13, 673, 41, 0, 0, 0, 0, 17, 29, 13, 0, 0, 37],
    [0, 0, 0, 179, 37, 17, 0, 0, 5, 5, 5, 5, 0, 13, 0, 61, 0, 59, 2393, 0, 43, 13, 7, 0, 0, 211, 281, 199, 0, 17, 0, 13, 659, 2269, 173, 0, 23, 0, 89, 0, 0, 23, 0, 31, 0, 0, 163, 239, 13, 37, 0, 3677, 149, 17, 23, 0, 0, 0, 13, 47, 89, 7, 769, 0, 0, 0, 13, 41, 0, 31, 0, 43, 11, 59, 79, 0, 0, 17, 0, 0, 157, 53, 17, 0, 11, 0, 431, 0, 797, 0, 0, 0, 0, 13, 37, 0, 0, 1093, 709, 0],
    [7, 0, 0, 7, 0, 19, 0, 0, 0, 29, 13, 47, 5, 5, 5, 5, 541, 19, 0, 17, 0, 101, 953, 0, 31, 577, 53, 43, 23, 71, 0, 0, 11, 3823, 1327, 29, 17, 13, 739, 167, 0, 17, 7, 0, 11, 13, 23, 59, 0, 43, 0, 0, 0, 29, 1451, 13, 109, 0, 31, 23, 61, 823, 19, 13, 19, 17, 491, 19, 0, 19, 0, 0, 13, 0, 19, 4621, 19, 0, 113, 19, 13, 7, 73, 0, 31, 0, 0, 419, 61, 17, 13, 79, 23, 2129, 353, 67, 0, 29, 0, 4943],
    [5, 5, 5, 5, 11, 43, 0, 13, 389, 421, 37, 0, 67, 31, 0, 0, 5, 5, 5, 5, 7, 0, 29, 7, 13, 0, 0, 0, 47, 0, 101, 17, 239, 23, 13, 0, 0, 881, 0, 173, 29, 0, 13, 0, 53, 59, 0, 31, 17, 67, 97, 23, 137, 41, 0, 17, 61, 0, 0, 137, 149, 607, 7, 0, 73, 1621, 29, 0, 0, 13, 0, 0, 17, 31, 0, 0, 0, 0, 43, 13, 1741, 0, 0, 599, 23, 971, 67, 13, 0, 0, 73, 0, 11, 127, 2011, 0, 13, 23, 929, 59],
    [103, 7, 31, 0, 5, 5, 5, 5, 0, 0, 1063, 0, 0, 13, 17, 4079, 0, 0, 0, 29, 0, 13, 151, 0, 113, 23, 19, 167, 19, 1399, 0, 13, 0, 19, 43, 0, 0, 29, 17, 79, 7, 701, 0, 7, 1523, 0, 0, 853, 13, 1097, 37, 0, 11, 0, 0, 743, 43, 47, 13, 251, 17, 41, 31, 0, 11, 0, 13, 17, 107, 4993, 0, 4799, 73, 0, 41, 577, 587, 719, 0, 139, 19, 419, 7, 19, 17, 19, 0, 0, 31, 23, 19, 17, 19, 13, 0, 19, 1801, 19, 73, 127],
    [13, 191, 17, 397, 0, 359, 29, 0, 5, 5, 5, 5, 11, 0, 0, 47, 1021, 31, 0, 53, 263, 7, 467, 521, 11, 373, 17, 0, 109, 0, 23, 71, 0, 0, 179, 337, 523, 13, 107, 89, 0, 103, 113, 199, 0, 13, 0, 53, 4517, 499, 17, 31, 211, 151, 2143, 13, 0, 0, 0, 97, 7, 43, 509, 7, 0, 563, 0, 443, 29, 0, 0, 59, 13, 61, 17, 83, 23, 31, 67, 0, 13, 23, 41, 47, 1213, 0, 1481, 0, 1433, 0, 13, 1783, 53, 0, 23, 41, 0, 0, 17, 0],
    [0, 0, 7, 0, 23, 2777, 31, 13, 0, 17, 79, 37, 5, 5, 5, 5, 13, 23, 0, 43, 227, 0, 23, 229, 13, 293, 0, 113, 0, 1667, 1733, 599, 31, 17, 13, 23, 0, 53, 47, 0, 37, 7, 13, 3613, 19, 73, 0, 19, 0, 19, 0, 421, 2957, 0, 19, 263, 19, 17, 487, 19, 0, 83, 17, 29, 0, 53, 31, 0, 23, 13, 0, 73, 11, 379, 3301, 613, 79, 191, 0, 13, 7, 29, 103, 7, 11, 37, 17, 13, 409, 233, 43, 0, 31, 0, 0, 1307, 13, 0, 0, 23]
  ],
  [
    [3, 0, 3, 0, 3, 0, 3, 431, 3, 0, 3, 61, 3, 5, 3, 5, 3, 23, 3, 0, 0, 3, 7, 3, 0, 3, 0, 3, 11, 3, 139, 3, 17, 3, 503, 3, 0, 3, 0, 3, 3, 0, 3, 29, 3, 79, 3, 19, 3, 13, 3, 43, 3, 31, 3, 373, 3, 89, 3, 13, 0, 3, 727, 3, 47, 3, 0, 3, 23, 3, 47, 3, 0, 3, 347, 3, 13, 3, 281, 3, 3, 0, 3, 0, 3, 17, 3, 29, 3, 0, 3, 0, 3, 0, 3, 73, 3, 0, 3, 23],
    [5, 5, 5, 5, 0, 0, 0, 43, 31, 23, 0, 13, 0, 0, 29, 0, 5, 5, 5, 5, 17, 0, 47, 0, 0, 163, 499, 17, 13, 41, 233, 0, 29, 0, 0, 181, 0, 2069, 13, 79, 0, 0, 7, 83, 17, 0, 13, 0, 103, 0, 271, 17, 0, 227, 83, 89, 4801, 541, 29, 0, 23, 0, 37, 71, 277, 0, 89, 0, 17, 389, 0, 0, 37, 13, 349, 17, 11, 73, 0, 443, 107, 7, 0, 277, 61, 0, 0, 0, 11, 109, 0, 13, 17, 47, 71, 0, 1229, 0, 59, 17],
    [0, 19, 0, 0, 5, 5, 5, 5, 19, 0, 17, 19, 0, 19, 23, 0, 0, 13, 19, 0, 7, 0, 0, 7, 61, 13, 0, 29, 0, 0, 971, 31, 53, 0, 17, 13, 11, 149, 37, 0, 83, 0, 73, 13, 449, 29, 0, 907, 11, 97, 41, 47, 13, 0, 0, 0, 433, 31, 17, 0, 11, 0, 7, 17, 0, 19, 0, 149, 179, 0, 13, 29, 19, 449, 163, 19, 1291, 19, 23, 0, 17, 199, 211, 23, 101, 1039, 0, 17, 0, 29, 0, 31, 0, 41, 0, 0, 59, 13, 1283, 277],
    [0, 7, 0, 47, 13, 53, 23, 0, 5, 5, 5, 5, 31, 229, 13, 1699, 29, 17, 3659, 23, 11, 131, 13, 37, 73, 241, 1229, 719, 0, 0, 137, 193, 271, 37, 239, 661, 43, 0, 1709, 71, 7, 0, 251, 7, 0, 0, 17, 941, 0, 13, 73, 0, 23, 0, 103, 541, 0, 3697, 3851, 13, 0, 0, 257, 43, 137, 0, 283, 13, 47, 0, 17, 41, 31, 67, 47, 0, 13, 109, 37, 1759, 0, 151, 7, 0, 13, 43, 0, 0, 0, 0, 53, 0, 149, 101, 13, 0, 11, 0, 0, 0],
    [0, 13, 0, 349, 0, 17, 1013, 67, 0, 383, 0, 13, 5, 5, 5, 5, 211, 0, 827, 103, 47, 7, 19, 163, 19, 0, 47, 19, 13, 17, 733, 0, 73, 139, 19, 31, 19, 0, 13, 19, 0, 43, 0, 0, 23, 149, 13, 139, 331, 401, 1009, 0, 0, 17, 0, 29, 11, 23, 73, 0, 7, 31, 23, 7, 67, 131, 0, 0, 11, 61, 0, 0, 0, 13, 257, 23, 0, 17, 2693, 0, 11, 13, 17, 0, 0, 0, 19, 0, 19, 107, 0, 13, 0, 19, 173, 31, 467, 47, 19, 29],
    [5, 5, 5, 5, 239, 0, 4463, 2111, 0, 61, 0, 0, 17, 0, 41, 439, 5, 5, 5, 5, 0, 839, 0, 73, 0, 13, 0, 0, 11, 727, 0, 0, 661, 0, 0, 13, 17, 61, 0, 37, 11, 7, 29, 13, 41, 0, 0, 0, 0, 23, 31, 0, 13, 53, 0, 47, 241, 41, 151, 107, 13, 599, 101, 307, 0, 17, 4003, 23, 37, 1489, 13, 977, 983, 1741, 4297, 0, 31, 787, 2053, 0, 7, 53, 0, 7, 3967, 0, 29, 2129, 0, 17, 1039, 97, 43, 0, 0, 487, 0, 13, 0, 0],
    [11, 47, 227, 701, 5, 5, 5, 5, 97, 0, 307, 0, 0, 29, 13, 0, 0, 433, 0, 677, 0, 0, 7, 887, 17, 179, 43, 107, 607, 0, 367, 17, 0, 0, 37, 41, 23, 0, 59, 29, 19, 23, 0, 19, 0, 19, 1031, 3631, 17, 13, 19, 563, 19, 157, 23, 17, 67, 19, 353, 13, 157, 7, 263, 0, 79, 31, 0, 13, 0, 71, 0, 101, 17, 0, 2843, 719, 11, 0, 41, 17, 809, 1091, 0, 1423, 13, 113, 61, 227, 11, 307, 0, 0, 0, 67, 13, 4973, 17, 0, 0, 31],
    [7, 13, 0, 7, 43, 2879, 0, 179, 5, 5, 5, 5, 227, 73, 17, 181, 53, 163, 1087, 83, 31, 173, 353, 103, 47, 0, 29, 67, 13, 37, 47, 0, 131, 0, 0, 0, 11, 113, 13, 73, 0, 97, 7, 17, 29, 0, 13, 157, 11, 2281, 0, 4229, 0, 0, 31, 43, 0, 71, 79, 23, 11, 0, 1607, 0, 439, 229, 199, 17, 2273, 197, 29, 0, 89, 13, 37, 131, 0, 43, 997, 0, 31, 7, 0, 0, 17, 0, 41, 0, 29, 0, 0, 13, 23, 0, 0, 239, 0, 227, 107, 41]
  ],
  [
    [0, 3, 0, 3, 11, 3, 29, 3, 5, 3, 5, 3, 277, 3, 331, 3, 0, 3, 13, 3, 3, 0, 3, 7, 3, 0, 3, 79, 3, 0, 3, 83, 3, 0, 3, 97, 3, 17, 3, 1901, 37, 3, 17, 3, 71, 3, 23, 3, 53, 3, 29, 3, 0, 3, 3137, 3, 241, 3, 193, 3, 3, 13, 3, 0, 3, 659, 3, 2357, 3, 59, 3, 13, 3, 1759, 3, 31, 3, 269, 3, 0, 0, 3, 821, 3, 0, 3, 0, 3, 13, 3, 17, 3, 11, 3, 29, 3, 0, 3, 13, 3],
    [0, 7, 19, 0, 19, 13, 37, 19, 0, 19, 0, 1571, 5, 5, 5, 5, 19, 47, 0, 19, 23, 53, 229, 13, 0, 17, 0, 0, 83, 0, 31, 263, 13, 23, 0, 0, 0, 101, 0, 0, 7, 127, 0, 7, 0, 491, 1889, 991, 0, 17, 13, 23, 11, 163, 0, 0, 31, 0, 0, 1453, 0, 19, 0, 29, 11, 43, 19, 0, 19, 139, 421, 19, 0, 17, 0, 0, 443, 13, 19, 0, 37, 29, 7, 139, 23, 13, 1483, 0, 1753, 0, 31, 47, 193, 3023, 509, 13, 0, 17, 0, 149],
    [5, 5, 5, 5, 127, 0, 0, 421, 17, 863, 73, 0, 11, 419, 1129, 17, 5, 5, 5, 5, 41, 7, 0, 787, 11, 23, 0, 0, 509, 13, 103, 2341, 17, 41, 29, 389, 0, 311, 23, 13, 0, 59, 137, 23, 191, 31, 37, 13, 113, 709, 0, 53, 29, 3319, 0, 0, 13, 97, 757, 0, 7, 17, 4729, 7, 13, 61, 2267, 0, 167, 229, 0, 0, 0, 0, 13, 571, 41, 89, 29, 31, 337, 113, 13, 137, 263, 17, 151, 0, 89, 23, 373, 37, 379, 61, 43, 59, 29, 67, 0, 181],
    [31, 139, 7, 17, 5, 5, 5, 5, 13, 0, 127, 41, 23, 569, 0, 281, 2749, 0, 13, 0, 17, 29, 0, 19, 0, 19, 13, 17, 0, 0, 19, 67, 19, 61, 31, 19, 0, 19, 0, 373, 0, 7, 2089, 0, 17, 0, 71, 29, 0, 0, 43, 17, 0, 13, 41, 1481, 0, 0, 79, 0, 31, 13, 0, 0, 2297, 29, 47, 0, 17, 53, 83, 13, 11, 0, 887, 17, 23, 71, 0, 211, 7, 23, 19, 7, 11, 0, 37, 19, 13, 19, 97, 29, 17, 59, 19, 0, 19, 41, 13, 17],
    [89, 0, 401, 71, 23, 13, 43, 37, 5, 5, 5, 5, 79, 0, 53, 13, 2089, 23, 29, 0, 0, 181, 7, 13, 293, 0, 587, 0, 43, 0, 149, 0, 11, 167, 17, 23, 29, 0, 2063, 191, 13, 0, 53, 0, 11, 0, 0, 349, 101, 31, 13, 113, 0, 0, 0, 2339, 0, 0, 17, 0, 307, 7, 41, 17, 0, 0, 0, 59, 23, 829, 0, 1301, 4787, 199, 857, 41, 4987, 13, 0, 43, 17, 37, 61, 31, 449, 13, 23, 17, 0, 47, 1097, 0, 0, 0, 1871, 13, 4457, 179, 0, 23],
    [7, 0, 13, 7, 11, 29, 0, 2731, 283, 23, 2551, 0, 5, 5, 5, 5, 313, 17, 0, 0, 0, 257, 17, 181, 0, 653, 83, 23, 0, 13, 0, 29, 53, 0, 0, 43, 947, 83, 31, 13, 97, 19, 7, 0, 0, 3299, 17, 13, 19, 29, 61, 19, 103, 19, 0, 0, 13, 37, 19, 0, 23, 271, 617, 421, 13, 59, 0, 547, 0, 317, 17, 1277, 139, 23, 13, 29, 353, 337, 61, 179, 1471, 7, 13, 41, 2711, 149, 139, 311, 0, 0, 0, 23, 11, 29, 17, 0, 0, 0, 31, 97],
    [5, 5, 5, 5, 281, 17, 0, 311, 13, 487, 293, 0, 0, 43, 23, 0, 5, 5, 5, 5, 7, 167, 0, 7, 397, 0, 13, 31, 0, 17, 0, 0, 739, 257, 0, 0, 0, 127, 0, 641, 353, 0, 37, 0, 0, 0, 79, 211, 41, 0, 181, 67, 11, 13, 233, 173, 0, 0, 2381, 0, 229, 13, 7, 0, 11, 23, 0, 0, 0, 0, 47, 13, 0, 463, 0, 0, 223, 17, 23, 71, 29, 401, 17, 23, 43, 0, 2083, 31, 13, 89, 53, 251, 0, 103, 389, 0, 0, 37, 13, 0],
    [19, 7, 0, 19, 5, 5, 5, 5, 31, 3583, 19, 0, 11, 0, 0, 13, 0, 19, 37, 17, 0, 0, 47, 13, 11, 0, 41, 0, 467, 0, 2371, 137, 13, 29, 4909, 53, 17, 1303, 653, 41, 7, 17, 31, 7, 269, 0, 0, 0, 163, 97, 13, 3323, 23, 269, 439, 0, 3853, 0, 103, 29, 347, 0, 19, 53, 19, 17, 73, 19, 31, 19, 23, 673, 179, 0, 19, 0, 19, 13, 0, 19, 151, 3461, 7, 0, 0, 13, 0, 89, 0, 17, 601, 43, 37, 47, 2963, 13, 0, 3137, 4447, 47]
  ],
  [
    [3, 43, 3, 13, 3, 5, 3, 5, 3, 0, 3, 487, 3, 29, 3, 19, 3, 19, 3, 23, 13, 3, 157, 3, 0, 3, 67, 3, 0, 3, 13, 3, 163, 3, 131, 3, 59, 3, 0, 3, 3, 103, 3, 0, 3, 0, 3, 17, 3, 0, 3, 863, 3, 1471, 3, 0, 3, 13, 3, 1087, 7, 3, 19, 3, 17, 3, 2579, 3, 11, 3, 23, 3, 281, 3, 19, 3, 19, 3, 3889, 3, 3, 373, 3, 13, 3, 0, 3, 0, 3, 31, 3, 83, 3, 0, 3, 17, 3, 0, 3, 293],
    [29, 61, 7, 569, 0, 0, 17, 0, 5, 5, 5, 5, 251, 0, 197, 47, 11, 4493, 31, 13, 0, 0, 0, 0, 37, 769, 29, 13, 11, 61, 17, 1669, 0, 2293, 0, 0, 13, 1867, 0, 0, 11, 7, 0, 0, 13, 131, 1433, 0, 0, 0, 2381, 41, 43, 0, 13, 2663, 0, 23, 0, 0, 101, 311, 13, 0, 229, 0, 59, 0, 1693, 37, 29, 2087, 73, 107, 233, 23, 283, 4423, 17, 173, 7, 41, 103, 7, 163, 53, 193, 241, 29, 13, 0, 151, 907, 0, 41, 0, 773, 0, 73, 13],
    [11, 173, 233, 23, 0, 199, 13, 31, 43, 0, 0, 0, 5, 5, 5, 5, 41, 277, 67, 109, 0, 19, 7, 0, 0, 503, 19, 1601, 19, 0, 53, 19, 47, 13, 613, 37, 127, 17, 19, 157, 0, 13, 17, 571, 431, 0, 79, 83, 0, 23, 0, 13, 0, 0, 137, 67, 499, 0, 83, 43, 0, 7, 2543, 73, 37, 0, 17, 23, 13, 101, 2837, 0, 1553, 0, 0, 0, 11, 0, 13, 127, 19, 0, 0, 19, 0, 19, 13, 0, 11, 131, 17, 191, 19, 31, 0, 19, 2179, 19, 641, 71],
    [5, 5, 5, 5, 0, 461, 89, 0, 439, 67, 29, 107, 13, 0, 0, 43, 5, 5, 5, 5, 13, 0, 31, 3541, 41, 17, 97, 0, 29, 0, 13, 283, 823, 0, 0, 0, 11, 41, 0, 0, 0, 23, 7, 0, 83, 73, 61, 0, 11, 17, 0, 0, 0, 0, 23, 0, 967, 13, 1307, 499, 11, 457, 1123, 79, 0, 13, 191, 0, 0, 0, 0, 73, 29, 17, 61, 13, 113, 2731, 101, 0, 0, 7, 31, 13, 71, 1697, 43, 2969, 269, 3413, 0, 0, 13, 0, 0, 0, 0, 17, 29, 0],
    [67, 0, 41, 83, 5, 5, 5, 5, 11, 13, 3089, 31, 131, 47, 61, 17, 0, 353, 0, 13, 7, 53, 131, 7, 0, 37, 0, 13, 23, 0, 1049, 673, 17, 0, 59, 0, 13, 31, 0, 17, 139, 29, 19, 0, 13, 41, 23, 19, 0, 19, 0, 0, 0, 73, 13, 109, 17, 139, 41, 19, 0, 17, 7, 0, 43, 239, 167, 29, 0, 0, 37, 31, 71, 0, 0, 4217, 0, 701, 53, 73, 107, 47, 163, 0, 0, 17, 0, 47, 41, 13, 59, 349, 23, 0, 113, 0, 11, 31, 0, 13],
    [83, 7, 673, 17, 853, 211, 13, 947, 5, 5, 5, 5, 29, 0, 0, 0, 0, 619, 509, 0, 17, 0, 0, 41, 0, 0, 31, 17, 241, 71, 0, 2297, 59, 13, 0, 97, 47, 397, 29, 0, 7, 13, 2647, 7, 17, 0, 251, 101, 97, 0, 107, 13, 31, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 61, 0, 37, 41, 0, 11, 103, 149, 43, 0, 751, 277, 17, 0, 79, 13, 41, 11, 0, 7, 0, 23, 181, 13, 0, 59, 1103, 0, 61, 17, 43, 0, 89, 53, 23, 317, 17],
    [73, 19, 137, 13, 587, 0, 19, 29, 19, 89, 17, 19, 5, 5, 5, 5, 11, 71, 19, 0, 13, 7, 557, 127, 313, 23, 73, 43, 11, 67, 13, 37, 2393, 0, 17, 0, 383, 1553, 23, 0, 11, 31, 0, 23, 0, 0, 0, 0, 0, 43, 0, 29, 0, 4057, 0, 0, 0, 13, 17, 61, 7, 593, 47, 7, 0, 13, 67, 0, 0, 29, 19, 0, 19, 311, 0, 13, 0, 19, 0, 2237, 17, 97, 2273, 13, 0, 151, 71, 17, 1321, 23, 331, 109, 13, 0, 79, 29, 0, 0, 0, 0],
    [5, 5, 5, 5, 59, 43, 997, 89, 73, 13, 0, 191, 23, 0, 53, 0, 5, 5, 5, 5, 67, 263, 17, 587, 0, 113, 37, 13, 0, 1307, 23, 151, 1823, 0, 73, 283, 13, 0, 0, 1453, 0, 7, 53, 71, 13, 0, 17, 0, 79, 1871, 0, 383, 41, 83, 13, 521, 31, 97, 59, 0, 59, 0, 13, 499, 0, 0, 1171, 1987, 0, 0, 17, 37, 0, 1013, 71, 103, 11, 137, 43, 167, 7, 23, 29, 7, 0, 47, 607, 0, 11, 13, 31, 47, 2857, 443, 17, 0, 1009, 0, 101, 13]
  ],
  [
    [5, 3, 5, 3, 67, 3, 149, 3, 0, 3, 0, 3, 23, 3, 4421, 3, 5, 3, 5, 3, 3, 17, 3, 613, 3, 0, 3, 0, 3, 1553, 3, 0, 3, 2111, 3, 59, 3, 0, 3, 43, 0, 3, 13, 3, 11, 3, 53, 3, 433, 3, 257, 3, 151, 3, 0, 3, 41, 3, 73, 3, 3, 7, 3, 0, 3, 83, 3, 3359, 3, 13, 3, 0, 3, 0, 3, 1361, 3, 31, 3, 13, 29, 3, 37, 3, 0, 3, 0, 3, 277, 3, 101, 3, 37, 3, 23, 3, 13, 3, 0, 3],
    [7, 47, 331, 7, 5, 5, 5, 5, 109, 0, 0, 17, 0, 13, 89, 29, 0, 23, 1459, 0, 0, 13, 19, 73, 19, 89, 0, 19, 17, 19, 0, 13, 31, 29, 19, 17, 19, 0, 0, 19, 0, 443, 7, 2081, 613, 0, 2713, 0, 13, 71, 769, 2711, 17, 0, 0, 1069, 271, 191, 13, 17, 0, 149, 107, 167, 41, 0, 13, 0, 23, 3301, 61, 0, 47, 0, 929, 113, 17, 29, 47, 67, 0, 7, 0, 233, 0, 281, 19, 773, 19, 59, 0, 19, 11, 13, 797, 0, 223, 97, 19, 23],
    [13, 0, 29, 0, 0, 73, 71, 59, 5, 5, 5, 5, 0, 0, 3217, 643, 0, 383, 17, 0, 7, 31, 43, 7, 47, 0, 1613, 23, 701, 0, 47, 73, 83, 67, 1097, 359, 0, 13, 61, 0, 17, 0, 41, 37, 43, 13, 29, 17, 0, 2621, 0, 0, 11, 37, 0, 13, 2281, 331, 2029, 0, 23, 401, 7, 13, 11, 0, 367, 0, 0, 0, 67, 17, 13, 23, 0, 0, 0, 677, 1801, 0, 13, 31, 0, 487, 0, 41, 179, 757, 17, 0, 13, 23, 0, 0, 53, 17, 0, 0, 37, 0],
    [43, 7, 0, 0, 103, 59, 17, 13, 157, 181, 31, 0, 5, 5, 5, 5, 13, 29, 0, 37, 0, 113, 0, 0, 11, 139, 0, 0, 199, 563, 17, 3467, 2953, 3079, 13, 1483, 31, 419, 271, 53, 7, 0, 13, 7, 109, 19, 0, 1213, 37, 0, 19, 43, 19, 47, 17, 19, 1723, 19, 163, 47, 0, 59, 3257, 41, 467, 23, 0, 53, 0, 13, 31, 0, 0, 43, 487, 727, 0, 1259, 17, 13, 103, 0, 7, 17, 0, 383, 0, 13, 211, 251, 199, 0, 941, 37, 71, 0, 13, 0, 829, 0],
    [5, 5, 5, 5, 29, 47, 23, 43, 317, 223, 461, 47, 0, 13, 37, 0, 5, 5, 5, 5, 0, 7, 0, 0, 0, 31, 0, 61, 41, 43, 29, 13, 643, 101, 0, 709, 181, 17, 283, 4663, 0, 0, 17, 647, 233, 103, 457, 0, 13, 719, 1877, 71, 23, 0, 0, 61, 269, 53, 13, 31, 7, 173, 449, 7, 0, 79, 13, 97, 541, 0, 23, 107, 11, 859, 29, 0, 47, 0, 263, 1439, 73, 4933, 0, 0, 11, 31, 127, 1307, 37, 0, 17, 449, 29, 13, 0, 0, 109, 0, 433, 67],
    [13, 17, 7, 1367, 5, 5, 5, 5, 0, 19, 13, 23, 173, 0, 19, 89, 19, 0, 0, 19, 271, 1283, 443, 1571, 0, 17, 89, 0, 47, 907, 53, 59, 11, 0, 47, 0, 0, 13, 181, 71, 31, 7, 0, 29, 11, 13, 0, 0, 0, 17, 0, 0, 107, 67, 37, 13, 97, 23, 43, 79, 83, 19, 23, 13, 0, 0, 19, 0, 19, 281, 0, 19, 13, 17, 31, 23, 0, 0, 19, 0, 7, 283, 79, 7, 0, 0, 103, 29, 73, 0, 13, 0, 41, 0, 0, 509, 139, 17, 229, 37],
    [0, 0, 101, 23, 11, 0, 0, 13, 5, 5, 5, 5, 127, 79, 29, 17, 13, 0, 0, 157, 107, 0, 7, 0, 13, 0, 157, 41, 0, 31, 83, 0, 17, 3163, 13, 0, 43, 0, 0, 17, 61, 0, 13, 179, 67, 839, 0, 0, 53, 23, 0, 103, 0, 491, 919, 127, 17, 47, 29, 0, 0, 7, 2381, 31, 0, 0, 173, 23, 61, 13, 41, 2861, 0, 1933, 0, 0, 29, 0, 0, 13, 0, 67, 0, 0, 0, 17, 3299, 13, 193, 31, 0, 0, 11, 2377, 37, 0, 13, 599, 233, 0],
    [7, 29, 271, 7, 1453, 0, 1433, 2399, 61, 47, 337, 101, 5, 5, 5, 5, 0, 173, 31, 0, 17, 13, 0, 19, 0, 19, 233, 17, 139, 877, 19, 13, 19, 149, 197, 19, 23, 19, 0, 761, 0, 23, 7, 461, 17, 29, 293, 0, 13, 0, 0, 17, 11, 0, 23, 0, 157, 0, 13, 139, 751, 73, 683, 149, 11, 1123, 13, 0, 17, 0, 0, 29, 0, 409, 1373, 17, 0, 0, 31, 277, 0, 7, 19, 47, 19, 439, 709, 19, 0, 19, 0, 41, 17, 13, 19, 0, 19, 719, 0, 17]
  ],
  [
    [3, 13, 3, 101, 3, 31, 3, 29, 3, 0, 3, 13, 3, 5, 3, 5, 3, 103, 3, 1117, 7, 3, 0, 3, 43, 3, 17, 3, 13, 3, 19, 3, 19, 3, 61, 3, 23, 3, 13, 3, 3, 23, 3, 0, 3, 0, 3, 47, 3, 0, 3, 29, 3, 307, 3, 0, 3, 0, 3, 0, 59, 3, 7, 3, 317, 3, 0, 3, 0, 3, 331, 3, 0, 3, 17, 3, 0, 3, 139, 3, 3, 13, 3, 107, 3, 73, 3, 19, 3, 19, 3, 13, 3, 103, 3, 29, 3, 43, 3, 19],
    [5, 5, 5, 5, 41, 0, 0, 0, 0, 17, 1999, 347, 0, 547, 0, 0, 5, 5, 5, 5, 31, 37, 199, 3613, 359, 13, 0, 0, 23, 109, 419, 43, 0, 17, 0, 13, 0, 137, 0, 0, 7, 0, 2909, 7, 0, 101, 23, 2137, 127, 0, 317, 857, 13, 43, 31, 53, 11, 17, 103, 23, 13, 1511, 17, 0, 47, 2341, 37, 0, 11, 223, 13, 491, 0, 0, 0, 673, 37, 0, 137, 0, 11, 2339, 7, 53, 0, 0, 17, 227, 0, 0, 173, 127, 23, 73, 67, 83, 751, 13, 0, 0],
    [0, 0, 593, 641, 5, 5, 5, 5, 641, 29, 139, 0, 227, 79, 13, 311, 11, 0, 0, 0, 23, 7, 13, 61, 167, 41, 0, 0, 11, 0, 59, 1229, 1223, 23, 107, 29, 89, 163, 41, 4481, 11, 19, 0, 31, 71, 17, 19, 1171, 19, 13, 0, 19, 0, 19, 101, 0, 2099, 4003, 19, 13, 7, 37, 0, 7, 0, 0, 97, 13, 41, 17, 0, 0, 197, 53, 0, 3511, 13, 0, 0, 29, 43, 83, 0, 2309, 13, 67, 59, 157, 0, 0, 0, 0, 83, 17, 13, 0, 0, 23, 1129, 47],
    [11, 13, 7, 41, 17, 1061, 1051, 383, 5, 5, 5, 5, 0, 0, 0, 563, 251, 109, 53, 61, 151, 103, 29, 619, 31, 23, 211, 37, 13, 0, 79, 0, 71, 0, 89, 17, 179, 37, 13, 2903, 29, 7, 151, 23, 0, 47, 13, 0, 1201, 0, 0, 47, 17, 0, 191, 3929, 0, 313, 31, 17, 383, 0, 0, 0, 113, 109, 29, 0, 523, 353, 0, 677, 167, 13, 0, 0, 11, 1289, 0, 547, 7, 13, 223, 7, 29, 263, 0, 43, 11, 23, 131, 13, 0, 0, 0, 173, 79, 0, 0, 0],
    [19, 109, 59, 19, 0, 19, 0, 0, 0, 0, 19, 3923, 5, 5, 5, 5, 43, 13, 17, 29, 211, 0, 7, 17, 0, 13, 0, 0, 2917, 191, 23, 0, 37, 0, 947, 13, 11, 29, 0, 0, 17, 367, 0, 13, 0, 0, 0, 17, 11, 113, 2017, 1733, 13, 2083, 239, 1999, 0, 0, 523, 0, 11, 7, 19, 0, 17, 43, 661, 19, 47, 19, 13, 17, 0, 31, 19, 97, 19, 37, 0, 19, 2819, 23, 113, 0, 0, 0, 0, 0, 17, 71, 0, 197, 61, 229, 23, 17, 0, 13, 0, 4597],
    [5, 5, 5, 5, 13, 1123, 17, 83, 11, 53, 0, 67, 0, 131, 13, 461, 5, 5, 5, 5, 11, 43, 13, 131, 29, 0, 47, 103, 31, 0, 17, 331, 41, 4691, 113, 23, 2677, 167, 0, 0, 0, 107, 7, 0, 0, 0, 71, 719, 347, 13, 29, 0, 0, 109, 17, 2309, 73, 0, 971, 13, 137, 0, 31, 389, 0, 101, 1087, 13, 23, 367, 3863, 0, 37, 0, 0, 181, 13, 71, 17, 0, 409, 7, 0, 17, 13, 569, 23, 0, 31, 0, 4133, 2687, 829, 0, 13, 0, 11, 47, 0, 23],
    [0, 13, 67, 71, 5, 5, 5, 5, 0, 23, 41, 13, 0, 17, 0, 0, 0, 31, 977, 113, 7, 19, 173, 7, 131, 97, 19, 23, 13, 0, 0, 19, 0, 19, 71, 0, 0, 17, 13, 53, 41, 0, 17, 0, 0, 0, 13, 73, 89, 47, 43, 31, 59, 41, 0, 47, 11, 131, 0, 211, 23, 3407, 7, 29, 0, 0, 17, 53, 11, 0, 571, 1823, 43, 13, 101, 601, 811, 31, 853, 0, 11, 13, 193, 19, 79, 19, 1201, 163, 283, 313, 17, 13, 19, 1031, 2243, 19, 41, 19, 1753, 307],
    [53, 7, 0, 0, 0, 0, 31, 47, 5, 5, 5, 5, 587, 1373, 23, 353, 11, 13, 149, 0, 3821, 61, 0, 37, 0, 13, 59, 0, 11, 73, 257, 41, 31, 37, 29, 13, 983, 1093, 0, 0, 7, 0, 0, 7, 0, 631, 89, 929, 0, 17, 251, 0, 13, 211, 3907, 73, 0, 53, 223, 593, 13, 41, 0, 0, 0, 23, 31, 0, 131, 0, 13, 0, 47, 17, 41, 439, 269, 61, 23, 43, 107, 1153, 7, 23, 103, 53, 0, 3853, 0, 109, 179, 71, 31, 2111, 263, 751, 29, 13, 0, 0]
  ]
]

private def enumRow (i b : Nat) : List Nat :=
  (List.range 5).flatMap fun c =>
  (List.range 5).flatMap fun d =>
  (List.range 4).map fun e =>
    2 ^ (i + 1) * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e

private def checkRow (i b : Nat) (wrow : List Nat) : Bool :=
  let erow := enumRow i b
  (erow.length == wrow.length) &&
  (erow.zip wrow).all fun p =>
    decide (p.1 < 4) || decide (p.2 = 0) ||
      (decide (1 < p.2) && decide (p.2 < p.1 + 1) && decide (p.2 * ((p.1 + 1) / p.2) = p.1 + 1))

private def checkSub (i : Nat) (wsub : List (List Nat)) : Bool :=
  (wsub.length == 8) &&
  ((List.range 8).zip wsub).all fun p => checkRow i p.1 p.2

private def checkBox11Cert : Bool :=
  (box11Wits.length == 11) &&
  ((List.range 11).zip box11Wits).all fun p => checkSub p.1 p.2

private theorem checkBox11Cert_true : checkBox11Cert = true := by decide +kernel

private def candidates (rows : List (List (List Nat))) : List Nat :=
  ((List.range 11).zip rows).flatMap fun pi =>
  ((List.range 8).zip pi.2).flatMap fun pb =>
  ((enumRow pi.1 pb.1).zip pb.2).filterMap fun p =>
    if decide (4 ≤ p.1) && decide (p.2 = 0) then some p.1 else none

private def validBox11 := candidates box11Wits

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

private theorem box11_classification (n : Nat)
    (hbox : InEven11Box 12 8 5 5 4 n) (h273 : IsErdos273Modulus n) :
    n ∈ validBox11 := by
  obtain ⟨a, b, c, d, e, ha1, ha12, hb8, hc5, hd5, he4, rfl⟩ := hbox
  have hcert := Bool.and_eq_true_iff.mp checkBox11Cert_true
  have hlen9 : (List.range 11).length = box11Wits.length := by
    rw [List.length_range]
    exact (beq_iff_eq.mp hcert.1).symm
  have hi_mem : a - 1 ∈ List.range 11 := List.mem_range.mpr (by omega)
  obtain ⟨wsub, hwsub⟩ := mem_zip_of_mem_left hlen9 hi_mem
  have hsub_ok := List.all_eq_true.mp hcert.2 (a - 1, wsub) hwsub
  have hsub_p := Bool.and_eq_true_iff.mp hsub_ok
  have hlen6 : (List.range 8).length = wsub.length := by
    rw [List.length_range]
    exact (beq_iff_eq.mp hsub_p.1).symm
  obtain ⟨wrow, hwrow⟩ := mem_zip_of_mem_left hlen6 (List.mem_range.mpr hb8)
  have hrow_ok := List.all_eq_true.mp hsub_p.2 (b, wrow) hwrow
  have hrow_p := Bool.and_eq_true_iff.mp hrow_ok
  have hlenR : (enumRow (a - 1) b).length = wrow.length := beq_iff_eq.mp hrow_p.1
  have hn_row : 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e ∈ enumRow (a - 1) b := by
    unfold enumRow
    refine List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc5, ?_⟩
    refine List.mem_flatMap.mpr ⟨d, List.mem_range.mpr hd5, ?_⟩
    refine List.mem_map.mpr ⟨e, List.mem_range.mpr he4, ?_⟩
    have ha_eq : a - 1 + 1 = a := by omega
    rw [ha_eq]
  obtain ⟨wit, hwit⟩ := mem_zip_of_mem_left hlenR hn_row
  have hchk := List.all_eq_true.mp hrow_p.2 (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e, wit) hwit
  have hwit0 : wit = 0 := by
    rcases Bool.or_eq_true_iff.mp hchk with hlt4_or_0 | hcomp
    · rcases Bool.or_eq_true_iff.mp hlt4_or_0 with hlt4 | h0
      · have : 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e < 4 := of_decide_eq_true hlt4
        have := h273.1
        omega
      · exact of_decide_eq_true h0
    · have hp1 := Bool.and_eq_true_iff.mp hcomp
      have hp2 := Bool.and_eq_true_iff.mp hp1.1
      have hgt1 : 1 < wit := of_decide_eq_true hp2.1
      have hltp : wit < 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e + 1 := of_decide_eq_true hp2.2
      have hdvd : wit ∣ (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e + 1) :=
        ⟨_, (of_decide_eq_true hp1.2).symm⟩
      rcases h273.2.2 wit hdvd with h1 | h2 <;> omega
  unfold validBox11 candidates
  refine List.mem_flatMap.mpr ⟨(a - 1, wsub), hwsub, ?_⟩
  refine List.mem_flatMap.mpr ⟨(b, wrow), hwrow, ?_⟩
  refine List.mem_filterMap.mpr ⟨(2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e, wit), hwit, ?_⟩
  have h4 : 4 ≤ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e := h273.1
  simp [h4, hwit0]

private def Dscale : Nat := 7200000000000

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


private def buckets : List (Nat × Nat) := [(2, 330994692609), (4, 2101293882372), (6, 1506972019864), (8, 93520293168), (10, 869702461848), (12, 606774036991), (16, 588235838230), (18, 599217525332), (20, 85445994509), (24, 925891448), (30, 373109977043), (36, 303941206002), (40, 207984550296), (48, 165359974953), (60, 153226822071), (72, 108365951221), (80, 51822469717), (90, 68497061840), (120, 24570068873), (144, 67826767257), (180, 64356513604), (240, 46240208349), (360, 10977096920), (720, 11632688991)]

private def cost (g m : Nat) := if Nat.gcd m 720 == g then qCeil m else 0
private def rowCost (g i b : Nat) (row : List Nat) :=
  sumNat ((((enumRow i b).zip row).filterMap fun p =>
    if decide (4 ≤ p.1) && decide (p.2 = 0) then some p.1 else none).map (cost g))
private def costOf (rows : List (List (List Nat))) (g : Nat) :=
  sumNat (((List.range 11).zip rows).map fun i =>
    sumNat (((List.range 8).zip i.2).map fun b => rowCost g i.1 b.1 b.2))

private def totalCost := costOf box11Wits

private theorem costOf_eq (rows : List (List (List Nat))) (g : Nat) :
    sumNat ((candidates rows).map (cost g)) = costOf rows g := by
  unfold candidates costOf
  rw [sumNat_flatMap]
  apply sumNat_map_eq
  intro i _
  rw [sumNat_flatMap]
  rfl

private theorem bucketCheck :
    buckets.all (fun p => totalCost p.1 == p.2) = true := by decide +kernel

private theorem gcdCheck :
    (List.range 721).all (fun g =>
      !(720 % g == 0 && g % 2 == 0 && 0 < g) || (buckets.map Prod.fst).contains g) = true := by decide +kernel

private theorem candidatesEven : validBox11.all (fun m => m % 2 == 0) = true := by decide +kernel

private def total (w : Nat → Nat) := sumNat (buckets.map fun p => p.2 * w p.1)

private theorem weighted_aux (w : Nat → Nat) (V : List Nat)
    (evenV : V.all (fun m => m % 2 == 0) = true)
    (costV : ∀ g, sumNat (V.map (cost g)) = totalCost g) :
    sumNat (V.map (fun m => qCeil m * w (Nat.gcd m 720))) ≤ total w := by
  let f := fun m (p : Nat × Nat) => cost p.1 m * w p.1
  calc
    _ ≤ sumNat (V.map fun m => sumNat (buckets.map (f m))) := by
      apply sumNat_map_le
      intro m hm
      have he : m % 2 = 0 := beq_iff_eq.mp (List.all_eq_true.mp evenV _ hm)
      have hd := Nat.gcd_dvd_right m 720
      have hl := Nat.le_of_dvd (by decide : 0 < 720) hd
      have hp := Nat.gcd_pos_of_pos_right m (by decide : 0 < 720)
      have hv := gcd_even_of_even he (by decide : 720 % 2 = 0)
      have chk := List.all_eq_true.mp gcdCheck (Nat.gcd m 720) (List.mem_range.mpr (by omega))
      have hin : Nat.gcd m 720 ∈ buckets.map Prod.fst := by
        simpa [Nat.mod_eq_zero_of_dvd hd, Nat.mod_eq_zero_of_dvd hv, hp] using chk
      obtain ⟨p,hp',eq⟩ := List.mem_map.mp hin
      have hh := le_sumNat_map_of_mem (f m) hp'
      simpa [f, cost, eq] using hh
    _ = sumNat (buckets.map fun p => sumNat (V.map fun m => f m p)) :=
      sumNat_map_swap _ _ f
    _ = total w := by
      unfold total
      apply sumNat_map_eq
      intro p hp
      have hc : totalCost p.1 = p.2 := beq_iff_eq.mp (List.all_eq_true.mp bucketCheck _ hp)
      exact (sumNat_map_mul_right (w p.1) (cost p.1) V).trans
        (congrArg (· * w p.1) ((costV p.1).trans hc))

private theorem weighted (w : Nat → Nat) :
    sumNat (validBox11.map (fun m => qCeil m * w (Nat.gcd m 720))) ≤ total w :=
  weighted_aux w validBox11 candidatesEven (costOf_eq box11Wits)

private def tailCeil : Nat := 18858217526

private theorem tail_scaled_bound (T : List Nat) (M : Nat)
    (hnd : T.Nodup)
    (hmem : ∀ n ∈ T, n % 2 = 0 ∧ IsElevenSmooth n ∧ ¬ InEven11Box 12 8 5 5 4 n) :
    Dscale * sumNat (T.map (fun n => M / n)) ≤ tailCeil * M := by
  have hb : Bound M (fun n => n % 2 = 0 ∧ IsElevenSmooth n ∧ ¬ InEven11Box 12 8 5 5 4 n) den num :=
    fun ts ht hs => eleven_smooth_box_tail_bound ts M ht hs
  exact scaleBound (b := Dscale) (a := tailCeil) hb (by decide) (by decide) T hnd hmem

/- A digit stores a residue count. Since there are only 360 positions,
   base 1024 prevents a carry even when all positions coincide. -/
private def pack (E : List Nat) := sumNat (E.map fun x => 1024^x)
private def digitMax : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => max (x % 1024) (digitMax n (x / 1024))

private def bins (E : List Nat) (g j : Nat) :=
  sumNat (E.map fun x => if j ≤ x % g then 1024 ^ (x % g - j) else 0)

private theorem splitBins (E : List Nat) (g j : Nat) :
    bins E g j = (E.filter (fun x => x % g == j)).length + 1024 * bins E g (j+1) := by
  induction E with
  | nil => rfl
  | cons x xs ih =>
    unfold bins at *
    simp only [List.map_cons, sumNat, ih, Nat.mul_add]
    by_cases he : x % g = j
    · simp [he, show ¬ j+1 ≤ j by omega]
      <;> omega
    · have hb : (x % g == j) = false := by simp [he]
      rw [List.filter_cons, hb]
      by_cases hl : j ≤ x % g
      · rw [ite_eq_left hl, ite_eq_left (show j+1 ≤ x % g by omega),
            show x % g - j = (x % g - (j+1)) + 1 by omega, Nat.pow_succ]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · simp [hl, show ¬ j+1 ≤ x % g by omega]

private theorem digit_ge (E : List Nat) (hl : E.length ≤ 360) (g j k r : Nat)
    (hj : j ≤ r) (hr : r < j+k) :
    (E.filter (fun x => x % g == r)).length ≤ digitMax k (bins E g j) := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    have ht := List.length_filter_le (fun x => x % g == j) E
    rw [digitMax, splitBins E g j, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega),
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    by_cases h : j = r
    · subst r; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih (j+1) (by omega) (by omega)) (Nat.le_max_right _ _)

private theorem cyclicPow (x g : Nat) (hg : 0 < g) :
    1024^x % (1024^g-1) = 1024^(x%g) % (1024^g-1) := by
  have big : 1024 ≤ 1024^g := Nat.pow_le_pow_right (by decide : 0 < 1024) hg
  have one : 1024^g % (1024^g-1) = 1 := by
    rw [Nat.mod_eq_sub_mod (by omega), show 1024^g - (1024^g-1) = 1 by omega,
        Nat.mod_eq_of_lt (by omega)]
  have hx := Nat.mod_add_div x g
  conv => lhs; rw [← hx, Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (1024^g), one,
    Nat.one_pow, Nat.mod_eq_of_lt (show 1 < 1024^g-1 by omega), Nat.mul_one, Nat.mod_mod]

private theorem bins_eq (E : List Nat) (g : Nat) (hg : 0 < g) (hl : E.length ≤ 360) :
    pack E % (1024^g-1) = bins E g 0 := by
  have hm : pack E % (1024^g-1) = bins E g 0 % (1024^g-1) := by
    clear hl
    induction E with
    | nil => rfl
    | cons x xs ih =>
      unfold pack bins at *
      simp only [List.map_cons, sumNat, Nat.zero_le, ↓reduceIte, Nat.sub_zero] at *
      rw [Nat.add_mod, ih, cyclicPow x g hg, ← Nat.add_mod]
  rw [hm]
  apply Nat.mod_eq_of_lt
  have hb : bins E g 0 ≤ 1024^(g-1) * E.length := by
    rw [← sumNat_map_const]
    apply sumNat_map_le
    intro x _
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    exact Nat.pow_le_pow_right (by decide) (by have := Nat.mod_lt x hg; omega)
  have hc := Nat.mul_le_mul_left (1024^(g-1)) hl
  have hp : 0 < 1024^(g-1) := Nat.pow_pos (by decide)
  have he : 1024^g = 1024^(g-1)*1024 := by
    rw [← Nat.pow_succ, show (g-1).succ = g by omega]
  omega

private def fastHit (v g : Nat) := digitMax g (v % (1024^g-1))
private theorem fast_ge (E : List Nat) (hl : E.length ≤ 360) (g : Nat) :
    maxHit E g ≤ fastHit (pack E) g := by
  have all : ∀ xs : List Nat, (∀ r ∈ xs, r < g) → ∀ z, z ≤ fastHit (pack E) g →
      xs.foldl (fun best r => Nat.max best (E.filter (fun x => x % g == r)).length) z ≤ fastHit (pack E) g := by
    intro xs
    induction xs with
    | nil => exact fun _ _ hz => hz
    | cons x xs ih =>
      intro h z hz
      refine ih (fun r hr => h _ (.tail _ hr)) _ (Nat.max_le.mpr ⟨hz,?_⟩)
      have hx := h x (.head _)
      unfold fastHit
      rw [bins_eq E g (by omega) hl]
      exact digit_ge E hl g 0 g x (Nat.zero_le _) (by omega)
  exact all (List.range g) (fun _ h => List.mem_range.mp h) 0 (Nat.zero_le _)

private theorem count_eq (E : List Nat) (hl : E.length ≤ 360) :
    pack E % 1023 = E.length := by
  rw [show 1023 = 1024^1-1 by decide, bins_eq E 1 (by decide) hl]
  simp only [bins, Nat.mod_one, Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.pow_zero, sumNat_map_const, Nat.one_mul]

/- The high bit of each ten-bit digit flags overflow past a proposed cap.
   The slower exact maximum makes this an upper bound for every hint. -/
private def ones (n : Nat) := (1024^n-1)/1023

private theorem rep_step (n : Nat) : ones (n+1) = 1 + 1024 * ones n := by
  have he : 1023 * ones n = 1024^n-1 := by
    have hd : 1023 ∣ 1024^n-1 := by
      induction n with
      | zero => exact ⟨0,rfl⟩
      | succ n ih =>
        obtain ⟨k,hk⟩ := ih
        have := Nat.pow_pos (n := n) (by decide : 0 < 1024)
        exact ⟨1+1024*k,by rw [Nat.pow_succ]; omega⟩
    exact Nat.mul_div_cancel' hd
  have hp := Nat.pow_pos (n := n) (by decide : 0 < 1024)
  have eq : 1024^(n+1)-1 = 1023 * (1+1024*ones n) := by rw [Nat.pow_succ]; omega
  unfold ones at *
  rw [eq, Nat.mul_div_cancel_left _ (by decide)]

private theorem high_bit {x a b : Nat} (hx : x < 1024)
    (h : ((x + 1024*a) &&& (512 + 1024*b)) = 0) (hy : 512 ≤ x) : False := by
  have hb : ((x+1024*a).testBit 9 && (512+1024*b).testBit 9) = false := by
    rw [← Nat.testBit_and, h, Nat.zero_testBit]
  have hx' : (x+1024*a)/512 % 2 = 1 := by omega
  have hb' : (512+1024*b)/512 % 2 = 1 := by omega
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    show 2^9 = 512 by decide, hx', hb'] at hb
  cases hb

private theorem guard_sound (E : List Nat) (hl : E.length ≤ 360) (g j k c : Nat)
    (h : ((bins E g j + (511-c)*ones k) &&& (512*ones k)) = 0) :
    digitMax k (bins E g j) ≤ c := by
  induction k generalizing j with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    let x := (E.filter (fun i => i % g == j)).length
    have hx : x ≤ 360 := Nat.le_trans (List.length_filter_le _ E) hl
    let y := bins E g (j+1)
    have he : bins E g j = x + 1024*y := splitBins E g j
    have eq : bins E g j + (511-c)*ones (k+1) =
        x+(511-c) + 1024*(y+(511-c)*ones k) := by
      rw [he, rep_step, Nat.mul_add (511-c), Nat.mul_one, Nat.mul_left_comm (511-c) 1024]
      omega
    have em : 512*ones (k+1) = 512 + 1024*(512*ones k) := by rw [rep_step]; omega
    rw [eq,em] at h
    have hc : x ≤ c := by
      apply Classical.byContradiction
      intro hn
      exact high_bit (by omega) h (by omega)
    have hs : ((x+(511-c)+1024*(y+(511-c)*ones k)) / 2^10 &&&
        (512+1024*(512*ones k)) / 2^10) = 0 := by
      rw [← Nat.and_div_two_pow, h, Nat.zero_div]
    rw [show 2^10 = 1024 by decide,
      Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt (show x + (511-c) < 1024 by omega),
      Nat.div_eq_of_lt (by decide : 512 < 1024), Nat.zero_add, Nat.zero_add] at hs
    rw [digitMax, he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega),
        Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    exact Nat.max_le.mpr ⟨hc,ih (j+1) hs⟩

private def cap (v hint g : Nat) :=
  let c := hint / 1024^g % 1024
  if ((v % (1024^g-1) + (511-c)*ones g) &&& (512*ones g)) == 0 then c else fastHit v g

private theorem cap_ge (E : List Nat) (hl : E.length ≤ 360) (hint g : Nat) :
    maxHit E g ≤ cap (pack E) hint g := by
  apply Nat.le_trans (fast_ge E hl g)
  cases g with
  | zero => exact Nat.zero_le _
  | succ g =>
    unfold cap
    dsimp only
    split
    · rename_i h
      unfold fastHit
      rw [bins_eq E _ (by omega) hl] at h ⊢
      exact guard_sound E hl _ _ _ _ (beq_iff_eq.mp h)
    · exact Nat.le_refl _

private theorem refute_leaf (V : List Nat)
    (classify : ∀ n, InEven11Box 12 8 5 5 4 n → IsErdos273Modulus n → n ∈ V)
    (w : Nat → Nat)
    (bound : sumNat (V.map (fun m => qCeil m * w (Nat.gcd m 720))) ≤ total w)
    (S Core : List (Nat × Nat)) (excl : List Nat) (a b : Nat)
    (hcov : IsCoveringSystem S)
    (h273 : ∀ p ∈ S, IsErdos273Modulus p.2)
    (hsm : ∀ p ∈ S, IsElevenSmooth p.2)
    (hCoreDvd : ∀ p ∈ Core, p.2 ∣ 720)
    (hCoreNodup : (Core.map Prod.snd).Nodup)
    (hCoreSub : ∀ p ∈ Core, p ∈ S ∧ p.2 ∈ excl)
    (hExclOnly : ∀ p ∈ S, p.2 ∈ excl → p ∈ Core)
    (hExclNodup : excl.Nodup)
    (hExclBox : ∀ m ∈ excl, m ∈ V)
    (hw : ∀ g, Nat.max (2*a*mxVal (uncovList Core 360 0) g)
        (2*b*mxVal (uncovList Core 360 1) g) ≤ w g)
    (hleaf :
      let E0 := uncovList Core 360 0
      let E1 := uncovList Core 360 1
      let boxTot := total w
      let exclTot := sumNat (excl.map (fun m => qCeil m * w (Nat.gcd m 720)))
      boxTot + 720 * Nat.max a b * tailCeil < Dscale * (a * E0.length + b * E1.length) + exclTot) :
    False := by
  let inside := fun m => V.contains m
  let NonCore := S.filter (fun p => !excl.contains p.2)
  let BoxRest := NonCore.filter (fun p => inside p.2)
  let TailRest := NonCore.filter (fun p => !inside p.2)
  let M := Nat.lcm 720 (lcmList (S.map Prod.snd))
  have hMpos : 0 < M := by
    have hLpos : 0 < lcmList (S.map Prod.snd) := by
      apply lcmList_pos
      intro m hm
      obtain ⟨p, hpS, rfl⟩ := List.mem_map.mp hm
      exact hcov.1 p hpS
    have hgl := Nat.gcd_mul_lcm 720 (lcmList (S.map Prod.snd))
    have hmul : 0 < 720 * lcmList (S.map Prod.snd) := Nat.mul_pos (by omega) hLpos
    cases h : Nat.lcm 720 (lcmList (S.map Prod.snd)) with
    | zero => rw [h] at hgl; simp at hgl; omega
    | succ _ => omega
  have h720M : 720 ∣ M := Nat.dvd_lcm_left _ _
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
        by_cases hV : inside p.2 = true
        · exact ⟨p, List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
            (List.mem_filter.mpr ⟨hpNC, hV⟩)))), hpm⟩
        · exact ⟨p, List.mem_append.mpr (Or.inr
            (List.mem_filter.mpr ⟨hpNC, by
              cases hv : inside p.2 with
              | true => exact False.elim (hV hv)
              | false => rfl⟩)), hpm⟩
  -- Apply the parity inequality (parity_dual_covering_ineq) with Lh = 30
  have hdual := parity_dual_covering_ineq Core BoxRest TailRest 360 M a b
    (by omega) h720M hcov_part hCoreDvd
    (fun p hpB => erdos273_modulus_even p.2 (h273 p (hBoxSubS p hpB)))
    (fun p hpBT => by
      rcases List.mem_append.mp hpBT with hpB | hpT
      · exact hSDvdM p (hBoxSubS p hpB)
      · exact hSDvdM p (hTailSubS p hpT))
  let E0 := uncovList Core 360 0
  let E1 := uncovList Core 360 1
  -- Scale hdual by Dscale
  have hdual_D :
      Dscale * (M * (a * E0.length + b * E1.length)) ≤
      Dscale * sumNat (BoxRest.map (fun p => (M / p.2) * w (Nat.gcd p.2 720))) +
      Dscale * (720 * Nat.max a b * sumNat (TailRest.map (fun p => M / p.2))) := by
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    apply Nat.le_trans hdual
    apply Nat.add_le_add_right
    apply sumNat_map_le
    exact fun p _ => Nat.mul_le_mul_left _ (hw _)
  -- Bound the BoxRest term
  have hBox_D :
      Dscale * sumNat (BoxRest.map (fun p => (M / p.2) * w (Nat.gcd p.2 720))) ≤
      M * sumNat ((BoxRest.map Prod.snd).map (fun m => qCeil m * w (Nat.gcd m 720))) := by
    rw [← sumNat_map_mul_left, ← sumNat_map_mul_left, List.map_map]
    apply sumNat_map_le
    intro p hpB
    have hmPos : 0 < p.2 := hcov.1 p (hBoxSubS p hpB)
    have hmM : p.2 ∣ M := hSDvdM p (hBoxSubS p hpB)
    calc Dscale * ((M / p.2) * w (Nat.gcd p.2 720))
        = (Dscale * (M / p.2)) * w (Nat.gcd p.2 720) := (Nat.mul_assoc _ _ _).symm
      _ ≤ (qCeil p.2 * M) * w (Nat.gcd p.2 720) :=
            Nat.mul_le_mul_right _ (scale_div_le M p.2 hmPos hmM)
      _ = M * (qCeil p.2 * w (Nat.gcd p.2 720)) := by
            rw [Nat.mul_comm (qCeil p.2) M, Nat.mul_assoc]
  -- Add excl to BoxRest.map Prod.snd and bound by V
  have hExclDisj : ∀ m ∈ excl, m ∉ BoxRest.map Prod.snd := by
    intro m hmE hmB
    obtain ⟨q, hqB, rfl⟩ := List.mem_map.mp hmB
    have hqNotE := (List.mem_filter.mp (List.mem_filter.mp hqB).1).2
    have hq_not_mem : q.2 ∉ excl := by simpa using hqNotE
    exact hq_not_mem hmE
  have hBox_plus_excl :
      sumNat (excl.map (fun m => qCeil m * w (Nat.gcd m 720))) +
      sumNat ((BoxRest.map Prod.snd).map (fun m => qCeil m * w (Nat.gcd m 720))) ≤
      sumNat (V.map (fun m => qCeil m * w (Nat.gcd m 720))) := by
    rw [← sumNat_append, ← List.map_append]
    apply sumNat_map_le_of_nodup_subset _ (nodup_append_of_disjoint hExclNodup hBR_nd hExclDisj)
    intro m hm
    rcases List.mem_append.mp hm with hmE | hmB
    · exact hExclBox m hmE
    · obtain ⟨q, hqB, rfl⟩ := List.mem_map.mp hmB
      exact List.contains_iff_mem.mp (List.mem_filter.mp hqB).2
  -- Bound the TailRest term via tail_scaled_bound
  have hTail_mem : ∀ m ∈ TailRest.map Prod.snd,
      m % 2 = 0 ∧ IsElevenSmooth m ∧ ¬ InEven11Box 12 8 5 5 4 m := by
    intro m hm
    obtain ⟨p, hpT, rfl⟩ := List.mem_map.mp hm
    have hpS := hTailSubS p hpT
    refine ⟨erdos273_modulus_even p.2 (h273 p hpS), hsm p hpS, ?_⟩
    intro hbox
    have hinV : p.2 ∈ V := classify p.2 hbox (h273 p hpS)
    have hnotV := (List.mem_filter.mp hpT).2
    have : inside p.2 = true := List.contains_iff_mem.mpr hinV
    simp [this] at hnotV
  have hTail_D :
      Dscale * (720 * Nat.max a b * sumNat (TailRest.map (fun p => M / p.2))) ≤
      M * (720 * Nat.max a b * tailCeil) := by
    have htb := tail_scaled_bound (TailRest.map Prod.snd) M hTR_nd hTail_mem
    rw [List.map_map] at htb
    calc Dscale * (720 * Nat.max a b * sumNat (TailRest.map (fun p => M / p.2)))
        = 720 * Nat.max a b * (Dscale * sumNat (TailRest.map (fun p => M / p.2))) :=
            Nat.mul_left_comm _ _ _
      _ ≤ 720 * Nat.max a b * (tailCeil * M) := Nat.mul_le_mul_left _ htb
      _ = M * (720 * Nat.max a b * tailCeil) := by
            rw [Nat.mul_comm tailCeil M, ← Nat.mul_assoc, Nat.mul_comm _ M, Nat.mul_assoc]
  -- Combine and cancel M > 0
  let exclTot := sumNat (excl.map (fun m => qCeil m * w (Nat.gcd m 720)))
  let boxTot := total w
  have hcomb :
      M * (Dscale * (a * E0.length + b * E1.length) + exclTot) ≤
      M * (boxTot + 720 * Nat.max a b * tailCeil) := by
    calc M * (Dscale * (a * E0.length + b * E1.length) + exclTot)
        = Dscale * (M * (a * E0.length + b * E1.length)) + M * exclTot := by
            rw [Nat.mul_add, Nat.mul_left_comm M Dscale]
      _ ≤ (Dscale * sumNat (BoxRest.map (fun p => (M / p.2) * w (Nat.gcd p.2 720))) +
           Dscale * (720 * Nat.max a b * sumNat (TailRest.map (fun p => M / p.2)))) +
          M * exclTot := Nat.add_le_add_right hdual_D _
      _ ≤ (M * sumNat ((BoxRest.map Prod.snd).map (fun m => qCeil m * w (Nat.gcd m 720))) +
           M * (720 * Nat.max a b * tailCeil)) + M * exclTot :=
            Nat.add_le_add_right (Nat.add_le_add hBox_D hTail_D) _
      _ = M * (exclTot + sumNat ((BoxRest.map Prod.snd).map (fun m => qCeil m * w (Nat.gcd m 720)))) +
          M * (720 * Nat.max a b * tailCeil) := by
            rw [Nat.mul_add]
            omega
      _ ≤ M * boxTot + M * (720 * Nat.max a b * tailCeil) := by
            apply Nat.add_le_add_right
            exact Nat.mul_le_mul_left M (Nat.le_trans hBox_plus_excl bound)
      _ = M * (boxTot + 720 * Nat.max a b * tailCeil) := (Nat.mul_add _ _ _).symm
  have hle_final := Nat.le_of_mul_le_mul_left hcomb hMpos
  exact Nat.not_lt_of_ge hle_final hleaf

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


private abbrev System := List (Nat × Nat)
private def Good (m : Nat) := IsErdos273Modulus m ∧ IsElevenSmooth m
private def Possible (C : System) :=
  ∃ S : System, IsCoveringSystem S ∧ (∀ p ∈ S, Good p.2) ∧ ∀ p ∈ C, p ∈ S

private def small : List Nat := [4,6,10,16,18,12,40,30,36]

private theorem small_spec (m : Nat) (hm : m ∈ small) :
    Good m ∧ m ∣ 720 ∧ m ∈ validBox11 := by
  have hbox : small.all (fun n => validBox11.contains n) = true := by decide +kernel
  have hd : small.all (fun n => decide (4 ≤ n) && isPrimeBool (n+1) && decide (n ∣ 720)) = true :=
    by decide +kernel
  have hk := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hd _ hm)
  obtain ⟨h4,hp⟩ := Bool.and_eq_true_iff.mp hk.1
  refine ⟨⟨⟨of_decide_eq_true h4, isPrimeBool_sound _ hp⟩,?_⟩,of_decide_eq_true hk.2,
    List.contains_iff_mem.mp (List.all_eq_true.mp hbox _ hm)⟩
  simp only [small, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2,0,0,0,0,rfl⟩
  · exact ⟨1,1,0,0,0,rfl⟩
  · exact ⟨1,0,1,0,0,rfl⟩
  · exact ⟨4,0,0,0,0,rfl⟩
  · exact ⟨1,2,0,0,0,rfl⟩
  · exact ⟨2,1,0,0,0,rfl⟩
  · exact ⟨3,0,1,0,0,rfl⟩
  · exact ⟨1,1,1,0,0,rfl⟩
  · exact ⟨2,2,0,0,0,rfl⟩

/- Adding an absent small modulus preserves a cover. Thus a split has
   no omission child. Distinctness supplies the unique old residue. -/
private theorem fill {C : System} (hc : Possible C) {m : Nat} (hm : m ∈ small) :
    ∃ r, Possible ((r,m)::C) := by
  obtain ⟨S,hs,hg,hi⟩ := hc
  rcases find_mod_or_absent S m with ⟨r,hr⟩ | ho
  · exact ⟨r,S,hs,hg,fun p hp => (List.mem_cons.mp hp).elim (fun e => e.symm ▸ hr) (hi p)⟩
  have gm := (small_spec m hm).1
  have pos : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 4) gm.1.1
  refine ⟨0,(0,m)::S,⟨?_,?_,?_⟩,?_,?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hh
    · exact pos
    · exact hs.1 p hh
  · refine List.nodup_cons.mpr ⟨?_,hs.2.1⟩
    intro h
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp h
    exact ho q hq eq
  · intro n
    obtain ⟨p,hp,eq⟩ := hs.2.2 n
    exact ⟨p,.tail _ hp,eq⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hh
    · exact gm
    · exact hg p hh
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hh
    · exact .head _
    · exact .tail _ (hi p hh)

/- Shift each parity independently by an even amount, or translate
   both by the same amount to normalize the very first residue. -/
private abbrev Move := Nat × Nat
private def jump (t : Move) (r : Nat) := if r % 2 = 0 then t.1 else t.2
private def validMove (t : Move) := t.1 == t.2 || (t.1 % 2 == 0 && t.2 % 2 == 0)
private def moved (t : Move) (p : Nat × Nat) :=
  ((p.1 % p.2 + p.2 - jump t p.1 % p.2) % p.2, p.2)

private theorem jump_eq {t : Move} (ht : validMove t = true) {n r m : Nat}
    (hm : 2 ∣ m) (e : (n + jump t n) % m = r % m) : jump t r = jump t n := by
  have he := congrArg (· % 2) e
  simp only [Nat.mod_mod_of_dvd _ hm] at he
  rcases Bool.or_eq_true_iff.mp ht with h | h
  · have hh := beq_iff_eq.mp h
    simp [jump,hh]
  · obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp h
    have h0 : t.1 % 2 = 0 := beq_iff_eq.mp hu
    have h1 : t.2 % 2 = 0 := beq_iff_eq.mp hv
    have hn : jump t n % 2 = 0 := by unfold jump; split <;> assumption
    have hr : r % 2 = n % 2 := by omega
    simp only [jump,hr]

private theorem move_eq (n r m k : Nat) (hm : 0 < m) (h1 : (n+k)%m = r%m) :
    n%m = ((r%m + m - k%m)%m)%m := by
  have h2 := Nat.mod_lt k hm
  have h3 := Nat.mod_lt n hm
  have h4 := Nat.mod_lt r hm
  have h5 : (n%m + k%m)%m = r%m := by rw [← Nat.add_mod, h1]
  rw [Nat.mod_mod]
  by_cases hh : n%m + k%m < m
  · rw [Nat.mod_eq_of_lt hh] at h5
    rw [show r%m + m - k%m = n%m + m by omega, Nat.add_mod_right, Nat.mod_mod]
  · have e : n%m + k%m = m + (n%m + k%m - m) := by omega
    rw [e, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h5
    rw [show r%m + m - k%m = n%m by omega, Nat.mod_mod]

private theorem move_possible {C : System} (hc : Possible C) {t : Move}
    (ht : validMove t = true) : Possible (C.map (moved t)) := by
  obtain ⟨S,hs,hg,hi⟩ := hc
  refine ⟨S.map (moved t),⟨?_,?_,?_⟩,?_,?_⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact hs.1 p hp
  · rw [List.map_map]
    exact hs.2.1
  · intro n
    obtain ⟨p,hp,e⟩ := hs.2.2 (n+jump t n)
    have he := Nat.dvd_of_mod_eq_zero (erdos273_modulus_even _ (hg p hp).1)
    have eq := jump_eq ht he e
    refine ⟨moved t p, List.mem_map_of_mem hp, ?_⟩
    simp only [moved, eq]
    exact move_eq n p.1 p.2 _ (hs.1 p hp) e
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact hg p hp
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact List.mem_map_of_mem (hi p hp)

private def bits (f : Nat → Bool) (n : Nat) := pack ((List.range n).filter f)

private theorem bits_spec (f : Nat → Bool) (n : Nat) :
    bits f n < 2^(10*n) ∧ ∀ i : Nat, (bits f n).testBit i = true ↔
      ∃ x < n, f x = true ∧ 10*x = i := by
  induction n with
  | zero =>
    change 0 < 1 ∧ ∀ i : Nat, Nat.testBit 0 i = true ↔ _
    simp [Nat.zero_testBit]
  | succ n ih =>
    have he : bits f (n+1) = bits f n + (if f n then 2^(10*n) else 0) := by
      unfold bits pack
      rw [List.range_succ, List.filter_append, List.map_append, sumNat_append, Nat.pow_mul]
      cases e : f n <;> simp [e, sumNat, show 2^10 = 1024 by decide]
    rw [he]
    constructor
    · rw [Nat.mul_succ, Nat.pow_add, show 2^10 = 1024 by decide]
      have := ih.1
      split <;> omega
    intro i
    have hprev := ih.2 i
    cases hf : f n with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hprev]
      constructor
      · rintro ⟨x,hx,hf',hi⟩
        exact ⟨x,by omega,hf',hi⟩
      · rintro ⟨x,hx,hf',hi⟩
        have : x ≠ n := fun h => by subst x; simp [hf] at hf'
        exact ⟨x,by omega,hf',hi⟩
    | true =>
      simp only [↓reduceIte, ← Nat.or_two_pow_eq_add_of_lt ih.1, Nat.testBit_or,
        Bool.or_eq_true, hprev, Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · rintro (⟨x,hx,hf',hi⟩ | hi)
        · exact ⟨x,by omega,hf',hi⟩
        · exact ⟨n,by omega,hf,hi⟩
      · rintro ⟨x,hx,hf',hi⟩
        by_cases hx' : x = n
        · right; omega
        · exact Or.inl ⟨x,by omega,hf',hi⟩

private theorem bits_and (f g : Nat → Bool) (n : Nat) :
    bits (fun x => f x && g x) n = bits f n &&& bits g n := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and, Bool.and_eq_true, (bits_spec _ _).2,
    (bits_spec f n).2, (bits_spec g n).2]
  constructor
  · rintro ⟨x,hx,hh,hi⟩
    exact ⟨⟨x,hx,(Bool.and_eq_true_iff.mp hh).1,hi⟩,⟨x,hx,(Bool.and_eq_true_iff.mp hh).2,hi⟩⟩
  · rintro ⟨⟨x,hx,hf,hi⟩,⟨y,_,hg,hj⟩⟩
    have : y = x := by omega
    subst y
    exact ⟨x,hx,Bool.and_eq_true_iff.mpr ⟨hf,hg⟩,hi⟩

private def oneMask (p : Nat × Nat) (j : Nat) :=
  let h := p.2/2
  let ones360 := (1024^360-1)/1023
  if p.1 % 2 == j then ones360 - (1024^360-1)/(1024^h-1)*1024^(p.1/2)
  else ones360

private def mask : System → Nat → Nat
  | [], _ => (1024^360-1)/1023
  | p::ps, j => oneMask p j &&& mask ps j

private def canonical (C : System) :=
  C.all (fun p => small.contains p.2 && decide (p.1 < p.2))

private theorem oneMask_ok :
    small.all (fun m => (List.range m).all fun r =>
      [0,1].all fun j => oneMask (r,m) j == pack (uncovList [(r,m)] 360 j)) = true := by
  decide +kernel

set_option exponentiation.threshold 360 in
private theorem mask_eq (C : System) (j : Nat) (hj : j ∈ [0,1]) (hc : canonical C = true) :
    mask C j = pack (uncovList C 360 j) := by
  induction C with
  | nil =>
    have h : [0,1].all (fun i => (1024^360-1)/1023 == pack (uncovList [] 360 i)) = true := by
      decide +kernel
    exact beq_iff_eq.mp (List.all_eq_true.mp h j hj)
  | cons p ps ih =>
    unfold canonical at hc
    rw [List.all_cons] at hc
    obtain ⟨hh,ht⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hm,hr⟩ := Bool.and_eq_true_iff.mp hh
    have h1 := List.all_eq_true.mp oneMask_ok p.2 (List.contains_iff_mem.mp hm)
    have h2 := List.all_eq_true.mp h1 p.1 (List.mem_range.mpr (of_decide_eq_true hr))
    have he : oneMask p j = pack (uncovList [p] 360 j) :=
      beq_iff_eq.mp (List.all_eq_true.mp h2 j hj)
    rw [mask, ih ht, he]
    change bits (fun x => !coveredBy [p] (2*x+j)) 360 &&&
      bits (fun x => !coveredBy ps (2*x+j)) 360 =
      bits (fun x => !coveredBy (p::ps) (2*x+j)) 360
    rw [← bits_and]
    simp only [coveredBy, List.any_cons, List.any_nil, Bool.or_false, Bool.not_or]

private def weight (a b u v h0 h1 g : Nat) :=
  max (2*a*(g/2 * cap u h0 (g/2))) (2*b*(g/2 * cap v h1 (g/2)))

private def strict (C : System) (a b h0 h1 : Nat) :=
  let u := pack (uncovList C 360 0)
  let v := pack (uncovList C 360 1)
  let w := weight a b u v h0 h1
  let credit := sumNat ((C.map Prod.snd).map fun m => qCeil m * w (Nat.gcd m 720))
  decide ((C.map Prod.snd).Nodup) && (C.map Prod.snd).all small.contains &&
    decide (total w + 720 * max a b * tailCeil <
      Dscale * (a * (u % 1023) + b * (v % 1023)) + credit)

private def fastStrict (C : System) (a b h0 h1 : Nat) :=
  let u := mask C 0
  let v := mask C 1
  let w := weight a b u v h0 h1
  let credit := sumNat ((C.map Prod.snd).map fun m => qCeil m * w (Nat.gcd m 720))
  canonical C && (decide ((C.map Prod.snd).Nodup) && (C.map Prod.snd).all small.contains &&
    decide (total w + 720 * max a b * tailCeil <
      Dscale * (a * (u % 1023) + b * (v % 1023)) + credit))

private theorem strict_sound {C : System} {a b h0 h1 : Nat}
    (hk : strict C a b h0 h1 = true) (hc : Possible C) : False := by
  obtain ⟨S,hs,hg,hi⟩ := hc
  obtain ⟨hk',hlt⟩ := Bool.and_eq_true_iff.mp hk
  obtain ⟨hnd',hsub⟩ := Bool.and_eq_true_iff.mp hk'
  have hnd : (C.map Prod.snd).Nodup := of_decide_eq_true hnd'
  have sub : ∀ m ∈ C.map Prod.snd, m ∈ small :=
    fun m hm => List.contains_iff_mem.mp (List.all_eq_true.mp hsub m hm)
  have len (j : Nat) : (uncovList C 360 j).length ≤ 360 :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
  let w := weight a b (pack (uncovList C 360 0)) (pack (uncovList C 360 1)) h0 h1
  refine refute_leaf validBox11 box11_classification w (weighted w) S C (C.map Prod.snd)
    a b hs (fun p hp => (hg p hp).1) (fun p hp => (hg p hp).2)
    (fun p hp => (small_spec _ (sub p.2 (List.mem_map_of_mem hp))).2.1) hnd
    (fun p hp => ⟨hi p hp,List.mem_map_of_mem hp⟩) ?_ hnd
    (fun m hm => (small_spec _ (sub m hm)).2.2) ?_ ?_
  · intro p hp he
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp he
    exact (unique_of_nodup_snd hs.2.1 (hi q hq) hp eq) ▸ hq
  · intro g
    apply Nat.max_le.mpr
    exact ⟨Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (cap_ge _ (len 0) h0 (g/2))))
      (Nat.le_max_left _ _), Nat.le_trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (cap_ge _ (len 1) h1 (g/2))))
        (Nat.le_max_right _ _)⟩
  · have less := of_decide_eq_true hlt
    rw [count_eq _ (len 0), count_eq _ (len 1)] at less
    exact less

private inductive Tree where
  | leaf (a b h0 h1 : Nat)
  | node (m : Nat) (moves : List Move) (children : List (Nat × Tree))

private def routes (C : System) (m : Nat) (ts : List Move) (kids : List (Nat × Tree)) :=
  small.contains m && (ts.length == m) &&
  ((List.range m).zip ts).all fun z =>
    validMove z.2 && (C.map (moved z.2) == C) &&
      (kids.map Prod.fst).contains (moved z.2 (z.1,m)).1

private def verify : Nat → System → Tree → Bool
  | 0, _, _ => false
  | _+1, C, .leaf a b h0 h1 => fastStrict C a b h0 h1
  | n+1, C, .node m ts kids =>
    routes C m ts kids && kids.all (fun p => verify n ((p.1,m)::C) p.2)

private theorem verify_sound (n : Nat) (C : System) (t : Tree)
    (h : verify n C t = true) (hc : Possible C) : False := by
  induction n generalizing C t with
  | zero => simp [verify] at h
  | succ n ih =>
    cases t with
    | leaf a b h0 h1 =>
      rw [verify, fastStrict] at h
      have hcan : canonical C = true := (Bool.and_eq_true_iff.mp h).1
      rw [mask_eq C 0 (by simp) hcan, mask_eq C 1 (by simp) hcan] at h
      exact strict_sound (a := a) (b := b) (h0 := h0) (h1 := h1)
        (Bool.and_eq_true_iff.mp h).2 hc
    | node m ts kids =>
      rw [verify] at h
      obtain ⟨hr,hkids⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨hm,hroutes⟩ := Bool.and_eq_true_iff.mp hr
      obtain ⟨hsmall,hlen⟩ := Bool.and_eq_true_iff.mp hm
      have hs : m ∈ small := List.contains_iff_mem.mp hsmall
      obtain ⟨r,hc'⟩ := fill hc hs
      have hg := (small_spec m hs).1.1
      have hpos := hg.1
      have h2 := Nat.dvd_of_mod_eq_zero (erdos273_modulus_even _ hg)
      have ht : (List.range m).length = ts.length :=
        List.length_range.trans (beq_iff_eq.mp hlen).symm
      obtain ⟨k,hk⟩ := mem_zip_of_mem_left ht (List.mem_range.mpr (Nat.mod_lt r (by omega)))
      have hroute := List.all_eq_true.mp hroutes (r%m,k) hk
      obtain ⟨hv,hmem⟩ := Bool.and_eq_true_iff.mp hroute
      obtain ⟨hmove,heq⟩ := Bool.and_eq_true_iff.mp hv
      have he : C.map (moved k) = C := beq_iff_eq.mp heq
      have hstep := move_possible hc' (t := k) hmove
      rw [List.map_cons,he] at hstep
      have hmoved : moved k (r%m,m) = moved k (r,m) := by
        simp only [moved, jump, Nat.mod_mod, Nat.mod_mod_of_dvd r h2]
      have hin : (moved k (r%m,m)).1 ∈ kids.map Prod.fst := List.contains_iff_mem.mp hmem
      rw [hmoved] at hin
      obtain ⟨p,hp,eq⟩ := List.mem_map.mp hin
      have hchild := List.all_eq_true.mp hkids p hp
      rw [eq] at hchild
      exact ih _ _ hchild hstep

/- Certificate data. Each hint stores one proposed maximum at digit g
   for every half-gcd g dividing 360. Each node lists a shift per raw
   residue followed by the representative residue and subtree pairs. -/
private def hint0 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020971229473495592605891233927373542805974703149080904376134029779745430863385466769649222378893647922533809873706063051152312167253424789375203782407354053621071243902897080463795315611616547308432413675532858055087718400
private def hint1 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020976745125758694593189962655580973719770311262189989488486927049141647062272890985480980458484321449117182473791245313766092258553427631254723261253467678081639237311235191073199063095687400256846455125863452230426140672
private def hint2 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020976745125758694593189962655580973719770311262189989488486927049141647062272890985478073103587139021554985178559693295628677693110678359013597300456745120929185645617930426866062265755326470521056832309343793925000064000
private def hint3 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606686955589307671816369214814485955673432657475799363076617182102151165823450326329621952129880500634074589585814137665686568745824514726677719015372810087938382044287567048933550902100281586382017514964099628024375051351855244887209332671563420238729125048708229720883404800
private def hint4 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020976745125758694593189962655580973719770311262189989488486927049141647062272890985469351038895591731121643658604311472248676480773394919301102039578906910979837159287807714252475038072753559285833999708052025151114567680
private def hint5 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020971229473495592605891233927373542805974703149080904376134029779745430863385466769660851798482377640529348688892996892669727945033457501328825004081914820722873321926324557284519340634550388274489482158743913537311375360
private def hint6 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020971229473495592605891233927373542805974703149080904376134029779745430863385466769657944443585195212967151393661444874532313379590708229087699043285192263570419730233019793077382543294189458539937799381509635510005657600
private def hint7 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020971229473495592605891233927373542805974703149080904376134029779745430863385466769657944443585195210384901515574536284876394207587696354757993250455968750739757159816283653079990264740359417863987686923414943352618188800
private def hint8 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020976745125758694593189962655580973719770311262189989488486927049141647062272890985469351038895591728539393780517402882592757308770383044971396246749683398149174588871071574255082759518923518609882678324141093865245478912
private def hint9 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606686955589307671816369214814485955673432657475799363076622697754414267810749055057829383043676108747183674698167034935082784944711938942497847675374753896526215829185815470029915215620251716307915772135652485383140966735233383135023166274342085187742461854864512902779463680
private def hint10 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020971229473495592605891233927373542805974703149080904376134029779745430863385466769649222378893647927698309629879880230464150511259448538034615368065801079282396384736369360458579872719276628660332638591715486970421575680
private def hint11 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020976745125758694593189962655580973719770311262189989488486927049141647062272890985480980458484321441370432839530519544798334742544392008265605882765797139589651526061026771081022227434197278228992490974117147573936701440
private def hint12 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020971229473495592605891233927373542805974703149080904376134029779745430863385466769649222378893647930280559507966788820120069683262460412364321160895024592113058955153105500455972151273106669336282751049806801428088504320
private def hint13 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020976745125758694593189962655580973719770311262189989488486927049141647062272890985480980458484321438788182961443610955142415570541380133935900089936573626758988955644290631083629948880367237553041169590201712688440221696
private def hint14 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020976745125758694593189962655580973719770311262189989488486927049141647062272890985480980458484321438788182961443610955142415570541380133935900089936573626758988955644290631083629948880367237553041169590192705489185439744
private def hint15 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020976745125758694593189962655580973719770311262189989488486927049141647062272890985480980458484321438788182961443610955142415570541380133935900089936573626758988955644290631072211967338719558504574881834592240755546402816
private def hint16 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020976745125758694593189962655580973719770311262189989488486927049141647062272890985478073103587139013808235544298967526660920177101642736024479921969074582437197934367722006873885430093836348493202868157600866968231168000
private def hint17 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020976745125758694593189962655580973719770311262189989488486927049141647062272890985478073103587139011225985666212058937005001005098630861694774129139851069606535363950985866876493151540006307817251546773686557982641536000
private def hint18 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020976745125758694593189962655580973719770311262189989488486927049141647062272890985478073103587139011225985666212058937005001005098630861694774129139851069606535363950985866876493151540006301478998545632530543299844512768
private def hint19 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020976745125758694593189962655580973719770311262189989488486927049141647062272890985478073103587139011225985666212058937005001005098630861694774129139851069606535363950985866866502417691064588649843544987529958891219716096
private def hint20 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020976745125758694593189962655580973719770311262189989488486927049141647062272890985478073103587139011225985666212058937005001005098630861694774129139851069606535363950985866876493151540006307817251546773679802583200449536
private def hint21 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020976745125758694593189962655580973719770311262189989488486927049141647062272890985478073103587139011225985666212058937005001005092519753765770670881045732541307229467831461685504608939156160963527399929795741020304034816
private def hint22 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606686955589307671816369214814485955673432657475799363076617182102151165823450326329621952129880500634074589585814137665686568745824514726677719015372810093102881800461384228245389246106305335041429100622546653685700192185327524881993889779223499055328149508429803842988769280
private def hint23 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606686955589307671816369214814485955673432657475799363076617182102151165823450326329621952129880500634074589585814137665686568745824514726677719015372810085356132166200658459277631730097269712052311722134876115193712480935119104889817054117733380830429612818847442659830722560
private def hint24 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020976745125758694593189962655580973719770311262189989488486927049141647062272890985480980458484321441370432839530519544798334742544392008265605882765797139589651526061026771081022227434197278228992490974103636775054528512
private def hint25 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606686955589307671816369214814485955673432657475799363076617182102151165823450326329621952129880500634074589585814137665686568745824514726677719015372810095685131678548292817901308418109317209371134893451770166516362762602063664879386168333053538463627661738290590904041451520
private def hint26 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606686955589307671816369214814485955673432657475799363076617182102151165823450326329621952129880500634074589585814137665686568745824514726677719015372810095685131678548292817901308418109317209371134893451770166516362762602063664879386168333053538463624034960831740419438119936
private def hint27 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020976745125758694593189962655580973719770311262189989488486927049141647062272890985480980458484321438788182961443610955142415570541380133935900089936573626758988955644290631083629948880367237553038751738553471832781119488
private def hint28 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020976745125758694593189962655580973719770311262189989488486927049141647062272890985480980458484321438788182961443610955142415570541380133935900089931273085564653802655540738581401193324909417877797670372828093758774059008
private def hint29 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020976745125758694593189962655580973719770311262189989488486927049141647062272890985480980458484321438788182961443610955142415570541380133935900089936573626758988955644290631072211967338719558494668943668669964882769211392
private def hint30 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020976745125758694593189962655580973719770311262189989488486927049141647062272890985480980458484321438788182961443610955142415570541380133935900089931273085564653802655540738569983211783261738839234902931510671250097831936
private def hint31 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020976745125758694593189962655580973719770311262189989488486927049141647062272890985469351038895591736286143414778128651560514824779418667960513625237353936641162300121279994247259595180413640637736642475873887722852745216
private def hint32 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020971229473495592605891233927373542805974703149080904376134029779745430863385466769660851798482377632782599054632271123701970429024421878339707625594244282230885610676116137292342504973060266246639144784456459365428428800
private def hint33 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020976745125758694593189962655580973719770311262189989488486927049141647062272890985469351038895591738868393292865037241216433996782430542290219418066577449471824870538016134244651873734243681313687963859784819008721833984
private def hint34 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020971229473495592605891233927373542805974703149080904376134029779745430863385466769660851798482377630200349176545362534046051257021410004010001832765020769400223040259379997294950226419230225570689032326360641308134113280
private def hint35 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020971229473495592605891233927373542805974703149080904376134029779745430863385466769660851798482377630200349176545362534046051257021410004010001832765020769400223040259379997294950226419230225570689032326351634108879339520
private def hint36 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020971229473495592605891233927373542805974703149080904376134029779745430863385466769660851798482377630200349176545362534046051257021410004010001832765020769400223040259379997283532244877582546522222744570751169383830241280
private def hint37 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020971229473495592605891233927373542805974703149080904376134029779745430863385466769657944443585195205220401759400719105564555863581672606098581664797521725078432018982811373085205707632699336512087462007225559037843251200
private def hint38 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020971229473495592605891233927373542805974703149080904376134029779745430863385466769657944443585195202638151881313810515908636691578660731768875871968298212247769448566075233087813429078869295836137349549130866880455782400
private def hint39 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020971229473495592605891233927373542805974703149080904376134029779745430863385466769657944443585195202638151881313810515908636691578660731768875871968298212247769448566075233087813429078869289497884348407974852197664010240
private def hint40 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020971229473495592605891233927373542805974703149080904376134029779745430863385466769657944443585195202638151881313810515908636691578660731768875871968298212247769448566075233077822695229927576668729347762974267796550164480
private def hint41 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020971229473495592605891233927373542805974703149080904376134029779745430863385466769657944443585195202638151881313810515908636691578660731768875871968298212247769448566075233087813429078869295836137349549124111481014702080
private def hint42 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020971229473495592605891233927373542805974703149080904376134029779745430863385466769657944443585195202638151881313810515908636691572549623839872413709492875182541314082920827896824886478019148982413202708698814439460270080
private def hint43 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606686955589307671816369214814485955673432657475799363076622697754414267810749055057829383043676108747183674698167034935082784944711938942497847675374753901690715585359632649341753559626275464967327357794099511044466107568705663129807723382002164004343904166225320681287049216
private def hint44 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606686955589307671816369214814485955673432657475799363076622697754414267810749055057829383043676108747183674698167034935082784944711938942497847675374753893943965951098906880373996043617239841978209979306428972552478396318497243137630887720512045779441740699184109013525670912
private def hint45 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020971229473495592605891233927373542805974703149080904376134029779745430863385466769660851798482377632782599054632271123701970429024421878339707625594244282230885610676116137292342504973060266246639144784442948566546268160
private def hint46 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606686955589307671816369214814485955673432657475799363076622697754414267810749055057829383043676108747183674698167034935082784944711938942497847675374753901690715585359632649341753559626275464967327357794099511044466107567173167588941834523643816975955654939862436767154159616
private def hint47 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020971229473495592605891233927373542805974703149080904376134029779745430863385466769660851798482377632782599054632271123701970429024421878339707625594244282230885610676116137292342504973060266244163264705872188010305562624
private def hint48 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020971229473495592605891233927373542805974703149080904376134029779745430863385466769660851798482377632782599054632271123701970429024421878339707625594244282230885610676116137292342504973060266244163264705872188010292973568
private def hint49 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606686955589307671816369214814485955673432657475799363076622697754414267810749055057829383043676108747183674698167034935082784944711938942497847675374753901690715585354935564176205893170496503773748683739348145946649467824226090105011527607080885085930512479307155493089288192
private def hint50 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606686955589307671816369214814485955673432657475799363076622697754414267810749055057829383043676108747183674698167034935082784944711938942497847675374753904272965463446541238997672731629287339297033150623323023875128677985441803127200001935832203412644625321905724570540841984
private def hint51 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606686955589307671816369214814485955673432657475799363076622697754414267810749055057829383043676108747183674698167034935082784944711938942497847675374753896526215829185815470029915215620251716307915772135652485383140966733700887594157277415983738159354212628501628988648673280
private def hint52 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020971229473495592605891233927373542805974703149080904376134029779745430863385466769660851798482377630200349176545362534046051257021410004010001832765020769400223040259379997294950226419230225568213152247789880751893403648
private def hint53 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606686955589307671816369214814485955673432657475799363076622697754414267810749055057829383043676108747183674698167034935082784944711938942497847675374753896526215829181118384864367549164472755114337098080901120285324326990753810110226970499420806269329070167946352112632412160
private def hint54 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606686955589307671816369214814485955673432657475799363076622697754414267810749055057829383043676108747183674698167034935082784944711938942497847675374753904272965463446541238997672731629287339297033150623323023875128677983909307586334113077473856384256376095542840656406902784
private def hint55 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020971229473495592605891233927373542805974703149080904376134029779745430863385466769660851798482377630200349176545362534046051257021410004010001832765020769400223040259379997294950226419230225568213152247780873552638633984
private def hint56 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020971229473495592605891233927373542805974703149080904376134029779745430863385466769660851798482377630200349176545362534046051257021410004010001832765020769400223040259379997294950226419230225568213152247780873552628144128
private def hint57 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606686955589307671816369214814485955673432657475799363076622697754414267810749055057829383043676108747183674698167034935082784944711938942497847675374753904272965463441844153832125065173508378103454476568571658777312038240962230102403806160910924494227606857528706698714394624
private def hint58 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606686955589307671816369214814485955673432657475799363076622697754414267810749055057829383043676108747183674698167034935082784944711938942497847675374753904272965463441844153832125065173508378103454476568571658777312038240962230102403806160910924494231233634987557183317726208
private def hint59 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020971229473495592605891233927373542805974703149080904376134029779745430863385466769660851798482377630200349176545362534046051257021410004010001832765020769400223040259379997294950226419230225570686614474712400452475019264
private def hint60 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020971229473495592605891233927373542805974703149080904376134029779745430863385466769660851798482377630200349176545362534046051257021410004010001832759720228205887887270630104792721470863772405895445533108987022378467958784
private def hint61 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606686955589307671816369214814485955673432657475799363076622697754414267810749055057829383043676108747183674698167034935082784944711938942497847675374753904272965463441844153832125065173508378103454476568571658777312038240962230102403806160910924494227606857528713295790458880
private def hint62 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020971229473495592605891233927373542805974703149080904376134029779745430863385466769660851798482377630200349176545362534046051257021410004010001832765020769400223040259379997283532244877582546519746864485262879802085447680
private def hint63 : Nat := 5104866514341945590710842651568281920101670963940301617298884589783947025654989209426383867325613524543351416833597764127456946916446081781809010549986553357741499190223136441251634489586652942274537384864347088262714867022887786366083090924141383506229439852977377003900548348898351843259305917045924853771632524370243927651743845488737416874805848368486492650738383584061192790228759690288354373732123915430018234619975254042908858938625059308072478312356363081018346276548919002917583248151532523790105677074132985556300525623246994398997839538672729804277472239425619752256093938789095608950963826098771452794096633111082922537788175233198892774744958307531395108063606449468586368058822733270780919215004131048297469917392898882278688726057626626127288326992013805082683572322592839027913091744069671854606695408301805842460310852251044619939136959033015941020971229473495592605891233927373542805974703149080904376134029779745430863385466769660851798482377630200349176545362534046051257021410004010001832765020769400223040259379997283532244877582546519746864492180408829737021440

private def fork0 : Tree := .node 16 [(0, 0), (0, 0), (0, 0), (0, 2), (180, 0), (0, 4), (180, 0), (0, 6), (120, 0), (0, 8), (120, 0), (0, 10), (60, 0), (0, 12), (60, 0), (0, 14)]
  [ (0, .leaf 1 1 hint0 hint1),
    (1, .leaf 1 1 hint0 hint2),
    (2, .leaf 1 1 hint3 hint1) ]

private def fork1 : Tree := .node 18 [(0, 0), (0, 0), (0, 0), (0, 560), (0, 0), (0, 400), (24, 0), (0, 240), (24, 0), (0, 80), (24, 0), (0, 640), (12, 0), (0, 480), (12, 0), (0, 320), (12, 0), (0, 160)]
  [ (0, .leaf 1 1 hint4 hint6),
    (1, .leaf 1 1 hint4 hint7),
    (2, .leaf 1 1 hint8 hint6),
    (4, .leaf 1 1 hint8 hint6) ]

private def fork2 : Tree := .node 16 [(0, 0), (0, 0), (0, 0), (0, 50), (36, 0), (0, 20), (36, 0), (0, 70), (24, 0), (0, 40), (24, 0), (0, 10), (12, 0), (0, 60), (12, 0), (0, 30)]
  [ (0, .leaf 1 1 hint4 hint5),
    (1, fork1),
    (2, .leaf 1 1 hint9 hint5) ]

private def fork3 : Tree := .node 10 [(0, 0), (0, 0), (12, 0), (0, 2), (24, 0), (0, 4), (36, 0), (0, 6), (48, 0), (0, 8)]
  [ (0, fork0),
    (1, fork2) ]

private def fork4 : Tree := .node 12 [(0, 0), (0, 0), (0, 0), (0, 0), (160, 0), (0, 0), (160, 0), (0, 18), (80, 0), (0, 18), (80, 0), (0, 18)]
  [ (0, .leaf 1 1 hint12 hint13),
    (1, .leaf 1 1 hint12 hint13),
    (2, .leaf 1 1 hint0 hint13),
    (3, .leaf 1 1 hint12 hint14),
    (5, .leaf 1 1 hint12 hint15) ]

private def fork5 : Tree := .node 12 [(0, 0), (0, 0), (0, 0), (0, 0), (160, 0), (0, 0), (160, 0), (0, 18), (80, 0), (0, 18), (80, 0), (0, 18)]
  [ (0, .leaf 1 1 hint12 hint13),
    (1, .leaf 1 1 hint12 hint13),
    (2, .leaf 1 1 hint0 hint13),
    (3, .leaf 1 1 hint12 hint15),
    (5, .leaf 1 1 hint12 hint14) ]

private def fork6 : Tree := .node 18 [(0, 0), (0, 0), (560, 0), (0, 0), (400, 0), (0, 0), (240, 0), (0, 6), (80, 0), (0, 6), (640, 0), (0, 6), (480, 0), (0, 12), (320, 0), (0, 12), (160, 0), (0, 12)]
  [ (0, .leaf 1 1 hint10 hint11),
    (1, .leaf 1 1 hint12 hint11),
    (3, fork4),
    (5, fork5) ]

private def fork7 : Tree := .node 12 [(0, 0), (0, 0), (0, 0), (0, 0), (40, 0), (0, 0), (40, 0), (0, 0), (20, 0), (0, 0), (20, 0), (0, 0)]
  [ (0, .leaf 1 1 hint12 hint17),
    (1, .leaf 1 1 hint12 hint17),
    (2, .leaf 1 1 hint0 hint17),
    (3, .leaf 5 4 hint12 hint18),
    (5, .leaf 1 1 hint12 hint19),
    (7, .leaf 1 1 hint12 hint17),
    (9, .leaf 1 1 hint12 hint20),
    (11, .leaf 7 6 hint12 hint21) ]

private def fork8 : Tree := .node 12 [(0, 0), (0, 0), (0, 0), (0, 0), (40, 0), (0, 0), (40, 0), (0, 0), (20, 0), (0, 0), (20, 0), (0, 0)]
  [ (0, .leaf 1 1 hint12 hint17),
    (1, .leaf 1 1 hint12 hint17),
    (2, .leaf 1 1 hint0 hint17),
    (3, .leaf 7 6 hint12 hint21),
    (5, .leaf 1 1 hint12 hint20),
    (7, .leaf 1 1 hint12 hint17),
    (9, .leaf 1 1 hint12 hint19),
    (11, .leaf 5 4 hint12 hint18) ]

private def fork9 : Tree := .node 18 [(0, 0), (0, 0), (20, 0), (0, 0), (40, 0), (0, 0), (60, 0), (0, 96), (80, 0), (0, 96), (100, 0), (0, 96), (120, 0), (0, 48), (140, 0), (0, 48), (160, 0), (0, 48)]
  [ (0, .leaf 1 1 hint10 hint16),
    (1, .leaf 1 1 hint12 hint16),
    (3, fork7),
    (5, fork8) ]

private def fork10 : Tree := .node 12 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 6), (0, 0), (0, 6), (0, 0), (0, 6)]
  [ (0, .leaf 1 1 hint22 hint11),
    (1, .leaf 1 1 hint22 hint11),
    (2, .leaf 1 1 hint23 hint11),
    (3, .leaf 5 4 hint22 hint24),
    (4, .leaf 1 1 hint22 hint11),
    (5, .leaf 5 4 hint22 hint24),
    (6, .leaf 1 1 hint3 hint11),
    (8, .leaf 1 1 hint22 hint11),
    (10, .leaf 1 1 hint23 hint11) ]

private def fork11 : Tree := .node 30 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 36), (0, 0), (0, 36), (160, 0), (0, 36), (160, 0), (0, 72), (160, 0), (0, 72), (160, 0), (0, 72), (160, 0), (0, 108), (80, 0), (0, 108), (80, 0), (0, 108), (80, 0), (0, 144), (80, 0), (0, 144), (80, 0), (0, 144)]
  [ (0, .leaf 1 1 hint25 hint14),
    (1, .leaf 1 1 hint25 hint14),
    (2, .leaf 1 1 hint26 hint14),
    (3, .leaf 1 1 hint25 hint27),
    (4, .leaf 1 1 hint26 hint14),
    (5, .leaf 1 1 hint25 hint28),
    (6, .leaf 1 1 hint26 hint14),
    (8, .leaf 1 1 hint26 hint14) ]

private def fork12 : Tree := .node 30 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 36), (0, 0), (0, 36), (160, 0), (0, 36), (160, 0), (0, 72), (160, 0), (0, 72), (160, 0), (0, 72), (160, 0), (0, 108), (80, 0), (0, 108), (80, 0), (0, 108), (80, 0), (0, 144), (80, 0), (0, 144), (80, 0), (0, 144)]
  [ (0, .leaf 1 1 hint25 hint15),
    (1, .leaf 1 1 hint25 hint15),
    (2, .leaf 100 99 hint26 hint15),
    (3, .leaf 28 27 hint25 hint29),
    (4, .leaf 100 99 hint26 hint15),
    (5, .leaf 32 27 hint25 hint30),
    (6, .leaf 100 99 hint26 hint15),
    (8, .leaf 100 99 hint26 hint15) ]

private def fork13 : Tree := .node 12 [(0, 0), (0, 0), (0, 0), (0, 0), (160, 0), (0, 0), (160, 0), (0, 18), (80, 0), (0, 18), (80, 0), (0, 18)]
  [ (0, .leaf 1 1 hint25 hint13),
    (1, .leaf 1 1 hint25 hint13),
    (2, .leaf 1 1 hint3 hint13),
    (3, fork11),
    (5, fork12) ]

private def fork14 : Tree := .node 30 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 36), (0, 0), (0, 36), (160, 0), (0, 36), (160, 0), (0, 72), (160, 0), (0, 72), (160, 0), (0, 72), (160, 0), (0, 108), (80, 0), (0, 108), (80, 0), (0, 108), (80, 0), (0, 144), (80, 0), (0, 144), (80, 0), (0, 144)]
  [ (0, .leaf 1 1 hint25 hint15),
    (1, .leaf 1 1 hint25 hint15),
    (2, .leaf 100 99 hint26 hint15),
    (3, .leaf 32 27 hint25 hint30),
    (4, .leaf 100 99 hint26 hint15),
    (5, .leaf 28 27 hint25 hint29),
    (6, .leaf 100 99 hint26 hint15),
    (8, .leaf 100 99 hint26 hint15) ]

private def fork15 : Tree := .node 30 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 36), (0, 0), (0, 36), (160, 0), (0, 36), (160, 0), (0, 72), (160, 0), (0, 72), (160, 0), (0, 72), (160, 0), (0, 108), (80, 0), (0, 108), (80, 0), (0, 108), (80, 0), (0, 144), (80, 0), (0, 144), (80, 0), (0, 144)]
  [ (0, .leaf 1 1 hint25 hint14),
    (1, .leaf 1 1 hint25 hint14),
    (2, .leaf 1 1 hint26 hint14),
    (3, .leaf 1 1 hint25 hint28),
    (4, .leaf 1 1 hint26 hint14),
    (5, .leaf 1 1 hint25 hint27),
    (6, .leaf 1 1 hint26 hint14),
    (8, .leaf 1 1 hint26 hint14) ]

private def fork16 : Tree := .node 12 [(0, 0), (0, 0), (0, 0), (0, 0), (160, 0), (0, 0), (160, 0), (0, 18), (80, 0), (0, 18), (80, 0), (0, 18)]
  [ (0, .leaf 1 1 hint25 hint13),
    (1, .leaf 1 1 hint25 hint13),
    (2, .leaf 1 1 hint3 hint13),
    (3, fork14),
    (5, fork15) ]

private def fork17 : Tree := .node 18 [(0, 0), (0, 0), (560, 0), (0, 0), (400, 0), (0, 0), (240, 0), (0, 6), (80, 0), (0, 6), (640, 0), (0, 6), (480, 0), (0, 12), (320, 0), (0, 12), (160, 0), (0, 12)]
  [ (0, fork10),
    (1, .leaf 4 3 hint25 hint11),
    (3, fork13),
    (5, fork16) ]

private def fork18 : Tree := .node 16 [(0, 0), (0, 0), (0, 0), (0, 18), (20, 0), (0, 36), (20, 0), (0, 6), (40, 0), (0, 24), (40, 0), (0, 42), (60, 0), (0, 12), (60, 0), (0, 30)]
  [ (0, fork6),
    (1, fork9),
    (2, fork17) ]

private def fork19 : Tree := .node 12 [(0, 0), (0, 0), (0, 0), (0, 0), (16, 0), (0, 0), (16, 0), (0, 90), (32, 0), (0, 90), (32, 0), (0, 90)]
  [ (0, .leaf 1 1 hint33 hint34),
    (1, .leaf 1 1 hint33 hint34),
    (2, .leaf 1 1 hint4 hint34),
    (3, .leaf 1 1 hint33 hint35),
    (5, .leaf 1 1 hint33 hint36) ]

private def fork20 : Tree := .node 12 [(0, 0), (0, 0), (0, 0), (0, 0), (16, 0), (0, 0), (16, 0), (0, 90), (32, 0), (0, 90), (32, 0), (0, 90)]
  [ (0, .leaf 1 1 hint33 hint34),
    (1, .leaf 1 1 hint33 hint34),
    (2, .leaf 1 1 hint4 hint34),
    (3, .leaf 1 1 hint33 hint36),
    (5, .leaf 1 1 hint33 hint35) ]

private def fork21 : Tree := .node 18 [(0, 0), (0, 0), (128, 0), (0, 0), (112, 0), (0, 0), (96, 0), (0, 60), (80, 0), (0, 60), (64, 0), (0, 60), (48, 0), (0, 30), (32, 0), (0, 30), (16, 0), (0, 30)]
  [ (0, .leaf 1 1 hint31 hint32),
    (1, .leaf 1 1 hint33 hint32),
    (3, fork19),
    (5, fork20) ]

private def fork22 : Tree := .node 12 [(0, 0), (0, 0), (0, 0), (0, 0), (4, 0), (0, 0), (4, 0), (0, 0), (8, 0), (0, 0), (8, 0), (0, 0)]
  [ (0, .leaf 1 1 hint33 hint38),
    (1, .leaf 1 1 hint33 hint38),
    (2, .leaf 1 1 hint4 hint38),
    (3, .leaf 1 1 hint33 hint39),
    (5, .leaf 1 1 hint33 hint40),
    (7, .leaf 1 1 hint33 hint38),
    (9, .leaf 1 1 hint33 hint41),
    (11, .leaf 1 1 hint33 hint42) ]

private def fork23 : Tree := .node 12 [(0, 0), (0, 0), (0, 0), (0, 0), (4, 0), (0, 0), (4, 0), (0, 0), (8, 0), (0, 0), (8, 0), (0, 0)]
  [ (0, .leaf 1 1 hint33 hint38),
    (1, .leaf 1 1 hint33 hint38),
    (2, .leaf 1 1 hint4 hint38),
    (3, .leaf 1 1 hint33 hint42),
    (5, .leaf 1 1 hint33 hint41),
    (7, .leaf 1 1 hint33 hint38),
    (9, .leaf 1 1 hint33 hint40),
    (11, .leaf 1 1 hint33 hint39) ]

private def fork24 : Tree := .node 18 [(0, 0), (0, 0), (20, 0), (0, 0), (4, 0), (0, 0), (24, 0), (0, 240), (8, 0), (0, 240), (28, 0), (0, 240), (12, 0), (0, 480), (32, 0), (0, 480), (16, 0), (0, 480)]
  [ (0, .leaf 4 5 hint31 hint37),
    (1, .leaf 1 1 hint33 hint37),
    (3, fork22),
    (5, fork23) ]

private def fork25 : Tree := .node 40 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (288, 0), (0, 0), (288, 0), (0, 0), (288, 0), (0, 0), (288, 0), (0, 0), (576, 0), (0, 0), (576, 0), (0, 0), (576, 0), (0, 60), (576, 0), (0, 60), (144, 0), (0, 60), (144, 0), (0, 60), (144, 0), (0, 60), (144, 0), (0, 60), (432, 0), (0, 60), (432, 0), (0, 60), (432, 0), (0, 60), (432, 0), (0, 60)]
  [ (0, .leaf 1 1 hint43 hint45),
    (1, .leaf 1 1 hint43 hint45),
    (2, .leaf 1 1 hint46 hint45),
    (3, .leaf 1 1 hint43 hint47),
    (4, .leaf 1 1 hint43 hint45),
    (5, .leaf 1 1 hint43 hint48),
    (6, .leaf 1 1 hint49 hint45),
    (7, .leaf 1 1 hint43 hint47),
    (9, .leaf 1 1 hint43 hint48),
    (11, .leaf 1 1 hint43 hint45),
    (13, .leaf 1 1 hint43 hint48),
    (15, .leaf 1 1 hint43 hint47),
    (17, .leaf 1 1 hint43 hint48),
    (19, .leaf 1 1 hint43 hint47) ]

private def fork26 : Tree := .node 40 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (288, 0), (0, 0), (288, 0), (0, 0), (288, 0), (0, 0), (288, 0), (0, 0), (576, 0), (0, 0), (576, 0), (0, 0), (576, 0), (0, 60), (576, 0), (0, 60), (144, 0), (0, 60), (144, 0), (0, 60), (144, 0), (0, 60), (144, 0), (0, 60), (432, 0), (0, 60), (432, 0), (0, 60), (432, 0), (0, 60), (432, 0), (0, 60)]
  [ (0, .leaf 1 1 hint43 hint45),
    (1, .leaf 1 1 hint43 hint45),
    (2, .leaf 1 1 hint46 hint45),
    (3, .leaf 1 1 hint43 hint48),
    (4, .leaf 1 1 hint43 hint45),
    (5, .leaf 1 1 hint43 hint47),
    (6, .leaf 1 1 hint49 hint45),
    (7, .leaf 1 1 hint43 hint48),
    (9, .leaf 1 1 hint43 hint47),
    (11, .leaf 1 1 hint43 hint45),
    (13, .leaf 1 1 hint43 hint47),
    (15, .leaf 1 1 hint43 hint48),
    (17, .leaf 1 1 hint43 hint47),
    (19, .leaf 1 1 hint43 hint48) ]

private def fork27 : Tree := .node 12 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 30), (0, 0), (0, 30), (0, 0), (0, 30)]
  [ (0, .leaf 1 1 hint43 hint32),
    (1, .leaf 1 1 hint43 hint32),
    (2, .leaf 1 1 hint44 hint32),
    (3, fork25),
    (4, .leaf 1 1 hint43 hint32),
    (5, fork26),
    (6, .leaf 1 1 hint9 hint32),
    (8, .leaf 1 1 hint43 hint32),
    (10, .leaf 1 1 hint44 hint32) ]

private def fork28 : Tree := .node 12 [(0, 0), (0, 0), (0, 0), (0, 0), (16, 0), (0, 0), (16, 0), (0, 90), (32, 0), (0, 90), (32, 0), (0, 90)]
  [ (0, .leaf 1 1 hint50 hint32),
    (1, .leaf 1 1 hint50 hint32),
    (2, .leaf 1 1 hint9 hint32),
    (3, .leaf 1 1 hint50 hint45),
    (5, .leaf 1 1 hint50 hint45) ]

private def fork29 : Tree := .node 40 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (48, 0), (0, 0), (48, 0), (0, 90), (48, 0), (0, 90), (48, 0), (0, 90), (96, 0), (0, 90), (96, 0), (0, 90), (96, 0), (0, 180), (96, 0), (0, 180), (144, 0), (0, 180), (144, 0), (0, 180), (144, 0), (0, 180), (144, 0), (0, 270), (192, 0), (0, 270), (192, 0), (0, 270), (192, 0), (0, 270), (192, 0), (0, 270)]
  [ (0, .leaf 1 1 hint9 hint34),
    (1, .leaf 1 1 hint9 hint34),
    (2, .leaf 1 1 hint51 hint34),
    (3, .leaf 1 1 hint9 hint52),
    (4, .leaf 1 1 hint9 hint34),
    (5, .leaf 1 1 hint9 hint52),
    (6, .leaf 1 1 hint53 hint34),
    (7, .leaf 1 1 hint9 hint52),
    (9, .leaf 1 1 hint9 hint52) ]

private def fork30 : Tree := .node 30 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (160, 0), (0, 0), (160, 0), (0, 0), (160, 0), (0, 0), (160, 0), (0, 0), (160, 0), (0, 0), (80, 0), (0, 0), (80, 0), (0, 0), (80, 0), (0, 0), (80, 0), (0, 0), (80, 0), (0, 0)]
  [ (0, .leaf 1 1 hint57 hint35),
    (1, .leaf 1 1 hint58 hint35),
    (2, .leaf 1 1 hint57 hint35),
    (3, .leaf 1 1 hint58 hint59),
    (4, .leaf 1 1 hint57 hint35),
    (5, .leaf 1 1 hint58 hint60),
    (6, .leaf 1 1 hint61 hint35),
    (7, .leaf 1 1 hint58 hint35),
    (8, .leaf 1 1 hint57 hint35),
    (9, .leaf 1 1 hint58 hint59),
    (11, .leaf 1 1 hint58 hint35),
    (13, .leaf 1 1 hint58 hint35),
    (15, .leaf 1 1 hint58 hint59),
    (17, .leaf 1 1 hint58 hint60),
    (19, .leaf 1 1 hint58 hint35),
    (21, .leaf 1 1 hint58 hint35),
    (23, .leaf 1 1 hint58 hint60),
    (25, .leaf 1 1 hint58 hint35),
    (27, .leaf 1 1 hint58 hint59),
    (29, .leaf 1 1 hint58 hint60) ]

private def fork31 : Tree := .node 40 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (48, 0), (0, 0), (48, 0), (0, 0), (48, 0), (0, 0), (48, 0), (0, 0), (16, 0), (0, 0), (16, 0), (0, 0), (16, 0), (0, 180), (16, 0), (0, 180), (64, 0), (0, 180), (64, 0), (0, 180), (64, 0), (0, 180), (64, 0), (0, 180), (32, 0), (0, 180), (32, 0), (0, 180), (32, 0), (0, 180), (32, 0), (0, 180)]
  [ (0, .leaf 1 1 hint50 hint35),
    (1, .leaf 1 1 hint50 hint35),
    (2, .leaf 1 1 hint54 hint35),
    (3, .leaf 1 1 hint50 hint55),
    (4, .leaf 1 1 hint50 hint35),
    (5, .leaf 16 15 hint50 hint56),
    (6, fork30),
    (7, .leaf 1 1 hint50 hint55),
    (9, .leaf 16 15 hint50 hint56),
    (11, .leaf 1 1 hint50 hint35),
    (13, .leaf 16 15 hint50 hint56),
    (15, .leaf 1 1 hint50 hint55),
    (17, .leaf 16 15 hint50 hint56),
    (19, .leaf 1 1 hint50 hint55) ]

private def fork32 : Tree := .node 40 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (48, 0), (0, 0), (48, 0), (0, 0), (48, 0), (0, 0), (48, 0), (0, 0), (16, 0), (0, 0), (16, 0), (0, 0), (16, 0), (0, 180), (16, 0), (0, 180), (64, 0), (0, 180), (64, 0), (0, 180), (64, 0), (0, 180), (64, 0), (0, 180), (32, 0), (0, 180), (32, 0), (0, 180), (32, 0), (0, 180), (32, 0), (0, 180)]
  [ (0, .leaf 1 1 hint50 hint36),
    (1, .leaf 1 1 hint50 hint36),
    (2, .leaf 1 1 hint54 hint36),
    (3, .leaf 1 1 hint50 hint62),
    (4, .leaf 1 1 hint50 hint36),
    (5, .leaf 1 1 hint50 hint63),
    (6, .leaf 1 1 hint58 hint36),
    (7, .leaf 1 1 hint50 hint62),
    (9, .leaf 1 1 hint50 hint63),
    (11, .leaf 1 1 hint50 hint36),
    (13, .leaf 1 1 hint50 hint63),
    (15, .leaf 1 1 hint50 hint62),
    (17, .leaf 1 1 hint50 hint63),
    (19, .leaf 1 1 hint50 hint62) ]

private def fork33 : Tree := .node 12 [(0, 0), (0, 0), (0, 0), (0, 0), (16, 0), (0, 0), (16, 0), (0, 90), (32, 0), (0, 90), (32, 0), (0, 90)]
  [ (0, .leaf 1 1 hint50 hint34),
    (1, .leaf 1 1 hint50 hint34),
    (2, fork29),
    (3, fork31),
    (5, fork32) ]

private def fork34 : Tree := .node 40 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (48, 0), (0, 0), (48, 0), (0, 90), (48, 0), (0, 90), (48, 0), (0, 90), (96, 0), (0, 90), (96, 0), (0, 90), (96, 0), (0, 180), (96, 0), (0, 180), (144, 0), (0, 180), (144, 0), (0, 180), (144, 0), (0, 180), (144, 0), (0, 270), (192, 0), (0, 270), (192, 0), (0, 270), (192, 0), (0, 270), (192, 0), (0, 270)]
  [ (0, .leaf 1 1 hint9 hint34),
    (1, .leaf 1 1 hint9 hint34),
    (2, .leaf 1 1 hint51 hint34),
    (3, .leaf 1 1 hint9 hint52),
    (4, .leaf 1 1 hint9 hint34),
    (5, .leaf 1 1 hint9 hint52),
    (6, .leaf 1 1 hint53 hint34),
    (7, .leaf 1 1 hint9 hint52),
    (9, .leaf 1 1 hint9 hint52) ]

private def fork35 : Tree := .node 40 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (48, 0), (0, 0), (48, 0), (0, 0), (48, 0), (0, 0), (48, 0), (0, 0), (16, 0), (0, 0), (16, 0), (0, 0), (16, 0), (0, 180), (16, 0), (0, 180), (64, 0), (0, 180), (64, 0), (0, 180), (64, 0), (0, 180), (64, 0), (0, 180), (32, 0), (0, 180), (32, 0), (0, 180), (32, 0), (0, 180), (32, 0), (0, 180)]
  [ (0, .leaf 1 1 hint50 hint36),
    (1, .leaf 1 1 hint50 hint36),
    (2, .leaf 1 1 hint54 hint36),
    (3, .leaf 1 1 hint50 hint63),
    (4, .leaf 1 1 hint50 hint36),
    (5, .leaf 1 1 hint50 hint62),
    (6, .leaf 1 1 hint58 hint36),
    (7, .leaf 1 1 hint50 hint63),
    (9, .leaf 1 1 hint50 hint62),
    (11, .leaf 1 1 hint50 hint36),
    (13, .leaf 1 1 hint50 hint62),
    (15, .leaf 1 1 hint50 hint63),
    (17, .leaf 1 1 hint50 hint62),
    (19, .leaf 1 1 hint50 hint63) ]

private def fork36 : Tree := .node 30 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (160, 0), (0, 0), (160, 0), (0, 0), (160, 0), (0, 0), (160, 0), (0, 0), (160, 0), (0, 0), (80, 0), (0, 0), (80, 0), (0, 0), (80, 0), (0, 0), (80, 0), (0, 0), (80, 0), (0, 0)]
  [ (0, .leaf 1 1 hint57 hint35),
    (1, .leaf 1 1 hint58 hint35),
    (2, .leaf 1 1 hint57 hint35),
    (3, .leaf 1 1 hint58 hint60),
    (4, .leaf 1 1 hint57 hint35),
    (5, .leaf 1 1 hint58 hint59),
    (6, .leaf 1 1 hint61 hint35),
    (7, .leaf 1 1 hint58 hint35),
    (8, .leaf 1 1 hint57 hint35),
    (9, .leaf 1 1 hint58 hint60),
    (11, .leaf 1 1 hint58 hint35),
    (13, .leaf 1 1 hint58 hint35),
    (15, .leaf 1 1 hint58 hint60),
    (17, .leaf 1 1 hint58 hint59),
    (19, .leaf 1 1 hint58 hint35),
    (21, .leaf 1 1 hint58 hint35),
    (23, .leaf 1 1 hint58 hint59),
    (25, .leaf 1 1 hint58 hint35),
    (27, .leaf 1 1 hint58 hint60),
    (29, .leaf 1 1 hint58 hint59) ]

private def fork37 : Tree := .node 40 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (48, 0), (0, 0), (48, 0), (0, 0), (48, 0), (0, 0), (48, 0), (0, 0), (16, 0), (0, 0), (16, 0), (0, 0), (16, 0), (0, 180), (16, 0), (0, 180), (64, 0), (0, 180), (64, 0), (0, 180), (64, 0), (0, 180), (64, 0), (0, 180), (32, 0), (0, 180), (32, 0), (0, 180), (32, 0), (0, 180), (32, 0), (0, 180)]
  [ (0, .leaf 1 1 hint50 hint35),
    (1, .leaf 1 1 hint50 hint35),
    (2, .leaf 1 1 hint54 hint35),
    (3, .leaf 16 15 hint50 hint56),
    (4, .leaf 1 1 hint50 hint35),
    (5, .leaf 1 1 hint50 hint55),
    (6, fork36),
    (7, .leaf 16 15 hint50 hint56),
    (9, .leaf 1 1 hint50 hint55),
    (11, .leaf 1 1 hint50 hint35),
    (13, .leaf 1 1 hint50 hint55),
    (15, .leaf 16 15 hint50 hint56),
    (17, .leaf 1 1 hint50 hint55),
    (19, .leaf 16 15 hint50 hint56) ]

private def fork38 : Tree := .node 12 [(0, 0), (0, 0), (0, 0), (0, 0), (16, 0), (0, 0), (16, 0), (0, 90), (32, 0), (0, 90), (32, 0), (0, 90)]
  [ (0, .leaf 1 1 hint50 hint34),
    (1, .leaf 1 1 hint50 hint34),
    (2, fork34),
    (3, fork35),
    (5, fork37) ]

private def fork39 : Tree := .node 18 [(0, 0), (0, 0), (128, 0), (0, 0), (112, 0), (0, 0), (96, 0), (0, 60), (80, 0), (0, 60), (64, 0), (0, 60), (48, 0), (0, 30), (32, 0), (0, 30), (16, 0), (0, 30)]
  [ (0, fork27),
    (1, fork28),
    (3, fork33),
    (5, fork38) ]

private def fork40 : Tree := .node 16 [(0, 0), (0, 0), (0, 0), (0, 210), (4, 0), (0, 180), (4, 0), (0, 150), (8, 0), (0, 120), (8, 0), (0, 90), (12, 0), (0, 60), (12, 0), (0, 30)]
  [ (0, fork21),
    (1, fork24),
    (2, fork39) ]

private def fork41 : Tree := .node 10 [(0, 0), (0, 0), (12, 0), (0, 12), (4, 0), (0, 24), (16, 0), (0, 6), (8, 0), (0, 18)]
  [ (0, fork18),
    (1, fork40) ]

private def fork42 : Tree := .node 6 [(0, 0), (0, 0), (8, 0), (0, 2), (4, 0), (0, 4)]
  [ (0, fork3),
    (1, fork41) ]

private def fork43 : Tree := .node 4 [(0, 0), (1, 1), (2, 2), (3, 3)]
  [ (0, fork42) ]

private theorem tree_ok : verify 10 [] fork43 = true := by decide +kernel

theorem no_11smooth_erdos273_covering (S : List (Nat × Nat))
    (hcov : IsCoveringSystem S)
    (h273 : ∀ p ∈ S, IsErdos273Modulus p.2)
    (hsm : ∀ p ∈ S, IsElevenSmooth p.2) : False := by
  exact verify_sound 10 [] fork43 tree_ok
    ⟨S,hcov,fun p hp => ⟨h273 p hp,hsm p hp⟩,fun _ h => nomatch h⟩

end Erdos273ElevenSmooth
