import Std

namespace EcD189

def betaW : List Nat → Nat
  | [] => 0
  | e :: w => e + betaW w

def rW : List Nat → Nat
  | [] => 0
  | e :: w => 3 ^ w.length + 2 ^ e * rW w

def OddN (x : Nat) := x % 2 = 1

def A (a : Nat) := 2 ^ (a - 1) - 1

def E (a ap p d k n : Nat) (w : List Nat) :=
  3 ^ n * (p * A a + d * 3 ^ k) = d * 2 ^ (ap - 1) * (2 ^ betaW w + rW w)

def HasD1Exit (a p k : Nat) : Prop :=
  ∃ ap n : Nat, ∃ w : List Nat,
    2 ≤ ap ∧ (∀ e ∈ w, 0 < e) ∧ w.length = k + n ∧
    ap + betaW w = a + n + k ∧ E a ap p 1 k n w

private def S (w : List Nat) : Nat := 2 ^ betaW w + rW w

private theorem S_cons (e : Nat) (w : List Nat) :
    S (e :: w) = 3 ^ w.length + 2 ^ e * S w := by
  simp [S, betaW, rW, Nat.pow_add, Nat.mul_add, Nat.add_left_comm]

private theorem odd_pos {x : Nat} (hx : OddN x) : 0 < x := by
  unfold OddN at hx
  omega

private theorem S_odd {w : List Nat} (hw : ∀ e ∈ w, 0 < e) : OddN (S w) := by
  cases w with
  | nil => rfl
  | cons e w =>
    have he := hw e (by simp)
    obtain ⟨i, rfl⟩ : ∃ i, e = i + 1 := ⟨e - 1, by omega⟩
    rw [S_cons, OddN, Nat.add_mod, Nat.mul_mod, Nat.pow_succ]
    simp [Nat.pow_mod]

private theorem S_lower {w : List Nat} (hw : ∀ e ∈ w, 0 < e) :
    3 ^ w.length ≤ S w := by
  induction w with
  | nil => decide
  | cons e w ih =>
    have hpow : 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) (hw e (by simp))
    have hrest := ih (fun f hf => hw f (by simp [hf]))
    have hmul := Nat.mul_le_mul hpow hrest
    rw [S_cons, List.length_cons, Nat.pow_succ]
    omega

private theorem beta_ge {w : List Nat} (hw : ∀ e ∈ w, 0 < e) :
    w.length ≤ betaW w := by
  induction w with
  | nil => decide
  | cons e w ih =>
    have he := hw e (by simp)
    have ht := ih (fun f hf => hw f (by simp [hf]))
    simp only [List.length_cons, betaW]
    omega

private theorem sizeBoundD1 {a ap p k n : Nat} {w : List Nat}
    (hap : 2 ≤ ap) (hw : ∀ e ∈ w, 0 < e) (hlen : w.length = k + n)
    (he : E a ap p 1 k n w) : 3 ^ k ≤ p * A a := by
  have hlo := S_lower hw
  rw [hlen, Nat.pow_add] at hlo
  have hpow : 2 ≤ 2 ^ (ap - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ ap - 1 by omega)
  have h := Nat.mul_le_mul hpow hlo
  have he' : 3 ^ n * (p * A a + 3 ^ k) = 2 ^ (ap - 1) * S w := by
    simpa [E, S] using he
  rw [← he'] at h
  have h' : 3 ^ n * (2 * 3 ^ k) ≤ 3 ^ n * (p * A a + 3 ^ k) := by
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h
  have := (Nat.mul_le_mul_left_iff (Nat.pow_pos (by decide : 0 < 3))).mp h'
  omega

private theorem ratio_barrier (c base k : Nat)
    (hbase : c * 2 ^ base ≤ 3 ^ base) (hk : base ≤ k) :
    c * 2 ^ k ≤ 3 ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc]
  exact Nat.mul_le_mul hbase (Nat.pow_le_pow_left (by decide) j)

private theorem kBound {a p k limit : Nat}
    (hbar : A a * 2 ^ (limit + 1) ≤ 3 ^ (limit + 1))
    (hp : 0 < p) (hc : p < 2 ^ k) (he : HasD1Exit a p k) :
    1 ≤ k ∧ k ≤ limit := by
  constructor
  · cases k with
    | zero => change p < 1 at hc; omega
    | succ k => omega
  · obtain ⟨ap, n, w, hap, hw, hlen, _, hE⟩ := he
    have hsize := sizeBoundD1 hap hw hlen hE
    have ha : 0 < A a := by
      by_cases h : 0 < A a
      · exact h
      · have hz : A a = 0 := by omega
        have hpos : 0 < 3 ^ k := Nat.pow_pos (by decide)
        rw [hz, Nat.mul_zero] at hsize
        omega
    have hlt := Nat.mul_lt_mul_of_pos_right hc ha
    by_cases hh : k ≤ limit
    · exact hh
    · have h := ratio_barrier (A a) (limit + 1) k hbar (by omega)
      rw [Nat.mul_comm (A a)] at h
      omega

theorem d1_k_bound_8 {p k : Nat}
    (hp : 0 < p) (ho : OddN p) (hc : p < 2 ^ k) (he : HasD1Exit 8 p k) :
    1 ≤ k ∧ k ≤ 11 := by
  clear ho
  exact kBound (by decide) hp hc he

theorem d1_k_bound_9 {p k : Nat}
    (hp : 0 < p) (ho : OddN p) (hc : p < 2 ^ k) (he : HasD1Exit 9 p k) :
    1 ≤ k ∧ k ≤ 13 := by
  clear ho
  exact kBound (by decide) hp hc he

-- Odd factors of a power of three cannot absorb any power of two.
private theorem unscale {n e c s : Nat} (hs : OddN s)
    (h : 3 ^ n * c = 2 ^ e * s) :
    ∃ x, c = 2 ^ e * x ∧ 3 ^ n * x = s ∧ OddN x := by
  have hcop : Nat.Coprime (2 ^ e) (3 ^ n) :=
    (show Nat.Coprime 2 3 by decide).pow e n
  have hd : 2 ^ e ∣ 3 ^ n * c := ⟨s, h⟩
  obtain ⟨x, rfl⟩ := hcop.dvd_of_dvd_mul_left hd
  have h' : 2 ^ e * (3 ^ n * x) = 2 ^ e * s := by
    simpa [Nat.mul_left_comm] using h
  have hx := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) h'
  refine ⟨x, rfl, hx, ?_⟩
  rw [← hx, OddN, Nat.mul_mod, Nat.pow_mod] at hs
  simpa [OddN] using hs

-- Each step stores its exponent minus one, so the indices add exactly the excess.
private inductive Tail : Nat → Nat → Prop where
  | stop : Tail 1 0
  | next {x y e b : Nat} (hy : OddN y) (h : 3 * x = 1 + 2 ^ (e + 1) * y)
      (rest : Tail y b) : Tail x (e + b)

private def Trace : Nat → Nat → Nat → Prop
  | 0, x, b => Tail x b
  | k + 1, x, b =>
    ∃ e y t, b = e + t ∧ OddN y ∧ x = 3 ^ k + 2 ^ (e + 1) * y ∧ Trace k y t

private theorem excess_cons {w : List Nat} {b e : Nat}
    (hw : ∀ f ∈ w, 0 < f) (h : betaW ((e + 1) :: w) = ((e + 1) :: w).length + b) :
    b = e + (betaW w - w.length) := by
  have := beta_ge hw
  simp only [betaW, List.length_cons] at h
  omega

private theorem tail_of_word {w : List Nat} {x b : Nat}
    (hw : ∀ e ∈ w, 0 < e) (hb : betaW w = w.length + b)
    (h : 3 ^ w.length * x = S w) : Tail x b := by
  induction w generalizing x b with
  | nil =>
    have hx : x = 1 := by simpa [S, betaW, rW] using h
    have hb' : b = 0 := by simpa [betaW] using hb.symm
    subst x
    subst b
    exact .stop
  | cons f w ih =>
    have hf := hw f (by simp)
    have ht : ∀ e ∈ w, 0 < e := fun e he => hw e (by simp [he])
    obtain ⟨e, rfl⟩ : ∃ e, f = e + 1 := ⟨f - 1, by omega⟩
    let t := betaW w - w.length
    have hb' : b = e + t := excess_cons ht hb
    have ht' : betaW w = w.length + t := Nat.add_sub_of_le (beta_ge ht) |>.symm
    rw [S_cons, List.length_cons, Nat.pow_succ, Nat.mul_assoc] at h
    have hd : 3 ^ w.length * (3 * x - 1) = 2 ^ (e + 1) * S w := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, h]
      omega
    obtain ⟨y, hy, heq, ho⟩ := unscale (S_odd ht) hd
    have hpos : 0 < 2 ^ (e + 1) * y := Nat.mul_pos (Nat.pow_pos (by decide)) (odd_pos ho)
    rw [hb']
    exact .next ho (by omega) (ih ht ht' heq)

private theorem trace_of_word {k n x b : Nat} {w : List Nat}
    (hw : ∀ e ∈ w, 0 < e) (hlen : w.length = k + n)
    (hb : betaW w = w.length + b) (h : 3 ^ n * x = S w) :
    Trace k x b := by
  induction k generalizing x b w with
  | zero =>
    simp only [Nat.zero_add] at hlen
    rw [← hlen] at h
    exact tail_of_word hw hb h
  | succ k ih =>
    cases w with
    | nil => simp only [List.length_nil] at hlen; omega
    | cons f w =>
      have hf := hw f (by simp)
      have ht : ∀ e ∈ w, 0 < e := fun e he => hw e (by simp [he])
      obtain ⟨e, rfl⟩ : ∃ e, f = e + 1 := ⟨f - 1, by omega⟩
      have hl : w.length = k + n := by simp only [List.length_cons] at hlen; omega
      let t := betaW w - w.length
      have hb' : b = e + t := excess_cons ht hb
      have ht' : betaW w = w.length + t := Nat.add_sub_of_le (beta_ge ht) |>.symm
      rw [S_cons, hl, Nat.add_comm k n, Nat.pow_add] at h
      have hd : 3 ^ n * (x - 3 ^ k) = 2 ^ (e + 1) * S w := by
        rw [Nat.mul_sub_left_distrib, h]
        omega
      obtain ⟨y, hy, heq, ho⟩ := unscale (S_odd ht) hd
      have hpos : 0 < 2 ^ (e + 1) * y := Nat.mul_pos (Nat.pow_pos (by decide)) (odd_pos ho)
      exact ⟨e, y, t, hb', ho, by omega, ih ht hl ht' heq⟩

private theorem tail_word {x b : Nat} (h : Tail x b) :
    ∃ w : List Nat, (∀ e ∈ w, 0 < e) ∧ betaW w = w.length + b ∧
      3 ^ w.length * x = S w := by
  induction h with
  | stop => exact ⟨[], by simp, rfl, rfl⟩
  | @next x y e b _ h _ ih =>
    obtain ⟨w, hw, hb, hs⟩ := ih
    refine ⟨(e + 1) :: w, ?_, ?_, ?_⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · omega
      · exact hw f hf
    · simp only [betaW, List.length_cons, hb]; omega
    · rw [List.length_cons, Nat.pow_succ, Nat.mul_assoc, h, S_cons,
        Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (3 ^ w.length), hs]

private theorem trace_word {k x b : Nat} (h : Trace k x b) :
    ∃ n : Nat, ∃ w : List Nat, (∀ e ∈ w, 0 < e) ∧ w.length = k + n ∧
      betaW w = w.length + b ∧ 3 ^ n * x = S w := by
  induction k generalizing x b with
  | zero =>
    obtain ⟨w, hw, hb, hs⟩ := tail_word h
    exact ⟨w.length, w, hw, by simp, hb, hs⟩
  | succ k ih =>
    obtain ⟨e, y, t, rfl, _, hx, ht⟩ := h
    obtain ⟨n, w, hw, hl, hb, hs⟩ := ih ht
    refine ⟨n, (e + 1) :: w, ?_, ?_, ?_, ?_⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · omega
      · exact hw f hf
    · simp only [List.length_cons, hl]; omega
    · simp only [betaW, List.length_cons, hb]; omega
    · rw [hx, S_cons, hl, Nat.pow_add 3 k n, Nat.mul_add,
        Nat.mul_comm (3 ^ n) (3 ^ k), Nat.mul_left_comm (3 ^ n), hs]

private theorem trace_iff_word {k x b : Nat} :
    Trace k x b ↔
      ∃ n : Nat, ∃ w : List Nat, (∀ e ∈ w, 0 < e) ∧ w.length = k + n ∧
        betaW w = w.length + b ∧ 3 ^ n * x = S w := by
  exact ⟨trace_word, fun ⟨_, _, hw, hl, hb, hs⟩ => trace_of_word hw hl hb hs⟩

private theorem exit_trace {a ap p k n : Nat} {w : List Nat}
    (hw : ∀ e ∈ w, 0 < e) (hlen : w.length = k + n) (h : E a ap p 1 k n w) :
    ∃ x, p * A a + 3 ^ k = 2 ^ (ap - 1) * x ∧ OddN x ∧
      Trace k x (betaW w - w.length) := by
  have eq : 3 ^ n * (p * A a + 3 ^ k) = 2 ^ (ap - 1) * S w := by
    simpa [E, S] using h
  obtain ⟨x, hx, hs, ho⟩ := unscale (S_odd hw) eq
  exact ⟨x, hx, ho,
    trace_iff_word.mpr ⟨n, w, hw, hlen, (Nat.add_sub_of_le (beta_ge hw)).symm, hs⟩⟩

-- Structural fuel keeps closed evaluations reducible by the kernel.
private def splitFuel : Nat → Nat → Nat × Nat
  | 0, x => (0, x)
  | fuel + 1, x =>
    if x % 2 = 1 then (0, x)
    else
      let (e, y) := splitFuel fuel (x / 2)
      (e + 1, y)

private def split (x : Nat) : Nat × Nat := splitFuel x x

private theorem splitFuel_exact {e fuel y : Nat} (he : e ≤ fuel) (hy : OddN y) :
    splitFuel fuel (2 ^ e * y) = (e, y) := by
  induction e generalizing fuel with
  | zero =>
    cases fuel <;> simp [splitFuel, OddN] at hy ⊢
    exact hy
  | succ e ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hstep : 2 ^ (e + 1) * y = 2 * (2 ^ e * y) := by
        rw [Nat.pow_succ]
        ac_rfl
      rw [hstep, splitFuel]
      simp [ih (by omega : e ≤ fuel)]

private theorem split_exact {e y : Nat} (hy : OddN y) : split (2 ^ e * y) = (e, y) := by
  have hpow : e ≤ 2 ^ e := Nat.le_of_lt (Nat.lt_two_pow_self (n := e))
  have hmul : 2 ^ e ≤ 2 ^ e * y := by
    simpa using Nat.mul_le_mul_left (2 ^ e) (show 1 ≤ y from odd_pos hy)
  exact splitFuel_exact (Nat.le_trans hpow hmul) hy

private def stripPrefix : Nat → Nat → Option (Nat × Nat)
  | 0, x => some (0, x)
  | k + 1, x =>
    if x ≤ 3 ^ k then none
    else
      match split (x - 3 ^ k) with
      | (0, _) => none
      | (e + 1, y) => (stripPrefix k y).map (fun (t, z) => (e + t, z))

private theorem prefix_of_trace {k x b : Nat} (h : Trace k x b) :
    ∃ t y, stripPrefix k x = some (t, y) ∧ ∃ u, Tail y u ∧ b = t + u := by
  induction k generalizing x b with
  | zero => exact ⟨0, x, rfl, b, h, by simp⟩
  | succ k ih =>
    obtain ⟨e, y, t, rfl, ho, hx, ht⟩ := h
    obtain ⟨spent, z, hs, u, hu, htu⟩ := ih ht
    have hpos : 0 < 2 ^ (e + 1) * y := Nat.mul_pos (Nat.pow_pos (by decide)) (odd_pos ho)
    have hlt : ¬ x ≤ 3 ^ k := by omega
    have hsub : x - 3 ^ k = 2 ^ (e + 1) * y := by omega
    refine ⟨e + spent, z, ?_, u, hu, by omega⟩
    simp [stripPrefix, hlt, hsub, split_exact ho, hs]

private theorem tail_bound {x b : Nat} (h : Tail x b) : x ≤ 2 ^ b := by
  induction h with
  | stop => decide
  | @next x y e b hy hx _ ih =>
    have hp : 0 < 2 ^ e * y := Nat.mul_pos (Nat.pow_pos (by decide)) (odd_pos hy)
    have hmul := Nat.mul_le_mul_left (2 ^ e) ih
    rw [Nat.pow_add]
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc] at hx
    omega

private theorem tail_at_one {b : Nat} (h : Tail 1 b) : b = 0 := by
  suffices ∀ {x b : Nat}, Tail x b → x = 1 → b = 0 from this h rfl
  intro x b h
  induction h with
  | stop => simp
  | @next x y e b hy hx _ ih =>
    intro h1
    subst x
    have heq : 2 = 2 ^ (e + 1) * y := by omega
    have hsplit := split_exact (e := e + 1) hy
    rw [← heq] at hsplit
    have hs : split 2 = (1, 1) := rfl
    rw [hs] at hsplit
    have he : e = 0 := by have := congrArg Prod.fst hsplit; simp at this; omega
    have hy' : y = 1 := (congrArg Prod.snd hsplit).symm
    simp [he, ih hy']

private def tailCheck : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, x, b =>
    if x = 1 then b == 0
    else if x > 2 ^ b then false
    else
      match split (3 * x - 1) with
      | (0, _) => false
      | (e + 1, y) => e ≤ b && tailCheck fuel y (b - e)

-- Above 1, spending no excess strictly increases x. Spending excess
-- separates the two budget levels, so the same measure decreases either way.
private theorem tail_measure {x y e b : Nat} (hx : 1 < x) (hy : OddN y)
    (hs : 3 * x = 1 + 2 ^ (e + 1) * y)
    (hbound : x ≤ 2 ^ (e + b)) :
    2 ^ (b + 1) - y < 2 ^ (e + b + 1) - x := by
  cases e with
  | zero =>
    simp only [Nat.zero_add] at hbound ⊢
    rw [Nat.pow_succ]
    simp at hs
    omega
  | succ e =>
    have hb : b + 1 ≤ e + 1 + b := by omega
    have hm : 2 ^ (b + 1) ≤ 2 ^ (e + 1 + b) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hb
    have hy' := odd_pos hy
    rw [Nat.pow_succ 2 (e + 1 + b)]
    omega

private theorem tailCheck_complete {x b fuel : Nat} (h : Tail x b)
    (hf : 2 ^ (b + 1) - x < fuel) : tailCheck fuel x b = true := by
  induction h generalizing fuel with
  | stop =>
    cases fuel with
    | zero => omega
    | succ fuel => rfl
  | @next x y e b hy hx ht ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      by_cases h1 : x = 1
      · subst x
        have hb : e + b = 0 := tail_at_one (.next hy hx ht)
        simp [tailCheck, hb]
      · have hpos : x > 1 := by omega
        have hbound := tail_bound (.next hy hx ht)
        have hlt := tail_measure hpos hy hx hbound
        have hf' : 2 ^ (b + 1) - y < fuel := by omega
        have hsub : 3 * x - 1 = 2 ^ (e + 1) * y := by omega
        simp [tailCheck, h1, Nat.not_lt.mpr hbound, hsub, split_exact hy, ih hf']

private def exitCheck (a p k : Nat) : Bool :=
  let (v, x) := split (p * A a + 3 ^ k)
  if 2 ≤ v + 1 ∧ v + 1 ≤ a then
    match stripPrefix k x with
    | none => false
    | some (t, y) =>
      let b := a - (v + 1) - t
      t ≤ a - (v + 1) && tailCheck (2 ^ (b + 1)) y b
  else false

private theorem exitCheck_complete {a p k : Nat} (h : HasD1Exit a p k) :
    exitCheck a p k = true := by
  obtain ⟨ap, n, w, hap, hw, hlen, hlag, he⟩ := h
  obtain ⟨x, hx, ho, ht⟩ := exit_trace hw hlen he
  obtain ⟨t, y, hs, u, hu, hb⟩ := prefix_of_trace ht
  have hbeta := beta_ge hw
  have hap' : ap - 1 + 1 = ap := by omega
  have ha : 2 ≤ ap ∧ ap ≤ a := ⟨hap, by omega⟩
  have hb' : a - ap - t = u := by omega
  have ht' : t ≤ a - ap := by omega
  have hy : 0 < y := by
    cases hu with
    | stop => decide
    | next _ h _ => omega
  have hpow : 0 < 2 ^ (u + 1) := Nat.pow_pos (by decide)
  have hcheck := tailCheck_complete hu (fuel := 2 ^ (u + 1)) (by omega)
  unfold exitCheck
  rw [hx, split_exact ho]
  simp [hap', ha, hs, ht', hb', hcheck]

private def expected8 (p k : Nat) : Bool :=
  (p == 7 && k == 3) || (p == 31 && k == 5)

private def checkRow8 (i : Nat) : Bool :=
  (List.range (2 ^ i)).all fun j =>
    exitCheck 8 (2 * j + 1) (i + 1) == expected8 (2 * j + 1) (i + 1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem checkRows8 : (List.range 11).all checkRow8 = true := by decide

private theorem classified_of_check {p k : Nat} (hk : 1 ≤ k ∧ k ≤ 11)
    (ho : OddN p) (hc : p < 2 ^ k) (he : exitCheck 8 p k = true) :
    (p = 7 ∧ k = 3) ∨ (p = 31 ∧ k = 5) := by
  let i := k - 1
  let j := p / 2
  have hi : i + 1 = k := by omega
  have hj : 2 * j + 1 = p := by unfold j OddN at *; omega
  have hpow : 2 ^ k = 2 ^ i * 2 := by rw [← hi, Nat.pow_succ]
  have hrow := List.all_eq_true.mp checkRows8 i (List.mem_range.mpr (by omega))
  have hentry := List.all_eq_true.mp hrow j (List.mem_range.mpr (by omega))
  rw [hi, hj, he] at hentry
  simpa [expected8] using hentry.symm

theorem cheapD1At8Classification :
    ∀ p k : Nat, 0 < p → OddN p → p < 2 ^ k →
      (HasD1Exit 8 p k ↔ (p = 7 ∧ k = 3) ∨ (p = 31 ∧ k = 5)) := by
  intro p k hp ho hc
  constructor
  · intro he
    exact classified_of_check (d1_k_bound_8 hp ho hc he) ho hc (exitCheck_complete he)
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨3, 1, [2, 2, 2, 3], by decide, ?_, by decide, by decide, ?_⟩
      · simp [List.mem_cons]
      · unfold E
        decide
    · refine ⟨3, 1, [2, 1, 1, 1, 1, 5], by decide, ?_, by decide, by decide, ?_⟩
      · simp [List.mem_cons]
      · unfold E
        decide

private def trapStates : List Nat := [13, 19, 7, 5]

private theorem trap_closed :
    trapStates.all (fun x => trapStates.contains (split (3 * x - 1)).2) = true := by
  decide

private theorem no_tail_in_trap {x b : Nat} (h : Tail x b) : x ∉ trapStates := by
  induction h with
  | stop => simp [trapStates]
  | @next x y e _ hy hs _ ih =>
    intro hx
    have hsub : 3 * x - 1 = 2 ^ (e + 1) * y := by omega
    have hstep := List.all_eq_true.mp trap_closed x hx
    rw [hsub, split_exact hy] at hstep
    exact ih (List.contains_iff_mem.mp hstep)

theorem noExit9AnyLag_7_31 {ap p k n : Nat} {w : List Nat}
    (hpair : (p = 7 ∧ k = 3) ∨ (p = 31 ∧ k = 5))
    (hap : 2 ≤ ap) (hw : ∀ e ∈ w, 0 < e) (hlen : w.length = k + n) :
    ¬ E 9 ap p 1 k n w := by
  clear hap
  intro he
  obtain ⟨x, hx, ho, ht⟩ := exit_trace hw hlen he
  have hsplit : split (p * A 9 + 3 ^ k) = (ap - 1, x) := by
    rw [hx, split_exact ho]
  obtain ⟨t, y, hprefix, u, hu, _⟩ := prefix_of_trace ht
  have hend : y = 13 := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hs : split (7 * A 9 + 3 ^ 3) = (2, 453) := by decide
      have hstart : x = 453 := congrArg Prod.snd (hsplit.symm.trans hs)
      rw [hstart] at hprefix
      have hp : stripPrefix 3 453 = some (2, 13) := by decide
      exact congrArg Prod.snd (Option.some.inj (hprefix.symm.trans hp))
    · have hs : split (31 * A 9 + 3 ^ 5) = (2, 2037) := by decide
      have hstart : x = 2037 := congrArg Prod.snd (hsplit.symm.trans hs)
      rw [hstart] at hprefix
      have hp : stripPrefix 5 2037 = some (2, 13) := by decide
      exact congrArg Prod.snd (Option.some.inj (hprefix.symm.trans hp))
  exact no_tail_in_trap hu (by simp [hend, trapStates])

theorem noCheapD1Cover89 :
    ∀ p k : Nat, 0 < p → OddN p → p < 2 ^ k →
      HasD1Exit 8 p k → HasD1Exit 9 p k → False := by
  intro p k hp ho hc h8 h9
  have hpairs := (cheapD1At8Classification p k hp ho hc).mp h8
  obtain ⟨ap, n, w, hap, hw, hlen, _, he⟩ := h9
  exact noExit9AnyLag_7_31 hpairs hap hw hlen he

end EcD189
