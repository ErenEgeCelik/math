/-!
# Erdős #7 (Odd Covering System) — Covering Density Obstruction

Self-contained, zero-Mathlib Lean 4 formalization of the fundamental covering-system
reciprocal-sum obstruction and its application to the odd divisor pool of `315`.

## Main Theorems (`namespace Erdos7`)
1. `countCovered_single_le`: A single congruence `(a, m)` with `0 < m` and `m ∣ M`
   covers at most `M / m` residues in `{0, ..., M - 1}`.
2. `countCovered_union_le`: Union bound over any valid list of congruences:
   `countCovered cs M ≤ sumCap cs M`.
3. `covering_reciprocal_obstruction`: If `countCovered cs M = M`, then
   `M ≤ sumCap cs M` (exact integer form of `∑ 1 / m_i ≥ 1`).
4. `pool_315_impossible`: The 11 odd divisors `> 1` of `315` have `sumCap = 309 < 315`,
   so no choice of residues `(a1, ..., a11)` can cover all of `Nat`.
-/

namespace Erdos7

abbrev Cong := Nat × Nat

def hits (c : Cong) (x : Nat) : Bool :=
  decide (x % c.2 = c.1 % c.2)

def coveredBy : List Cong → Nat → Bool
  | [], _ => false
  | c :: cs, x => hits c x || coveredBy cs x

def countPred (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countPred p n + if p n then 1 else 0

def countCovered (cs : List Cong) (N : Nat) : Nat :=
  countPred (coveredBy cs) N

def sumCap : List Cong → Nat → Nat
  | [], _ => 0
  | c :: cs, M => M / c.2 + sumCap cs M

def ValidFor (M : Nat) : List Cong → Prop
  | [] => True
  | c :: cs => 0 < c.2 ∧ c.2 ∣ M ∧ ValidFor M cs

def pool315 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) : List Cong :=
  [(a1, 3), (a2, 5), (a3, 7), (a4, 9), (a5, 15), (a6, 21),
   (a7, 35), (a8, 45), (a9, 63), (a10, 105), (a11, 315)]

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

private theorem countPred_eq_const (r d : Nat) :
    countPred (fun i => decide (i = r)) d = if r < d then 1 else 0 := by
  induction d with
  | zero => simp [countPred]
  | succ d ih =>
    simp only [countPred, ih, decide_eq_true_eq]
    split <;> split <;> split <;> omega

private theorem hits_block_eq (a m q i : Nat) (hi : i < m) :
    hits (a, m) (m * q + i) = decide (i = a % m) := by
  simp only [hits]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

private theorem countPred_hits_mul_le (a m q : Nat) :
    countPred (hits (a, m)) (m * q) ≤ q := by
  induction q with
  | zero => simp [countPred]
  | succ q ih =>
    rw [Nat.mul_succ, countPred_add]
    have hblock : countPred (fun i => hits (a, m) (m * q + i)) m =
        countPred (fun i => decide (i = a % m)) m :=
      countPred_ext _ _ m (fun i hi => hits_block_eq a m q i hi)
    rw [hblock, countPred_eq_const]
    split <;> omega

private theorem countPred_or_le (p q : Nat → Bool) (N : Nat) :
    countPred (fun x => p x || q x) N ≤ countPred p N + countPred q N := by
  induction N with
  | zero => simp [countPred]
  | succ n ih =>
    simp only [countPred]
    by_cases h1 : p n = true <;> by_cases h2 : q n = true <;> simp [h1, h2] <;> omega

private theorem countPred_false (N : Nat) :
    countPred (fun _ => false) N = 0 := by
  induction N with
  | zero => rfl
  | succ n ih => simp [countPred, ih]

private theorem countPred_true_eq (p : Nat → Bool) (N : Nat)
    (h : ∀ x, x < N → p x = true) :
    countPred p N = N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [countPred]
    have h1 : countPred p n = n := ih (fun x hx => h x (Nat.lt_succ_of_lt hx))
    have h2 : p n = true := h n (Nat.lt_succ_self n)
    rw [h1, h2]
    simp

theorem countCovered_single_le (a m M : Nat) (hm : 0 < m) (hdvd : m ∣ M) :
    countCovered [(a, m)] M ≤ M / m := by
  cases hdvd with
  | intro q hq =>
    subst hq
    rw [Nat.mul_div_cancel_left q hm]
    have heq : countCovered [(a, m)] (m * q) = countPred (hits (a, m)) (m * q) := by
      apply countPred_ext
      intro x _
      simp [coveredBy]
    rw [heq]
    exact countPred_hits_mul_le a m q

theorem countCovered_union_le (cs : List Cong) (M : Nat) (hvalid : ValidFor M cs) :
    countCovered cs M ≤ sumCap cs M := by
  induction cs with
  | nil =>
    have h0 : countCovered [] M = 0 := by
      have heq : countCovered [] M = countPred (fun _ => false) M :=
        countPred_ext _ _ M (fun _ _ => rfl)
      rw [heq]
      exact countPred_false M
    simp [sumCap, h0]
  | cons c rest ih =>
    cases hvalid with
    | intro hm hrest =>
      cases hrest with
      | intro hdvd hvalid_rest =>
        have h0 : countCovered (c :: rest) M =
            countPred (fun x => hits c x || coveredBy rest x) M :=
          countPred_ext _ _ M (fun _ _ => rfl)
        have h1 : countPred (fun x => hits c x || coveredBy rest x) M ≤
            countPred (hits c) M + countCovered rest M :=
          countPred_or_le (hits c) (coveredBy rest) M
        have h2 : countPred (hits c) M ≤ M / c.2 := by
          have heq : countCovered [(c.1, c.2)] M = countPred (hits c) M := by
            apply countPred_ext
            intro x _
            simp [coveredBy, hits]
          rw [← heq]
          exact countCovered_single_le c.1 c.2 M hm hdvd
        have h3 : countCovered rest M ≤ sumCap rest M := ih hvalid_rest
        simp only [sumCap]
        omega

theorem covering_reciprocal_obstruction (cs : List Cong) (M : Nat)
    (hvalid : ValidFor M cs) (hcov : countCovered cs M = M) :
    M ≤ sumCap cs M := by
  have h := countCovered_union_le cs M hvalid
  omega

private theorem pool315_valid (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) :
    ValidFor 315 (pool315 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) :=
  ⟨Nat.zero_lt_succ _, ⟨105, rfl⟩,
   Nat.zero_lt_succ _, ⟨63, rfl⟩,
   Nat.zero_lt_succ _, ⟨45, rfl⟩,
   Nat.zero_lt_succ _, ⟨35, rfl⟩,
   Nat.zero_lt_succ _, ⟨21, rfl⟩,
   Nat.zero_lt_succ _, ⟨15, rfl⟩,
   Nat.zero_lt_succ _, ⟨9, rfl⟩,
   Nat.zero_lt_succ _, ⟨7, rfl⟩,
   Nat.zero_lt_succ _, ⟨5, rfl⟩,
   Nat.zero_lt_succ _, ⟨3, rfl⟩,
   Nat.zero_lt_succ _, ⟨1, rfl⟩,
   trivial⟩

theorem pool_315_impossible (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Nat) :
    ¬ (∀ x : Nat, coveredBy (pool315 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) x = true) := by
  intro hall
  have hcov : countCovered (pool315 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) 315 = 315 :=
    countPred_true_eq _ 315 (fun x _ => hall x)
  have hobs : 315 ≤ sumCap (pool315 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) 315 :=
    covering_reciprocal_obstruction _ 315 (pool315_valid a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) hcov
  have hcap : sumCap (pool315 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) 315 = 309 := by
    simp [pool315, sumCap]
  omega

end Erdos7
