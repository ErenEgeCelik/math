/- Standalone Lean 4.37.1 formalization for Open Crack B:
   Growing Trains Z/pZ Schreier graph, multi-state mod-p obstructions,
   constant-slope lower bound, new 2-state mod-19 cover (47/76),
   arbitrary mod-19 finite-prefix survival, and bounded-score no-merge theorem. -/
import Std

namespace GtSchreier

/-! ## 0. Pure Std helpers (iter, extGcd, nodup pigeonhole) -/

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iter f k x)

private theorem iter_add {α : Type} (f : α → α) (m n : Nat) (x : α) :
    iter f (m + n) x = iter f m (iter f n x) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [iter, ih]

private theorem iter_comm {α : Type} (f : α → α) (k : Nat) (x : α) :
    iter f k (f x) = f (iter f k x) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iter, ih]

/-- Pure Euclidean extended GCD returning `(u, v)` with `(Nat.gcd a b : Int) = a * u + b * v`. -/
def extGcd (a b : Nat) : Int × Int :=
  if _h : b = 0 then
    (1, 0)
  else
    let (u, v) := extGcd b (a % b)
    (v, u - (a / b : Int) * v)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero _h)

private theorem extGcd_spec (a b : Nat) :
    ((Nat.gcd a b : Nat) : Int) = (a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2 := by
  unfold extGcd
  by_cases h : b = 0
  · subst h; simp
  · rw [dite_eq_right h]
    have ih := extGcd_spec b (a % b)
    have hrec : Nat.gcd a b = Nat.gcd b (a % b) := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    rw [hrec]
    simp only
    have hdiv : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by
      have := Nat.div_add_mod a b
      omega
    have hq : ((a / b : Nat) : Int) = (a : Int) / (b : Int) := rfl
    rw [ih]
    grind
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero h)

/-- Modular inverse of `a` mod `N` via `extGcd`. -/
def modInv (a N : Nat) : Nat :=
  (((extGcd a N).1 % (N : Int) + (N : Int)) % (N : Int)).toNat

private theorem modInv_mul {a N : Nat} (hN : 0 < N) (hcop : Nat.Coprime a N) :
    (a * modInv a N) % N = 1 % N := by
  have hbez := extGcd_spec a N
  have hg1 : Nat.gcd a N = 1 := hcop
  rw [hg1] at hbez
  have hnn : 0 ≤ ((extGcd a N).1 % (N : Int) + (N : Int)) % (N : Int) :=
    Int.emod_nonneg _ (by omega)
  have hcast : ((modInv a N : Nat) : Int) =
      ((extGcd a N).1 % (N : Int) + (N : Int)) % (N : Int) := by
    unfold modInv
    exact Int.toNat_of_nonneg hnn
  have hmod : ((a * modInv a N : Nat) : Int) % (N : Int) = (1 : Int) % (N : Int) := by
    rw [Int.natCast_mul, hcast, Int.mul_emod, Int.emod_emod, Int.add_emod, Int.emod_self,
        Int.add_zero, Int.emod_emod, Int.emod_emod, ← Int.mul_emod]
    have h2 : ((a : Int) * (extGcd a N).1) % (N : Int) =
        ((a : Int) * (extGcd a N).1 + (N : Int) * (extGcd a N).2) % (N : Int) := by
      rw [Int.add_emod, Int.mul_emod_right, Int.add_zero, Int.emod_emod]
    rw [h2, ← hbez]
    rfl
  exact Int.ofNat.inj (by simpa [Int.natCast_emod] using hmod)

private theorem nodup_length_le {α : Type} [DecidableEq α] {L M : List α}
    (hn : L.Nodup) (hsub : ∀ x ∈ L, x ∈ M) : L.length ≤ M.length := by
  induction L generalizing M with
  | nil => simp
  | cons a L ih =>
    have haM : a ∈ M := hsub a (by simp)
    have hna : a ∉ L := (List.nodup_cons.mp hn).1
    have hnL : L.Nodup := (List.nodup_cons.mp hn).2
    have hsub' : ∀ x ∈ L, x ∈ M.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hna (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
    have hlen := ih hnL hsub'
    have hlt : (M.erase a).length + 1 = M.length := by
      have := List.length_erase_of_mem haM
      have hpos : 0 < M.length := List.length_pos_of_mem haM
      omega
    simp only [List.length_cons]
    omega

private theorem nodup_map_inj {α β : Type} {f : α → β} {L : List α}
    (hn : L.Nodup) (hinj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.nodup_cons] at hn ⊢
    constructor
    · intro hmem
      obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
      have hab : b = a := hinj b (by simp [hb]) a (by simp) hfb
      exact hn.1 (hab ▸ hb)
    · exact ih hn.2 (fun x hx y hy h => hinj x (by simp [hx]) y (by simp [hy]) h)

private theorem fin_pigeonhole {n : Nat} (g : Nat → Fin n) :
    ∃ i j, i < j ∧ j ≤ n ∧ g i = g j := by
  apply Classical.byContradiction
  intro hnone
  have hinj : ∀ i j, i ≤ n → j ≤ n → g i = g j → i = j := by
    intro i j hi hj heq
    apply Classical.byContradiction
    intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hnone ⟨i, j, hlt, hj, heq⟩
    · exact hnone ⟨j, i, hgt, hi, heq.symm⟩
  let L := (List.range (n + 1)).map g
  have hnodup : L.Nodup :=
    nodup_map_inj List.nodup_range (fun i hi j hj heq =>
      hinj i j (Nat.lt_succ_iff.mp (List.mem_range.mp hi))
               (Nat.lt_succ_iff.mp (List.mem_range.mp hj)) heq)
  have hle := nodup_length_le hnodup (M := List.finRange n) (fun a _ => List.mem_finRange a)
  simp [L] at hle
  omega

/-! ## 1. Core Syracuse run definitions (matching GrowingTrainsV2) -/

def betaW : List Nat → Nat
  | [] => 0
  | e :: w => e + betaW w

def rW : List Nat → Nat
  | [] => 0
  | e :: w => 3 ^ w.length + 2 ^ e * rW w

def OddN (x : Nat) : Prop := x % 2 = 1

def syrStep (x e z : Nat) : Prop :=
  OddN x ∧ 0 < e ∧ OddN z ∧ 3 * x + 1 = 2 ^ e * z

def Run (x : Nat) : List Nat → Nat → Prop
  | [], z => x = z ∧ OddN x
  | e :: w, z => ∃ u, syrStep x e u ∧ Run u w z

inductive Block where
  | low | high8 | high9
  deriving DecidableEq

def Block.word : Block → List Nat
  | .low => [1, 2, 1]
  | .high8 => [1, 8, 1]
  | .high9 => [1, 9, 1]

def hostWord (bs : List Block) : List Nat := bs.flatMap Block.word

private theorem oddEnds {x X : Nat} {h : List Nat} (r : Run x h X) : OddN x ∧ OddN X := by
  induction h generalizing x with
  | nil => obtain ⟨rfl, o⟩ := r; exact ⟨o, o⟩
  | cons e h ih => obtain ⟨u, s, t⟩ := r; exact ⟨s.1, (ih t).2⟩

private theorem wordEq {x z : Nat} {w : List Nat} (h : Run x w z) :
    3 ^ w.length * x + rW w = 2 ^ betaW w * z := by
  induction w generalizing x with
  | nil =>
    obtain ⟨rfl, _⟩ := h
    simp [rW, betaW]
  | cons e w ih =>
    obtain ⟨u, ⟨_, _, _, hu⟩, hw⟩ := h
    have ht := ih hw
    simp only [List.length_cons, Nat.pow_succ, rW, betaW, Nat.pow_add]
    calc
      _ = 3 ^ w.length * (3 * x + 1) + 2 ^ e * rW w := by grind
      _ = 2 ^ e * (3 ^ w.length * u + rW w) := by rw [hu]; grind
      _ = _ := by rw [ht]; grind

private theorem realize {x z : Nat} {w : List Nat} (hz : OddN z)
    (hw : ∀ e ∈ w, 0 < e) (h : 3 ^ w.length * x + rW w = 2 ^ betaW w * z) :
    Run x w z := by
  induction w generalizing x with
  | nil =>
    simp [rW, betaW] at h
    exact ⟨h, h.symm ▸ hz⟩
  | cons e w ih =>
    have he := hw e (by simp)
    simp only [List.length_cons, Nat.pow_succ, rW, betaW, Nat.pow_add] at h
    have eq : 3 ^ w.length * (3 * x + 1) + 2 ^ e * rW w = 2 ^ e * (2 ^ betaW w * z) := by
      rw [← Nat.mul_assoc (2 ^ e) (2 ^ betaW w), ← h]; grind
    have hc : Nat.Coprime 2 3 := by decide
    have hd : 2 ^ e ∣ 3 * x + 1 := by
      apply ((hc.pow_left e).pow_right w.length).dvd_of_dvd_mul_left
      apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right (2 ^ e) (rW w))).mpr
      rw [eq]
      exact Nat.dvd_mul_right _ _
    have h2 : 2 ∣ 3 * x + 1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 1 ≤ e from he)) hd
    obtain ⟨t, ht⟩ := h2
    have hx : OddN x := by unfold OddN; omega
    obtain ⟨u, hu⟩ := hd
    have hu' : 3 ^ w.length * u + rW w = 2 ^ betaW w * z := by
      apply Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 2) (n := e))
      rw [hu] at eq
      rw [← eq]; grind
    have rt := ih (by intro f hf; exact hw f (by simp [hf])) hu'
    have ho := (oddEnds rt).1
    exact ⟨u, ⟨hx, he, ho, hu⟩, rt⟩

private theorem runJoin {x y z : Nat} {a b : List Nat} (ha : Run x a y) (hb : Run y b z) :
    Run x (a ++ b) z := by
  induction a generalizing x with
  | nil => obtain ⟨rfl, _⟩ := ha; exact hb
  | cons e a ih =>
    obtain ⟨u, s, r⟩ := ha
    exact ⟨u, s, ih r⟩

private theorem splitRun {x X : Nat} {h g : List Nat} (r : Run x (h ++ g) X) :
    ∃ z, Run x h z ∧ Run z g X := by
  induction h generalizing x with
  | nil => exact ⟨x, ⟨rfl, (oddEnds (h := g) r).1⟩, r⟩
  | cons e h ih =>
    obtain ⟨u, s, t⟩ := r
    obtain ⟨z, a, b⟩ := ih t
    exact ⟨z, ⟨u, s, a⟩, b⟩

private theorem liftDvd (a b : Nat) (hb : OddN b) (n : Nat) :
    ∃ t Q : Nat, a + b * t = 2 ^ n * Q := by
  induction n generalizing a with
  | zero => exact ⟨0, a, by simp⟩
  | succ n ih =>
    by_cases ha : a % 2 = 0
    · obtain ⟨t, Q, eq⟩ := ih (a / 2)
      refine ⟨2 * t, Q, ?_⟩
      rw [Nat.pow_succ', Nat.mul_assoc, ← eq, Nat.mul_add]
      have h1 : b * (2 * t) = 2 * (b * t) := by ac_rfl
      rw [h1]; omega
    · have hodd : (a + b) % 2 = 0 := by unfold OddN at hb; omega
      obtain ⟨t, Q, eq⟩ := ih ((a + b) / 2)
      refine ⟨2 * t + 1, Q, ?_⟩
      rw [Nat.pow_succ', Nat.mul_assoc, ← eq, Nat.mul_add, Nat.mul_one]
      have h1 : b * (2 * t) = 2 * (b * t) := by ac_rfl
      rw [h1]; omega

/-! ## 2. Exact Schreier graph action on Z/NZ (gcd(N, 6) = 1) -/

/-- The modular action of block `[1, a, 1]` on `z = 2x - 1 (mod N)`:
    `2^(a+2) * Z ≡ 27 * z + 57 (mod N)`. -/
def BlockRel (N a : Nat) (z Z : Nat) : Prop :=
  (2 ^ (a + 2) * Z) % N = (27 * z + 57) % N

/-- Algebraic uniqueness of 19 for simultaneous fixed points of H8 and H9:
    if `z` is fixed mod `N` by both `H8` (`a=8`) and `H9` (`a=9`) with `gcd(N, 6) = 1`,
    then `N ∣ 19` and `N ∣ z`. -/
theorem uniqueMod19_oneStateFixedPoint {N z : Nat}
    (h2 : Nat.Coprime N 2) (h3 : Nat.Coprime N 3)
    (fix8 : BlockRel N 8 z z) (fix9 : BlockRel N 9 z z) :
    N ∣ 19 ∧ N ∣ z := by
  unfold BlockRel at fix8 fix9
  have hdiff : (2 ^ 11 * z) % N = (2 ^ 10 * z) % N := fix9.trans fix8.symm
  have hd10 : N ∣ 2 ^ 10 * z := by
    apply Nat.dvd_of_mod_eq_zero
    have eq2 : 2 ^ 11 * z = 2 ^ 10 * z + 2 ^ 10 * z := by
      rw [show (11 : Nat) = 10 + 1 by rfl, Nat.pow_succ]; omega
    have hdiff' : (2 ^ 10 * z + 2 ^ 10 * z) % N = (2 ^ 10 * z) % N := by
      simpa only [← eq2] using hdiff
    rw [Nat.add_mod] at hdiff'
    by_cases hN : N = 0
    · subst hN; simp at hdiff'; omega
    · have hlt : (2 ^ 10 * z) % N < N := Nat.mod_lt _ (Nat.pos_of_ne_zero hN)
      generalize (2 ^ 10 * z) % N = r at hdiff' hlt ⊢
      by_cases h2r : r + r < N
      · rw [Nat.mod_eq_of_lt h2r] at hdiff'; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hdiff'; omega
  have hdz : N ∣ z := (h2.pow_right 10).dvd_of_dvd_mul_left hd10
  have hd57 : N ∣ 57 := by
    have hL : (2 ^ 10 * z) % N = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hdz _)
    have hR : (27 * z) % N = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hdz _)
    rw [hL, Nat.add_mod, hR, Nat.zero_add, Nat.mod_mod] at fix8
    exact Nat.dvd_of_mod_eq_zero fix8.symm
  have hd19 : N ∣ 19 := h3.dvd_of_dvd_mul_left (show N ∣ 3 * 19 from hd57)
  exact ⟨hd19, hdz⟩

/-- Explicit Schreier map `T_a : Nat → Nat` on `0 .. N-1` for block `[1, a, 1]`. -/
def Tblock (N a z : Nat) : Nat :=
  ((27 * z + 57) * modInv (2 ^ (a + 2)) N) % N

private theorem Tblock_spec {N a z : Nat} (hN : 0 < N) (h2 : Nat.Coprime N 2) :
    BlockRel N a z (Tblock N a z) := by
  unfold BlockRel Tblock
  have hcop : Nat.Coprime (2 ^ (a + 2)) N := (h2.symm).pow_left (a + 2)
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hr : 2 ^ (a + 2) * ((27 * z + 57) * modInv (2 ^ (a + 2)) N) =
      (27 * z + 57) * (2 ^ (a + 2) * modInv (2 ^ (a + 2)) N) := by ac_rfl
  rw [hr, Nat.mul_mod, modInv_mul hN hcop, ← Nat.mul_mod, Nat.mul_one]

/-- Inverse of `Tblock N a` on `0 .. N-1`: `27⁻¹ * (2^(a+2) * w - 57) mod N`. -/
def TblockInv (N a w : Nat) : Nat :=
  ((2 ^ (a + 2) * w + (N - 57 % N)) * modInv 27 N) % N

private theorem Tblock_TblockInv {N a w : Nat} (hN : 0 < N) (h2 : Nat.Coprime N 2)
    (h3 : Nat.Coprime N 3) :
    Tblock N a (TblockInv N a w) = w % N := by
  have h27 : Nat.Coprime 27 N := by
    have : (27 : Nat) = 3 ^ 3 := by decide
    rw [this]; exact h3.symm.pow_left 3
  have hpow : Nat.Coprime (2 ^ (a + 2)) N := h2.symm.pow_left (a + 2)
  have h1 : (27 * TblockInv N a w + 57) % N = (2 ^ (a + 2) * w) % N := by
    unfold TblockInv
    rw [Nat.add_mod, Nat.mul_mod 27, Nat.mod_mod, ← Nat.mul_mod 27]
    have rearr : 27 * ((2 ^ (a + 2) * w + (N - 57 % N)) * modInv 27 N) =
        (2 ^ (a + 2) * w + (N - 57 % N)) * (27 * modInv 27 N) := by ac_rfl
    rw [rearr, Nat.mul_mod, modInv_mul hN h27, ← Nat.mul_mod, Nat.mul_one, ← Nat.add_mod]
    have hle : 57 % N ≤ N := Nat.le_of_lt (Nat.mod_lt 57 hN)
    have hstep : (2 ^ (a + 2) * w + (N - 57 % N) + 57) % N =
        (2 ^ (a + 2) * w + ((N - 57 % N) + 57 % N)) % N := by
      simp only [Nat.add_assoc, Nat.add_mod, Nat.mod_mod]
    rw [hstep, Nat.sub_add_cancel hle, Nat.add_mod_right]
  unfold Tblock
  rw [Nat.mul_mod, h1, ← Nat.mul_mod]
  have rearr2 : 2 ^ (a + 2) * w * modInv (2 ^ (a + 2)) N =
      w * (2 ^ (a + 2) * modInv (2 ^ (a + 2)) N) := by ac_rfl
  rw [rearr2, Nat.mul_mod, modInv_mul hN hpow, ← Nat.mul_mod, Nat.mul_one]

private theorem TblockInv_Tblock {N a z : Nat} (hN : 0 < N) (h2 : Nat.Coprime N 2)
    (h3 : Nat.Coprime N 3) :
    TblockInv N a (Tblock N a z) = z % N := by
  have h27 : Nat.Coprime 27 N := by
    have : (27 : Nat) = 3 ^ 3 := by decide
    rw [this]; exact h3.symm.pow_left 3
  have hrel := Tblock_spec (a := a) (z := z) hN h2
  unfold BlockRel at hrel
  unfold TblockInv
  rw [Nat.mul_mod, Nat.add_mod, hrel, ← Nat.add_mod]
  have hle : 57 % N ≤ N := Nat.le_of_lt (Nat.mod_lt 57 hN)
  have hcancel : (27 * z + 57 + (N - 57 % N)) % N = (27 * z) % N := by
    have hstep : (27 * z + 57 + (N - 57 % N)) % N =
        (27 * z + (57 % N + (N - 57 % N))) % N := by
      simp only [Nat.add_assoc, Nat.add_mod, Nat.mod_mod]
    rw [hstep, Nat.add_comm (57 % N), Nat.sub_add_cancel hle, Nat.add_mod_right]
  rw [hcancel, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_comm z, ← Nat.mul_assoc,
      Nat.mul_mod (27 * modInv 27 N), modInv_mul hN h27, ← Nat.mul_mod, Nat.one_mul]

/-- A subset `Ω ⊆ Fin N` closed under a bijection `f` is also closed under its inverse `g`. -/
theorem closed_bijection_inv {N : Nat} {f g : Fin N → Fin N}
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x)
    {Ω : Fin N → Prop} (hcl : ∀ x, Ω x → Ω (f x)) :
    ∀ x, Ω x → Ω (g x) := by
  have hiter : ∀ k y, Ω y → Ω (iter f k y) := by
    intro k
    induction k with
    | zero => intro y hy; exact hy
    | succ k ih => intro y hy; exact hcl _ (ih y hy)
  have finj : ∀ a b, f a = f b → a = b := fun a b hab => by
    have := congrArg g hab; rwa [hgf, hgf] at this
  have hcancel : ∀ m a b, iter f m a = iter f m b → a = b := by
    intro m
    induction m with
    | zero => intro a b h; exact h
    | succ m ih => intro a b h; exact ih a b (finj _ _ h)
  intro x hx
  obtain ⟨i, j, hij, _, heq⟩ := fin_pigeonhole (fun t => iter f t x)
  have hcyc : iter f (j - i) x = x := by
    have hj : j = i + (j - i) := by omega
    rw [hj, iter_add] at heq
    exact (hcancel i x (iter f (j - i) x) heq).symm
  have hprev : iter f (j - i - 1) x = g x := by
    apply finj
    rw [hfg]
    have h1 : f (iter f (j - i - 1) x) = iter f (j - i) x := by
      have : j - i = (j - i - 1) + 1 := by omega
      conv => rhs; rw [this]
      rfl
    rw [h1, hcyc]
  rw [← hprev]
  exact hiter (j - i - 1) x hx

/-- Schreier maps on `Fin N` for `H8` and `H9`. -/
def fH8 (N : Nat) (hN : 0 < N) (x : Fin N) : Fin N :=
  ⟨Tblock N 8 x.val, Nat.mod_lt _ hN⟩

def gH8 (N : Nat) (hN : 0 < N) (x : Fin N) : Fin N :=
  ⟨TblockInv N 8 x.val, Nat.mod_lt _ hN⟩

def fH9 (N : Nat) (hN : 0 < N) (x : Fin N) : Fin N :=
  ⟨Tblock N 9 x.val, Nat.mod_lt _ hN⟩

def gH9 (N : Nat) (hN : 0 < N) (x : Fin N) : Fin N :=
  ⟨TblockInv N 9 x.val, Nat.mod_lt _ hN⟩

/-- Doubling identity: `fH8 (gH9 w) = (2 * w) mod N`. -/
theorem doubling_from_H8_H9 {N : Nat} (hN : 0 < N) (h2 : Nat.Coprime N 2)
    (h3 : Nat.Coprime N 3) (w : Fin N) :
    (fH8 N hN (gH9 N hN w)).val = (2 * w.val) % N := by
  have h8 := Tblock_spec (a := 8) (z := (gH9 N hN w).val) hN h2
  have h9 := Tblock_spec (a := 9) (z := (gH9 N hN w).val) hN h2
  have hinv : Tblock N 9 (gH9 N hN w).val = w.val % N := Tblock_TblockInv hN h2 h3
  unfold BlockRel at h8 h9
  rw [hinv] at h9
  have hpow : 2 ^ 11 * (w.val % N) % N = (2 ^ 10 * (2 * w.val)) % N := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have : 2 ^ 11 * w.val = 2 ^ 10 * (2 * w.val) := by
      rw [show (11 : Nat) = 10 + 1 by rfl, Nat.pow_succ]; ac_rfl
    rw [this]
  rw [hpow] at h9
  have heq : (2 ^ 10 * (fH8 N hN (gH9 N hN w)).val) % N = (2 ^ 10 * (2 * w.val)) % N := by
    simpa [fH8] using h8.trans h9.symm
  have hcop : Nat.Coprime (2 ^ 10) N := h2.symm.pow_left 10
  have hmul := congrArg (fun t => (t * modInv (2 ^ 10) N) % N) heq
  simp only [Nat.mod_mul_mod] at hmul
  have hl : 2 ^ 10 * (fH8 N hN (gH9 N hN w)).val * modInv (2 ^ 10) N =
      (fH8 N hN (gH9 N hN w)).val * (2 ^ 10 * modInv (2 ^ 10) N) := by ac_rfl
  have hr : 2 ^ 10 * (2 * w.val) * modInv (2 ^ 10) N =
      (2 * w.val) * (2 ^ 10 * modInv (2 ^ 10) N) := by ac_rfl
  rw [hl, hr, Nat.mul_mod, Nat.mul_mod (2 * w.val), modInv_mul hN hcop,
      ← Nat.mul_mod, ← Nat.mul_mod (2 * w.val), Nat.mul_one, Nat.mul_one] at hmul
  rw [Nat.mod_eq_of_lt (fH8 N hN (gH9 N hN w)).isLt] at hmul
  exact hmul

/-- Commutator translation identity:
    `M₂ (fH8 (M₂⁻¹ (gH8 w))) = (w + 57 * inv(2^10)) mod N`! -/
theorem commutator_translation {N : Nat} (hN : 0 < N) (h2 : Nat.Coprime N 2)
    (h3 : Nat.Coprime N 3) (w : Fin N) :
    (fH8 N hN (gH9 N hN (fH8 N hN (fH9 N hN (gH8 N hN (gH8 N hN w)))))).val =
      (w.val + 57 * modInv (2 ^ 10) N) % N := by
  let M2 := fun x => fH8 N hN (gH9 N hN x)
  let M2i := fun x => fH9 N hN (gH8 N hN x)
  have hM2_M2i : ∀ x : Fin N, M2 (M2i x) = x := by
    intro x
    apply Fin.ext
    change Tblock N 8 (TblockInv N 9 (Tblock N 9 (TblockInv N 8 x.val))) = x.val
    rw [TblockInv_Tblock hN h2 h3]
    have hlt : TblockInv N 8 x.val < N := Nat.mod_lt _ hN
    rw [Nat.mod_eq_of_lt hlt, Tblock_TblockInv hN h2 h3, Nat.mod_eq_of_lt x.isLt]
  have hM2i_val : ∀ x : Fin N, (2 * (M2i x).val) % N = x.val := by
    intro x
    have h1 := doubling_from_H8_H9 hN h2 h3 (M2i x)
    rw [show fH8 N hN (gH9 N hN (M2i x)) = x from hM2_M2i x] at h1
    exact h1.symm
  let u := gH8 N hN w
  have hu : (2 ^ 10 * w.val) % N = (27 * u.val + 57) % N := by
    have hspec := Tblock_spec (a := 8) (z := u.val) hN h2
    unfold BlockRel at hspec
    have hinv : Tblock N 8 u.val = w.val % N := Tblock_TblockInv hN h2 h3
    rw [hinv, Nat.mod_eq_of_lt w.isLt] at hspec
    exact hspec
  let v := M2i u
  have hv : (2 * v.val) % N = u.val := hM2i_val u
  let y := fH8 N hN v
  have hy : (2 ^ 10 * y.val) % N = (27 * v.val + 57) % N := by
    have hspec := Tblock_spec (a := 8) (z := v.val) hN h2
    unfold BlockRel at hspec
    exact hspec
  have hz_eq : (M2 y).val = (2 * y.val) % N := doubling_from_H8_H9 hN h2 h3 y
  have hkey : (2 ^ 10 * (M2 y).val) % N = (2 ^ 10 * w.val + 57) % N := by
    rw [hz_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have r1 : 2 ^ 10 * (2 * y.val) = 2 * (2 ^ 10 * y.val) := by ac_rfl
    rw [r1, Nat.mul_mod, hy, ← Nat.mul_mod]
    have r2 : 2 * (27 * v.val + 57) = 27 * (2 * v.val) + 57 + 57 := by omega
    rw [r2, Nat.add_mod _ 57, Nat.add_mod (27 * (2 * v.val)) 57,
        Nat.mul_mod 27 (2 * v.val), hv, ← Nat.mod_eq_of_lt u.isLt,
        ← Nat.mul_mod 27 u.val, ← Nat.add_mod (27 * u.val) 57, ← hu, ← Nat.add_mod]
  have hcop : Nat.Coprime (2 ^ 10) N := h2.symm.pow_left 10
  have hmul := congrArg (fun t => (t * modInv (2 ^ 10) N) % N) hkey
  simp only [Nat.mod_mul_mod] at hmul
  have hl : 2 ^ 10 * (M2 y).val * modInv (2 ^ 10) N =
      (M2 y).val * (2 ^ 10 * modInv (2 ^ 10) N) := by ac_rfl
  rw [hl, Nat.mul_mod, modInv_mul hN hcop, ← Nat.mul_mod, Nat.mul_one,
      Nat.mod_eq_of_lt (M2 y).isLt] at hmul
  rw [Nat.add_mul, Nat.add_mod] at hmul
  have hr : (2 ^ 10 * w.val * modInv (2 ^ 10) N) % N = w.val % N := by
    have : 2 ^ 10 * w.val * modInv (2 ^ 10) N = w.val * (2 ^ 10 * modInv (2 ^ 10) N) := by ac_rfl
    rw [this, Nat.mul_mod, modInv_mul hN hcop, ← Nat.mul_mod, Nat.mul_one]
  rw [hr, ← Nat.add_mod] at hmul
  exact hmul

/-- General Odd-Modulus Single-SCC Theorem:
    For ANY integer `N ≥ 1` coprime to `2`, `3`, and `19` (i.e. `gcd(N, 114) = 1`),
    any nonempty subset `Ω ⊆ Fin N` closed under `H8` and `H9` is ALL of `Fin N`! -/
theorem schreierSingleSCC_coprime114 {N : Nat} (hN : 0 < N)
    (h2 : Nat.Coprime N 2) (h3 : Nat.Coprime N 3) (h19 : Nat.Coprime N 19)
    {Ω : Fin N → Prop} (hne : ∃ x0, Ω x0)
    (hc8 : ∀ x, Ω x → Ω (fH8 N hN x)) (hc9 : ∀ x, Ω x → Ω (fH9 N hN x)) :
    ∀ x : Fin N, Ω x := by
  have hg8 : ∀ x, Ω x → Ω (gH8 N hN x) :=
    closed_bijection_inv
      (fun x => Fin.ext (by simp [fH8, gH8, Tblock_TblockInv hN h2 h3, Nat.mod_eq_of_lt x.isLt]))
      (fun x => Fin.ext (by simp [fH8, gH8, TblockInv_Tblock hN h2 h3, Nat.mod_eq_of_lt x.isLt]))
      hc8
  have hg9 : ∀ x, Ω x → Ω (gH9 N hN x) :=
    closed_bijection_inv
      (fun x => Fin.ext (by simp [fH9, gH9, Tblock_TblockInv hN h2 h3, Nat.mod_eq_of_lt x.isLt]))
      (fun x => Fin.ext (by simp [fH9, gH9, TblockInv_Tblock hN h2 h3, Nat.mod_eq_of_lt x.isLt]))
      hc9
  let step := (57 * modInv (2 ^ 10) N) % N
  have htau : ∀ w : Fin N, Ω w → Ω ⟨(w.val + step) % N, Nat.mod_lt _ hN⟩ := by
    intro w hw
    have h1 := hc8 _ (hg9 _ (hc8 _ (hc9 _ (hg8 _ (hg8 w hw)))))
    have hval := commutator_translation hN h2 h3 w
    have hfin : (fH8 N hN (gH9 N hN (fH8 N hN (fH9 N hN (gH8 N hN (gH8 N hN w)))))) =
        ⟨(w.val + step) % N, Nat.mod_lt _ hN⟩ := by
      apply Fin.ext
      simpa [step, Nat.add_mod] using hval
    rwa [← hfin]
  have hiter : ∀ k (w : Fin N), Ω w → Ω ⟨(w.val + k * step) % N, Nat.mod_lt _ hN⟩ := by
    intro k
    induction k with
    | zero =>
      intro w hw
      have : (⟨(w.val + 0 * step) % N, Nat.mod_lt _ hN⟩ : Fin N) = w :=
        Fin.ext (by simp [Nat.mod_eq_of_lt w.isLt])
      rwa [this]
    | succ k ih =>
      intro w hw
      have h1 := htau _ (ih w hw)
      have heq : (⟨(((w.val + k * step) % N) + step) % N, Nat.mod_lt _ hN⟩ : Fin N) =
          ⟨(w.val + (k + 1) * step) % N, Nat.mod_lt _ hN⟩ := by
        apply Fin.ext
        simp only [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, Nat.mod_add_mod]
      rwa [heq] at h1
  have h57 : Nat.Coprime 57 N := by
    have : (57 : Nat) = 3 * 19 := by decide
    rw [this]; exact h3.symm.mul_left h19.symm
  have hinv_cop : Nat.Coprime (modInv (2 ^ 10) N) N := by
    have hmul := modInv_mul hN (h2.symm.pow_left 10)
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd (modInv (2 ^ 10) N) N ∣ N := Nat.gcd_dvd_right _ _
    have hd2 : Nat.gcd (modInv (2 ^ 10) N) N ∣ 2 ^ 10 * modInv (2 ^ 10) N :=
      Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left _ _) _
    have hd3 : Nat.gcd (modInv (2 ^ 10) N) N ∣ 1 % N := by
      rw [← hmul]
      exact (Nat.dvd_mod_iff hd1).mpr hd2
    by_cases hN1 : N = 1
    · subst hN1; exact Nat.gcd_one_right _
    · rw [Nat.mod_eq_of_lt (by omega : 1 < N)] at hd3
      exact Nat.eq_one_of_dvd_one hd3
  have hstep_cop : Nat.Coprime step N := by
    have hprod := h57.mul_left hinv_cop
    unfold step
    rw [Nat.coprime_iff_gcd_eq_one]
    have hrec : Nat.gcd N (57 * modInv (2 ^ 10) N) = Nat.gcd (57 * modInv (2 ^ 10) N % N) N := by
      rw [Nat.gcd_rec]
    rw [← hrec, Nat.gcd_comm]
    exact hprod.gcd_eq_one
  obtain ⟨x0, hx0⟩ := hne
  intro x
  let d := (x.val + (N - x0.val)) % N
  let k := d * modInv step N
  have hk := hiter k x0 hx0
  have hfin : (⟨(x0.val + k * step) % N, Nat.mod_lt _ hN⟩ : Fin N) = x := by
    apply Fin.ext
    simp only [k]
    have hr : x0.val + d * modInv step N * step = x0.val + d * (step * modInv step N) := by ac_rfl
    rw [hr, Nat.add_mod, Nat.mul_mod d, modInv_mul hN hstep_cop, ← Nat.mul_mod d,
        Nat.mul_one, ← Nat.add_mod]
    simp only [d]
    rw [Nat.add_mod x0.val, Nat.mod_mod, ← Nat.add_mod x0.val]
    have hle : x0.val ≤ N := Nat.le_of_lt x0.isLt
    have hcancel : x0.val + (x.val + (N - x0.val)) = x.val + N := by omega
    rw [hcancel, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
  rwa [hfin] at hk

/-- Exact Mod-19 Two-Orbit Theorem:
    On `Fin 19`, `0` is fixed by `L, H8, H9`, and any `{L}`-closed
    subset containing any nonzero class contains ALL 18 nonzero classes! -/
theorem schreierMod19_twoOrbits :
    (Tblock 19 2 0 = 0 ∧ Tblock 19 8 0 = 0 ∧ Tblock 19 9 0 = 0) ∧
    (∀ (Ω : Fin 19 → Prop),
      (∀ x, Ω x → Ω ⟨Tblock 19 2 x.val, Nat.mod_lt _ (by decide)⟩) →
      (∃ x0 : Fin 19, x0.val ≠ 0 ∧ Ω x0) →
      ∀ x : Fin 19, x.val ≠ 0 → Ω x) := by
  have h19_0 : ∀ a, Tblock 19 a 0 = 0 := by
    intro a
    unfold Tblock
    have : (27 * 0 + 57) * modInv (2 ^ (a + 2)) 19 = 19 * (3 * modInv (2 ^ (a + 2)) 19) := by omega
    rw [this, Nat.mul_mod_right]
  have hL19 : ∀ z : Nat, Tblock 19 2 z = (10 * z) % 19 := by
    intro z
    have hspec := Tblock_spec (N := 19) (a := 2) (z := z) (by decide) (by decide)
    unfold BlockRel at hspec
    have hlt : Tblock 19 2 z < 19 := Nat.mod_lt _ (by decide)
    have h16 : (16 * Tblock 19 2 z) % 19 = (27 * z + 57) % 19 := hspec
    omega
  refine ⟨⟨h19_0 2, h19_0 8, h19_0 9⟩, ?_⟩
  intro Ω hL ⟨x0, hx0ne, hx0⟩ x hxne
  let f : Fin 19 → Fin 19 := fun z => ⟨(10 * z.val) % 19, Nat.mod_lt _ (by decide)⟩
  have hLf : ∀ z : Fin 19, Ω z → Ω (f z) := by
    intro z hz
    have h1 := hL z hz
    have hfeq : (⟨Tblock 19 2 z.val, Nat.mod_lt _ (by decide)⟩ : Fin 19) = f z :=
      Fin.ext (hL19 z.val)
    rwa [hfeq] at h1
  have hiter : ∀ k y, Ω y → Ω (iter f k y) := by
    intro k
    induction k with
    | zero => intro y hy; exact hy
    | succ k ih => intro y hy; exact hLf _ (ih y hy)
  have hreach : ∀ a b : Fin 19, a.val ≠ 0 → b.val ≠ 0 →
      ∃ k : Fin 18, iter f k.val a = b := by
    decide
  obtain ⟨k, hk⟩ := hreach x0 x hx0ne hxne
  rw [← hk]
  exact hiter k.val x0 hx0

/-! ## 3. Constant-slope multi-state lower bound: μ ≥ 2/3 -/

/-- Exact integer-scaled constant-slope multi-state cover on `{L, H8}`:
    state `i : Fin n` represents `c * y = p * x + r_i` via `S i = 2 * r_i + p`.
    Every transition satisfies `16 * S (dL i) = 27 * S i + 2 * c * RL i - 57 * p`
    and `1024 * S (d8 i) = 27 * S i + 2 * c * R8 i - 57 * p`, with `RL i ≥ 19, R8 i ≥ 19`. -/
theorem constantSlopeLowerBound {n : Nat} (hn : 0 < n) {c p : Int} (hc : 0 < c)
    (S : Fin n → Int) (dL d8 : Fin n → Fin n) (RL R8 : Fin n → Int)
    (hRL : ∀ i, 19 ≤ RL i) (hR8 : ∀ i, 19 ≤ R8 i)
    (eqL : ∀ i, 16 * S (dL i) = 27 * S i + 2 * c * RL i - 57 * p)
    (eq8 : ∀ i, 1024 * S (d8 i) = 27 * S i + 2 * c * R8 i - 57 * p) :
    2 * c ≤ 3 * p := by
  have hmax : ∃ m : Fin n, ∀ i : Fin n, S i ≤ S m := by
    have aux : ∀ k : Nat, k < n → ∃ m : Fin n, ∀ i : Fin n, i.val ≤ k → S i ≤ S m := by
      intro k
      induction k with
      | zero =>
        intro h0
        refine ⟨⟨0, h0⟩, ?_⟩
        intro i hi
        have : i = ⟨0, h0⟩ := Fin.ext (Nat.le_zero.mp hi)
        rw [this]; exact Int.le_refl _
      | succ k ih =>
        intro hk
        obtain ⟨m, hm⟩ := ih (by omega)
        let cur : Fin n := ⟨k + 1, hk⟩
        by_cases hle : S cur ≤ S m
        · refine ⟨m, ?_⟩
          intro i hi
          by_cases heq : i.val = k + 1
          · have : i = cur := Fin.ext heq; rw [this]; exact hle
          · exact hm i (by omega)
        · refine ⟨cur, ?_⟩
          intro i hi
          by_cases heq : i.val = k + 1
          · have : i = cur := Fin.ext heq; rw [this]; exact Int.le_refl _
          · have := hm i (by omega); omega
    obtain ⟨m, hm⟩ := aux (n - 1) (by omega)
    exact ⟨m, fun i => hm i (by omega)⟩
  obtain ⟨m, hm⟩ := hmax
  have hLmax : 11 * S m ≤ 57 * p - 38 * c := by
    have e := eqL m
    have h1 := hm (dL m)
    have h2 := hRL m
    have h3 : 38 * c ≤ 2 * c * RL m := by
      have : 2 * c * 19 ≤ 2 * c * RL m := Int.mul_le_mul_of_nonneg_left h2 (by omega)
      omega
    omega
  have hcyc : ∃ (start : Fin n) (k : Nat), 0 < k ∧ iter d8 k start = start := by
    obtain ⟨i, j, hij, _, heq⟩ := fin_pigeonhole (fun t => iter d8 t ⟨0, hn⟩)
    refine ⟨iter d8 i ⟨0, hn⟩, j - i, by omega, ?_⟩
    rw [← iter_add, show (j - i) + i = j by omega, heq]
  obtain ⟨start, k, hkpos, hloop⟩ := hcyc
  let cycSum : Nat → Int := fun t => (List.range t).foldl (fun acc i => acc + S (iter d8 i start)) 0
  have hfold_step : ∀ t, cycSum (t + 1) = cycSum t + S (iter d8 t start) := by
    intro t
    simp only [cycSum, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hsum_eq : ∀ t, 1024 * (cycSum t - S start + S (iter d8 t start)) ≥
      27 * cycSum t + (t : Int) * (38 * c - 57 * p) := by
    intro t
    induction t with
    | zero => simp [cycSum, iter]; omega
    | succ t ih =>
      rw [hfold_step]
      have es := eq8 (iter d8 t start)
      have hr : 38 * c ≤ 2 * c * R8 (iter d8 t start) := by
        have := Int.mul_le_mul_of_nonneg_left (hR8 (iter d8 t start)) (by omega : 0 ≤ 2 * c)
        omega
      change 1024 * (cycSum t + S (iter d8 t start) - S start + S (d8 (iter d8 t start))) ≥
        27 * (cycSum t + S (iter d8 t start)) + ((t + 1 : Nat) : Int) * (38 * c - 57 * p)
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
      omega
  have hsum_lo : 997 * cycSum k ≥ (k : Int) * (38 * c - 57 * p) := by
    have hs := hsum_eq k
    rw [hloop] at hs
    omega
  have hsum_hi : ∀ t, cycSum t ≤ (t : Int) * S m := by
    intro t
    induction t with
    | zero => simp [cycSum]
    | succ t ih =>
      rw [hfold_step]
      have h1 := hm (iter d8 t start)
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
      omega
  have hcomb : (k : Int) * (38 * c - 57 * p) ≤ 997 * ((k : Int) * S m) := by
    have h1 := hsum_hi k
    omega
  have hfinal : (k : Int) * (1008 * (38 * c - 57 * p)) ≤ 0 := by
    have hk0 : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
    have hmul1 : 997 * (k : Int) * (11 * S m) ≤ 997 * (k : Int) * (57 * p - 38 * c) :=
      Int.mul_le_mul_of_nonneg_left hLmax (by omega)
    have hmul2 : 11 * ((k : Int) * (38 * c - 57 * p)) ≤ 11 * (997 * ((k : Int) * S m)) :=
      Int.mul_le_mul_of_nonneg_left hcomb (by decide)
    have hchain : 11 * ((k : Int) * (38 * c - 57 * p)) ≤ 997 * (k : Int) * (57 * p - 38 * c) := by
      have : 11 * (997 * ((k : Int) * S m)) = 997 * (k : Int) * (11 * S m) := by ac_rfl
      omega
    have hrhs : 997 * (k : Int) * (57 * p - 38 * c) - 11 * ((k : Int) * (38 * c - 57 * p)) =
        (k : Int) * (1008 * (57 * p - 38 * c)) := by grind
    have hge : 0 ≤ (k : Int) * (1008 * (57 * p - 38 * c)) := by omega
    have hneg : (k : Int) * (1008 * (38 * c - 57 * p)) =
        -((k : Int) * (1008 * (57 * p - 38 * c))) := by grind
    omega
  have hkpos' : (0 : Int) < (k : Int) := by omega
  have h1008 : 38 * c - 57 * p ≤ 0 := by
    apply Classical.byContradiction
    intro hgt
    have hpos : 0 < 1008 * (38 * c - 57 * p) := by omega
    have := Int.mul_pos hkpos' hpos
    omega
  omega

/-! ## 4. Arbitrary mod-19 survival on every finite block word -/

theorem arbitraryMod19_survives_anyFiniteBlockWord (bs : List Block) (rem : Nat) (hrem : rem < 19) :
    ∃ x X : Nat, 0 < x ∧ x % 19 = rem ∧ Run x (hostWord bs) X := by
  let w := hostWord bs
  have hpos : ∀ e ∈ w, 0 < e := by
    simp only [w, hostWord, List.mem_flatMap]
    rintro e ⟨b, _, he⟩
    cases b <;> simp [Block.word] at he <;> omega
  let A := 3 ^ w.length
  let D := 2 ^ betaW w
  have hAodd : OddN A := by
    unfold OddN A; rw [Nat.pow_mod]; simp
  have h19odd : OddN (A * 19) := by
    unfold OddN at hAodd ⊢
    rw [Nat.mul_mod, hAodd]
  obtain ⟨t, Q, eq⟩ := liftDvd (A * rem + rW w + D) (A * 19) h19odd (betaW w + 1)
  let x := rem + 19 * (t + 2 ^ (betaW w + 1))
  let U := Q + A * 19
  have hApos : 0 < A := Nat.pow_pos (by decide)
  have hUpos : 0 < U := by unfold U; omega
  have ee : A * x + rW w + D = 2 ^ (betaW w + 1) * U := by
    unfold x U
    rw [Nat.mul_add A, ← Nat.mul_assoc A, Nat.mul_add (A * 19)]
    have expand : A * rem + ((A * 19) * t + (A * 19) * 2 ^ (betaW w + 1)) + rW w + D =
        (A * rem + rW w + D + (A * 19) * t) + 2 ^ (betaW w + 1) * (A * 19) := by ac_rfl
    rw [expand, eq, Nat.mul_add]
  refine ⟨x, 2 * U - 1, ?_, ?_, realize (by unfold OddN; omega) hpos ?_⟩
  · unfold x; have : 0 < 2 ^ (betaW w + 1) := Nat.pow_pos (by decide); omega
  · unfold x; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem]
  · change A * x + rW w = D * (2 * U - 1)
    have nn : D ≤ D * (2 * U) := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.pow_succ, Nat.mul_assoc] at ee
    change A * x + rW w + D = D * (2 * U) at ee
    rw [Nat.mul_sub, Nat.mul_one]
    omega

/-! ## 5. New genuine 2-state mod-19 cover (price 47/76 < 2/3) -/

inductive M2State where
  | s0  -- 76 * y = 47 * x - 33  (price 47/76 < 2/3)
  | s1  -- 19 * y = 47 * x - 14  (shifted clock: +2 gap debt)
  deriving DecidableEq

def M2State.next : M2State → Block → M2State
  | _, .low => .s0
  | _, .high8 => .s1
  | _, .high9 => .s1

def M2State.word : M2State → Block → List Nat
  | .s0, .low => [1, 1, 2]
  | .s0, .high8 => [2, 5, 1]
  | .s0, .high9 => [2, 6, 1]
  | .s1, .low => [3, 1, 2]
  | .s1, .high8 => [4, 5, 1]
  | .s1, .high9 => [4, 6, 1]

def M2Locked : M2State → Nat → Nat → Prop
  | .s0, x, y => (76 : Int) * y = 47 * x - 33
  | .s1, x, y => (19 : Int) * y = 47 * x - 14

def M2Word : M2State → List Block → List Nat
  | _, [] => []
  | st, b :: bs => st.word b ++ M2Word (st.next b) bs

def M2EndState : M2State → List Block → M2State
  | st, [] => st
  | st, b :: bs => M2EndState (st.next b) bs

private theorem m2Entry (st : M2State) {x : Nat} (h8 : x % 8 = 3) (h19 : x % 19 = 10) :
    ∃ y, OddN y ∧ 0 < y ∧ M2Locked st x y := by
  have h152 : x % 152 = 67 := by omega
  let t := x / 152
  have hx : x = 67 + 152 * t := by omega
  cases st
  · refine ⟨41 + 94 * t, by unfold OddN; omega, by omega, ?_⟩
    change (76 : Int) * ((41 + 94 * t : Nat) : Int) = 47 * (x : Int) - 33
    omega
  · refine ⟨165 + 376 * t, by unfold OddN; omega, by omega, ?_⟩
    change (19 : Int) * ((165 + 376 * t : Nat) : Int) = 47 * (x : Int) - 14
    omega

private theorem p2_1 : 2 ^ 1 = 2 := rfl
private theorem p2_2 : 2 ^ 2 = 4 := rfl
private theorem p2_3 : 2 ^ 3 = 8 := rfl
private theorem p2_4 : 2 ^ 4 = 16 := rfl
private theorem p2_6 : 2 ^ 6 = 64 := by rw [show (6 : Nat) = 3 + 3 by rfl, Nat.pow_add, p2_3]
private theorem p2_7 : 2 ^ 7 = 128 := by rw [show (7 : Nat) = 6 + 1 by rfl, Nat.pow_add, p2_6, p2_1]
private theorem p2_8 : 2 ^ 8 = 256 := by rw [show (8 : Nat) = 4 + 4 by rfl, Nat.pow_add, p2_4]
private theorem p2_9 : 2 ^ 9 = 512 := by rw [show (9 : Nat) = 8 + 1 by rfl, Nat.pow_add, p2_8, p2_1]
private theorem p2_10 : 2 ^ 10 = 1024 := by rw [show (10 : Nat) = 9 + 1 by rfl, Nat.pow_add, p2_9, p2_1]
private theorem p2_11 : 2 ^ 11 = 2048 := by rw [show (11 : Nat) = 10 + 1 by rfl, Nat.pow_add, p2_10, p2_1]

private theorem wordEq_three {a b c x X : Nat} (h : Run x [a, b, c] X) :
    27 * x + (9 + 3 * 2 ^ a + 2 ^ (a + b)) = 2 ^ (a + b + c) * X := by
  have eq := wordEq h
  have hlen : [a, b, c].length = 3 := rfl
  have hbeta : betaW [a, b, c] = a + b + c := by simp [betaW, Nat.add_assoc]
  have hrw : rW [a, b, c] = 9 + 3 * 2 ^ a + 2 ^ (a + b) := by
    simp only [rW, List.length_cons, List.length_nil, Nat.pow_zero, Nat.pow_one,
               Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.pow_add]
    grind
  rw [hlen, hbeta, hrw] at eq
  have h27 : 3 ^ 3 = 27 := rfl
  rw [h27] at eq
  exact eq

private theorem realize_three {a b c x X : Nat} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (oX : OddN X) (h : 27 * x + (9 + 3 * 2 ^ a + 2 ^ (a + b)) = 2 ^ (a + b + c) * X) :
    Run x [a, b, c] X := by
  apply realize oX
  · intro e he; simp at he; rcases he with rfl | rfl | rfl <;> assumption
  · have hlen : [a, b, c].length = 3 := rfl
    have hbeta : betaW [a, b, c] = a + b + c := by simp [betaW, Nat.add_assoc]
    have hrw : rW [a, b, c] = 9 + 3 * 2 ^ a + 2 ^ (a + b) := by
      simp only [rW, List.length_cons, List.length_nil, Nat.pow_zero, Nat.pow_one,
                 Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.pow_add]
      grind
    rw [hlen, hbeta, hrw]
    have h27 : 3 ^ 3 = 27 := rfl
    rw [h27]
    exact h

private theorem blockResidue19 {b : Block} {x X : Nat} (h : Run x b.word X) :
    x % 8 = 3 ∧ (x % 19 = 10 → X % 19 = 10) := by
  have mod19_step : ∀ {c : Nat}, c % 19 ≠ 0 → 27 * x + (15 + 2 * c) = 4 * c * X →
      x % 19 = 10 → X % 19 = 10 := by
    intro c hc eq hx
    have h1 : (4 * c * X) % 19 = (27 * x + (15 + 2 * c)) % 19 := congrArg (· % 19) eq.symm
    have h2 : (4 * c * X) % 19 = ((4 * (c % 19)) % 19 * (X % 19)) % 19 := by
      rw [Nat.mul_mod, Nat.mul_mod 4 c]
    have h3 : (27 * x + (15 + 2 * c)) % 19 = (2 * (c % 19) + 19) % 19 := by
      rw [Nat.add_mod, Nat.mul_mod 27 x, hx, Nat.add_mod 15, Nat.mul_mod 2 c]
      have : c % 19 < 19 := Nat.mod_lt c (by decide)
      omega
    have h4 : ((4 * (c % 19)) % 19 * (X % 19)) % 19 = (2 * (c % 19)) % 19 := by
      rw [← h2, h1, h3, Nat.add_mod_right]
    have hlt1 : c % 19 < 19 := Nat.mod_lt c (by decide)
    have hlt2 : X % 19 < 19 := Nat.mod_lt X (by decide)
    have hfin : ∀ (a b : Fin 19), a.val ≠ 0 →
        ((4 * a.val) % 19 * b.val) % 19 = (2 * a.val) % 19 → b.val = 10 := by decide
    exact hfin ⟨c % 19, hlt1⟩ ⟨X % 19, hlt2⟩ hc h4
  cases b <;> simp only [Block.word] at h
  · have h1 := wordEq_three h; clear h
    rw [show (1 + 2 : Nat) = 3 by rfl, show (3 + 1 : Nat) = 4 by rfl, p2_1, p2_3, p2_4] at h1
    have h2 : 27 * x + (15 + 2 * 4) = 4 * 4 * X := by grind
    exact ⟨by omega, mod19_step (by decide) h2⟩
  · have h1 := wordEq_three h; clear h
    rw [show (1 + 8 : Nat) = 9 by rfl, show (9 + 1 : Nat) = 10 by rfl, p2_1, p2_9, p2_10] at h1
    have h2 : 27 * x + (15 + 2 * 256) = 4 * 256 * X := by grind
    exact ⟨by omega, mod19_step (by decide) h2⟩
  · have h1 := wordEq_three h; clear h
    rw [show (1 + 9 : Nat) = 10 by rfl, show (10 + 1 : Nat) = 11 by rfl, p2_1, p2_10, p2_11] at h1
    have h2 : 27 * x + (15 + 2 * 512) = 4 * 512 * X := by grind
    exact ⟨by omega, mod19_step (by decide) h2⟩

private theorem m2Step {st : M2State} {b : Block} {x y X Y : Nat}
    (h : Run x b.word X) (hl : M2Locked st x y) (hr : M2Locked (st.next b) X Y)
    (oY : OddN Y) : Run y (st.word b) Y := by
  cases st <;> cases b <;> simp only [Block.word] at h <;> simp only [M2State.word]
  · have he := wordEq_three h; clear h
    rw [show (1 + 2 : Nat) = 3 by rfl, show (3 + 1 : Nat) = 4 by rfl, p2_1, p2_3, p2_4] at he
    apply realize_three (by decide) (by decide) (by decide) oY
    rw [show (1 + 1 : Nat) = 2 by rfl, show (2 + 2 : Nat) = 4 by rfl, p2_1, p2_2, p2_4]
    change (76 : Int) * y = 47 * x - 33 at hl
    change (76 : Int) * Y = 47 * X - 33 at hr
    grind
  · have he := wordEq_three h; clear h
    rw [show (1 + 8 : Nat) = 9 by rfl, show (9 + 1 : Nat) = 10 by rfl, p2_1, p2_9, p2_10] at he
    apply realize_three (by decide) (by decide) (by decide) oY
    rw [show (2 + 5 : Nat) = 7 by rfl, show (7 + 1 : Nat) = 8 by rfl, p2_2, p2_7, p2_8]
    change (76 : Int) * y = 47 * x - 33 at hl
    change (19 : Int) * Y = 47 * X - 14 at hr
    grind
  · have he := wordEq_three h; clear h
    rw [show (1 + 9 : Nat) = 10 by rfl, show (10 + 1 : Nat) = 11 by rfl, p2_1, p2_10, p2_11] at he
    apply realize_three (by decide) (by decide) (by decide) oY
    rw [show (2 + 6 : Nat) = 8 by rfl, show (8 + 1 : Nat) = 9 by rfl, p2_2, p2_8, p2_9]
    change (76 : Int) * y = 47 * x - 33 at hl
    change (19 : Int) * Y = 47 * X - 14 at hr
    grind
  · have he := wordEq_three h; clear h
    rw [show (1 + 2 : Nat) = 3 by rfl, show (3 + 1 : Nat) = 4 by rfl, p2_1, p2_3, p2_4] at he
    apply realize_three (by decide) (by decide) (by decide) oY
    rw [show (3 + 1 : Nat) = 4 by rfl, show (4 + 2 : Nat) = 6 by rfl, p2_3, p2_4, p2_6]
    change (19 : Int) * y = 47 * x - 14 at hl
    change (76 : Int) * Y = 47 * X - 33 at hr
    grind
  · have he := wordEq_three h; clear h
    rw [show (1 + 8 : Nat) = 9 by rfl, show (9 + 1 : Nat) = 10 by rfl, p2_1, p2_9, p2_10] at he
    apply realize_three (by decide) (by decide) (by decide) oY
    rw [show (4 + 5 : Nat) = 9 by rfl, show (9 + 1 : Nat) = 10 by rfl, p2_4, p2_9, p2_10]
    change (19 : Int) * y = 47 * x - 14 at hl
    change (19 : Int) * Y = 47 * X - 14 at hr
    grind
  · have he := wordEq_three h; clear h
    rw [show (1 + 9 : Nat) = 10 by rfl, show (10 + 1 : Nat) = 11 by rfl, p2_1, p2_10, p2_11] at he
    apply realize_three (by decide) (by decide) (by decide) oY
    rw [show (4 + 6 : Nat) = 10 by rfl, show (10 + 1 : Nat) = 11 by rfl, p2_4, p2_10, p2_11]
    change (19 : Int) * y = 47 * x - 14 at hl
    change (19 : Int) * Y = 47 * X - 14 at hr
    grind

private theorem m2Visit (st : M2State) (bs : List Block) {x X Z : Nat}
    (host : Run x (hostWord bs) X) (after : Run X Block.low.word Z) (h19 : x % 19 = 10) :
    ∃ y Y, OddN y ∧ 0 < y ∧ OddN Y ∧ 0 < Y ∧
      M2Locked st x y ∧ M2Locked (M2EndState st bs) X Y ∧ Run y (M2Word st bs) Y := by
  induction bs generalizing st x with
  | nil =>
    obtain ⟨rfl, _⟩ := host
    have h8 := (blockResidue19 after).1
    obtain ⟨y, oy, py, ly⟩ := m2Entry st h8 h19
    exact ⟨y, y, oy, py, oy, py, ly, ly, ⟨rfl, oy⟩⟩
  | cons b bs ih =>
    change Run x (b.word ++ hostWord bs) X at host
    obtain ⟨U, first, rest⟩ := splitRun host
    obtain ⟨h8, h19'⟩ := blockResidue19 first
    obtain ⟨u, Y, ou, _, oY, pY, ul, Yl, ur⟩ := ih (st.next b) rest (h19' h19)
    obtain ⟨y, oy, py, yl⟩ := m2Entry st h8 h19
    exact ⟨y, Y, oy, py, oY, pY, yl, Yl, runJoin (m2Step first yl ul ou) ur⟩

/-- For EVERY finite block word `bs` over `{L, H8, H9}`, the new 2-state mod-19 cover
    `(76, 47, -33) ↔ (19, 47, -14)` realizes on a positive odd host `x` with `0 < y < x`,
    `76*y = 47*x - 33`, and `¬ syrStep y 1 x`. -/
theorem newTwoStateMod19Cover_47_76 (bs : List Block) :
    ∃ x y X Y : Nat, 0 < y ∧ y < x ∧
      Run x (hostWord bs) X ∧ Run y (M2Word .s0 bs) Y ∧
      M2Locked .s0 x y ∧ M2Locked (M2EndState .s0 bs) X Y ∧
      ¬ syrStep y 1 x := by
  obtain ⟨x, Z, _, h19, run⟩ := arbitraryMod19_survives_anyFiniteBlockWord (bs ++ [.low]) 10 (by decide)
  have hword : hostWord (bs ++ [.low]) = hostWord bs ++ Block.low.word := by
    simp [hostWord]
  rw [hword] at run
  obtain ⟨X, hr, after⟩ := splitRun run
  obtain ⟨y, Y, _, py, _, _, ly, lY, vr⟩ := m2Visit .s0 bs hr after h19
  have hlt : y < x := by
    change (76 : Int) * y = 47 * x - 33 at ly
    omega
  have hsep : ¬ syrStep y 1 x := by
    rintro ⟨_, _, _, hs⟩
    change (76 : Int) * y = 47 * x - 33 at ly
    omega
  exact ⟨x, y, X, Y, py, hlt, hr, vr, ly, lY, hsep⟩

/-! ## 6. Exact No-Merge Theorem for Bounded-Score Inhomogeneous Mod-19 Rides -/

structure Orbit where
  x : Nat → Nat
  e : Nat → Nat
  B : Nat → Nat
  odd : ∀ i, x i % 2 = 1
  gap : ∀ i, 0 < e i
  step : ∀ i, 3 * x i + 1 = 2 ^ e i * x (i + 1)
  base : B 0 = 0
  accum : ∀ i, B (i + 1) = B i + e i

def raw (X : Orbit) (i : Nat) : Nat := 2 ^ X.B i * X.x i
def BoundedRaw (X : Orbit) : Prop := ∃ K : Nat, ∀ i, raw X i ≤ K * 3 ^ i
def Escapes (X : Orbit) : Prop := ∀ M : Nat, ∃ n, ∀ i, n ≤ i → M < X.x i

private theorem rawStep (X : Orbit) (i : Nat) :
    raw X (i + 1) = 3 * raw X i + 2 ^ X.B i := by
  unfold raw
  rw [X.accum, Nat.pow_add, Nat.mul_assoc, ← X.step i, Nat.mul_add, Nat.mul_one,
      Nat.mul_left_comm _ 3]

private theorem rawMono {X : Orbit} {a b n i : Nat} (h : a * 3 ^ n ≤ b * raw X n) (hi : n ≤ i) :
    a * 3 ^ i ≤ b * raw X i := by
  induction hi with
  | refl => exact h
  | @step i _ ih =>
    rw [Nat.pow_succ, rawStep, Nat.mul_add]
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    calc
      _ = 3 * (a * 3 ^ i) := by ac_rfl
      _ ≤ 3 * (b * raw X i) := Nat.mul_le_mul_left _ ih
      _ = _ := by ac_rfl

private theorem peak (f : Nat → Prop) (hf : f 0) (u : Nat) :
    ∃ k, f k ∧ k ≤ u ∧ ∀ t, f t → t ≤ u → t ≤ k := by
  induction u with
  | zero => exact ⟨0, hf, Nat.le_refl _, fun _ _ h => h⟩
  | succ u ih =>
    by_cases h : f (u + 1)
    · exact ⟨u + 1, h, Nat.le_refl _, fun _ _ ht => ht⟩
    · obtain ⟨k, hk, hu, hm⟩ := ih
      refine ⟨k, hk, by omega, ?_⟩
      intro t ht htu
      have ne : t ≠ u + 1 := fun he => h (he ▸ ht)
      exact hm t ht (by omega)

private theorem boundedRawEscapes {X : Orbit} (fin : BoundedRaw X) : Escapes X := by
  obtain ⟨K, hK⟩ := fin
  intro M
  let Q := 3 * (M + 1)
  let f := fun k : Nat => ∃ i : Nat, k * 3 ^ i ≤ Q * raw X i
  have bound : ∀ k, f k → k ≤ Q * K := by
    rintro k ⟨i, hi⟩
    have g := Nat.le_trans hi (Nat.mul_le_mul_left Q (hK i))
    rw [← Nat.mul_assoc] at g
    exact Nat.le_of_mul_le_mul_right g (Nat.pow_pos (by decide))
  obtain ⟨k, ⟨n, hn⟩, _, hm⟩ := peak f ⟨0, by simp⟩ (Q * K)
  refine ⟨n, ?_⟩
  intro i hi
  apply Nat.lt_of_not_ge
  intro small
  have init : 1 * 3 ^ 0 ≤ 1 * raw X 0 := by
    have h := X.odd 0
    simp only [raw, X.base, Nat.pow_zero, Nat.one_mul]; omega
  have lo := rawMono init (Nat.zero_le i)
  rw [Nat.one_mul, Nat.one_mul] at lo
  have inc : 3 ^ (i + 1) ≤ Q * 2 ^ X.B i := by
    calc
      _ = 3 * 3 ^ i := Nat.pow_succ'
      _ ≤ 3 * raw X i := Nat.mul_le_mul_left 3 lo
      _ ≤ 3 * (2 ^ X.B i * (M + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by unfold Q; ac_rfl
  have fk : f (k + 1) := by
    refine ⟨i + 1, ?_⟩
    rw [Nat.add_mul, Nat.one_mul, rawStep, Nat.mul_add Q]
    apply Nat.add_le_add _ inc
    calc
      _ = 3 * (k * 3 ^ i) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ 3 * (Q * raw X i) := Nat.mul_le_mul_left 3 (rawMono hn hi)
      _ = _ := by ac_rfl
  have := hm _ fk (bound _ fk)
  omega

/-- Deterministic Syracuse step: equality of odd inputs forces identical exponent and next odd state. -/
private theorem orbitMergeTail {X Y : Orbit} {i0 j0 : Nat} (hm : X.x i0 = Y.x j0) :
    ∀ u, X.x (i0 + u) = Y.x (j0 + u) ∧
      X.B (i0 + u) + Y.B j0 = Y.B (j0 + u) + X.B i0 := by
  intro u
  induction u with
  | zero => simp [hm, Nat.add_comm]
  | succ u ih =>
    obtain ⟨hx, hB⟩ := ih
    have sX := X.step (i0 + u)
    have sY := Y.step (j0 + u)
    rw [hx] at sX
    have heq : 2 ^ X.e (i0 + u) * X.x (i0 + u + 1) = 2 ^ Y.e (j0 + u) * Y.x (j0 + u + 1) :=
      sX.symm.trans sY
    have he : X.e (i0 + u) = Y.e (j0 + u) := by
      have le_of : ∀ {a b x y : Nat}, y % 2 = 1 → 2 ^ a * x = 2 ^ b * y → a ≤ b := by
        intro a b x y oy eq
        apply Classical.byContradiction
        intro hgt
        have h1 : 1 ≤ a - b := by omega
        have hd : 2 ^ (a - b) ∣ y := by
          have : 2 ^ b * (2 ^ (a - b) * x) = 2 ^ b * y := by
            rw [← Nat.mul_assoc, ← Nat.pow_add, show b + (a - b) = a by omega, eq]
          have := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 2)) this
          exact ⟨x, this.symm⟩
        have h2 : 2 ∣ y := Nat.dvd_trans (Nat.pow_dvd_pow 2 h1) hd
        omega
      exact Nat.le_antisymm (le_of (Y.odd _) heq) (le_of (X.odd _) heq.symm)
    have hxn : X.x (i0 + u + 1) = Y.x (j0 + u + 1) := by
      rw [he] at heq
      exact Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 2)) heq
    refine ⟨by simpa [Nat.add_assoc] using hxn, ?_⟩
    rw [show i0 + (u + 1) = (i0 + u) + 1 by omega, show j0 + (u + 1) = (j0 + u) + 1 by omega,
        X.accum, Y.accum, he]
    omega

/-- Cofinal inhomogeneous affine ride with global price `P / C` and bounded additive error `Smax`.
    The lock coefficients may vary at the cofinal pairs of indices. -/
def InhomRide (X Y : Orbit) (P C Smax : Nat) : Prop :=
  ∀ n, ∃ i j p c : Nat, ∃ s : Int,
    n ≤ i ∧ n ≤ j ∧ 0 < p ∧ 0 < c ∧ s.natAbs ≤ Smax ∧
    (c : Int) * (Y.x j : Int) = (p : Int) * (X.x i : Int) + s ∧
    C * 2 ^ Y.B j * 3 ^ i * p = P * 2 ^ X.B i * 3 ^ j * c

private theorem rawCauchy {X : Orbit} (fin : BoundedRaw X) (D : Nat) :
    ∃ N, ∀ a b, N ≤ a → N ≤ b → D * raw X a * 3 ^ b ≤ (D * raw X b + 3 ^ b) * 3 ^ a := by
  obtain ⟨K, hK⟩ := fin
  let f := fun k : Nat => ∃ i : Nat, k * 3 ^ i ≤ D * raw X i
  have bound : ∀ k, f k → k ≤ D * K := by
    rintro k ⟨i, hi⟩
    have g := Nat.le_trans hi (Nat.mul_le_mul_left D (hK i))
    rw [← Nat.mul_assoc] at g
    exact Nat.le_of_mul_le_mul_right g (Nat.pow_pos (by decide))
  obtain ⟨k, ⟨N, hN⟩, _, hm⟩ := peak f ⟨0, by simp⟩ (D * K)
  refine ⟨N, ?_⟩
  intro a b ha hb
  have hlo : k * 3 ^ b ≤ D * raw X b := rawMono hN hb
  have hhi : D * raw X a < (k + 1) * 3 ^ a := by
    apply Nat.lt_of_not_ge
    intro hge
    have hfk : f (k + 1) := ⟨a, hge⟩
    have := hm (k + 1) hfk (bound _ hfk)
    omega
  have h1 : D * raw X a * 3 ^ b ≤ (k + 1) * 3 ^ a * 3 ^ b :=
    Nat.mul_le_mul_right _ (Nat.le_of_lt hhi)
  have h2 : (k + 1) * 3 ^ a * 3 ^ b = (k * 3 ^ b + 3 ^ b) * 3 ^ a := by grind
  have h3 : (k * 3 ^ b + 3 ^ b) * 3 ^ a ≤ (D * raw X b + 3 ^ b) * 3 ^ a :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right hlo _)
  exact Nat.le_trans h1 (h2 ▸ h3)

/-- Exact Ratio Uniqueness Under Merge:
    If `X` has `BoundedRaw X`, `(X, Y)` admits an `InhomRide X Y P C Smax`,
    AND `X.x i0 = Y.x j0` (the orbits merge!), then `P / C` MUST be a pure `{2, 3}`-ratio:
    `P * (2^(X.B i0) * 3^j0) = (2^(Y.B j0) * 3^i0) * C`. -/
theorem inhomRide_merge_forces_dyadic3_ratio {X Y : Orbit} {P C Smax i0 j0 : Nat}
    (hP : 0 < P) (hC : 0 < C) (fin : BoundedRaw X)
    (ride : InhomRide X Y P C Smax) (hm : X.x i0 = Y.x j0) :
    P * (2 ^ X.B i0 * 3 ^ j0) = (2 ^ Y.B j0 * 3 ^ i0) * C := by
  let P' := 2 ^ Y.B j0 * 3 ^ i0
  let C' := 2 ^ X.B i0 * 3 ^ j0
  have hP' : 0 < P' := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hC' : 0 < C' := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have htail : ∀ u, C' * raw Y (j0 + u) * 3 ^ (i0 + u) = P' * raw X (i0 + u) * 3 ^ (j0 + u) := by
    intro u
    obtain ⟨hxu, hBu⟩ := orbitMergeTail hm u
    unfold raw C' P'
    have hpow2 : 2 ^ X.B i0 * 2 ^ Y.B (j0 + u) = 2 ^ Y.B j0 * 2 ^ X.B (i0 + u) := by
      rw [← Nat.pow_add, ← Nat.pow_add, Nat.add_comm (X.B i0), ← hBu, Nat.add_comm (Y.B j0)]
    have hpow3 : 3 ^ j0 * 3 ^ (i0 + u) = 3 ^ i0 * 3 ^ (j0 + u) := by
      rw [← Nat.pow_add, ← Nat.pow_add, show j0 + (i0 + u) = i0 + (j0 + u) by omega]
    calc
      2 ^ X.B i0 * 3 ^ j0 * (2 ^ Y.B (j0 + u) * Y.x (j0 + u)) * 3 ^ (i0 + u)
          = (2 ^ X.B i0 * 2 ^ Y.B (j0 + u)) * (3 ^ j0 * 3 ^ (i0 + u)) * Y.x (j0 + u) := by ac_rfl
      _ = (2 ^ Y.B j0 * 2 ^ X.B (i0 + u)) * (3 ^ i0 * 3 ^ (j0 + u)) * X.x (i0 + u) := by
          rw [hpow2, hpow3, hxu]
      _ = _ := by ac_rfl
  apply Classical.byContradiction
  intro hne
  let D := 4 * (P * C' + P' * C)
  have hD : 0 < D := by unfold D; have := Nat.mul_pos hP hC'; omega
  obtain ⟨N0, hCauchy⟩ := rawCauchy fin D
  obtain ⟨N1, hEsc⟩ := boundedRawEscapes fin (D * Smax)
  let N := max (max N0 N1) (max i0 j0) + i0 + j0
  obtain ⟨i, j, p, c, s, hi, hj, hp, hc, hs, hlock, hclk⟩ := ride N
  have hj0 : j0 ≤ j := by omega
  let u := j - j0
  have hju : j0 + u = j := by omega
  let a := i0 + u
  have haN : N0 ≤ a := by omega
  have hiN : N0 ≤ i := by omega
  have hiEsc : D * Smax < X.x i := hEsc i (by omega)
  have hride_eq : ((C * raw Y j * 3 ^ i * p : Nat) : Int) =
      ((P * raw X i * 3 ^ j * p : Nat) : Int) + ((P * 2 ^ X.B i * 3 ^ j : Nat) : Int) * s := by
    have h1 : ((C * 2 ^ Y.B j * 3 ^ i : Nat) : Int) * ((c : Int) * (Y.x j : Int)) =
        ((C * 2 ^ Y.B j * 3 ^ i : Nat) : Int) * ((p : Int) * (X.x i : Int) + s) :=
      congrArg (fun z => ((C * 2 ^ Y.B j * 3 ^ i : Nat) : Int) * z) hlock
    rw [Int.mul_add] at h1
    have hl : ((C * 2 ^ Y.B j * 3 ^ i : Nat) : Int) * ((c : Int) * (Y.x j : Int)) =
        ((C * raw Y j * 3 ^ i : Nat) : Int) * (c : Int) := by
      unfold raw; simp only [Int.natCast_mul]; ac_rfl
    have hr1 : ((C * 2 ^ Y.B j * 3 ^ i : Nat) : Int) * ((p : Int) * (X.x i : Int)) =
        ((C * 2 ^ Y.B j * 3 ^ i * p : Nat) : Int) * (X.x i : Int) := by
      simp only [Int.natCast_mul]; ac_rfl
    rw [hl, hr1, hclk] at h1
    have hr2 : ((P * 2 ^ X.B i * 3 ^ j * c : Nat) : Int) * (X.x i : Int) =
        ((P * raw X i * 3 ^ j : Nat) : Int) * (c : Int) := by
      unfold raw; simp only [Int.natCast_mul]; ac_rfl
    rw [hr2] at h1
    have h2 := congrArg (fun z => z * (p : Int)) h1
    rw [Int.add_mul] at h2
    have hm_s : ((C * 2 ^ Y.B j * 3 ^ i : Nat) : Int) * s * (p : Int) =
        ((C * 2 ^ Y.B j * 3 ^ i * p : Nat) : Int) * s := by
      simp only [Int.natCast_mul]; ac_rfl
    rw [hm_s, hclk] at h2
    have hmul_c : ((C * raw Y j * 3 ^ i * p : Nat) : Int) * (c : Int) =
        (((P * raw X i * 3 ^ j * p : Nat) : Int) + ((P * 2 ^ X.B i * 3 ^ j : Nat) : Int) * s) * (c : Int) := by
      have l1 : ((C * raw Y j * 3 ^ i : Nat) : Int) * (c : Int) * (p : Int) =
          ((C * raw Y j * 3 ^ i * p : Nat) : Int) * (c : Int) := by
        simp only [Int.natCast_mul]; ac_rfl
      have r1 : ((P * raw X i * 3 ^ j : Nat) : Int) * (c : Int) * (p : Int) +
          ((P * 2 ^ X.B i * 3 ^ j * c : Nat) : Int) * s =
          (((P * raw X i * 3 ^ j * p : Nat) : Int) + ((P * 2 ^ X.B i * 3 ^ j : Nat) : Int) * s) * (c : Int) := by
        simp only [Int.natCast_mul]; grind
      rw [← l1, h2, r1]
    exact Int.eq_of_mul_eq_mul_right (by omega : (c : Int) ≠ 0) hmul_c
  have htail_u : C' * raw Y j * 3 ^ a = P' * raw X a * 3 ^ j := by
    simpa only [hju, a] using htail u
  have hbridge : ((P' * C * raw X a * 3 ^ i * p : Nat) : Int) =
      ((P * C' * raw X i * 3 ^ a * p : Nat) : Int) + ((P * C' * 2 ^ X.B i * 3 ^ a : Nat) : Int) * s := by
    have h1 := congrArg (fun z => ((C' * 3 ^ a : Nat) : Int) * z) hride_eq
    rw [Int.mul_add] at h1
    have hL : ((C' * 3 ^ a : Nat) : Int) * ((C * raw Y j * 3 ^ i * p : Nat) : Int) =
        ((P' * C * raw X a * 3 ^ i * p : Nat) : Int) * ((3 ^ j : Nat) : Int) := by
      have : C' * 3 ^ a * (C * raw Y j * 3 ^ i * p) =
          C * (C' * raw Y j * 3 ^ a) * 3 ^ i * p := by ac_rfl
      rw [← Int.natCast_mul, this, htail_u]
      have : C * (P' * raw X a * 3 ^ j) * 3 ^ i * p =
          (P' * C * raw X a * 3 ^ i * p) * 3 ^ j := by ac_rfl
      rw [this, Int.natCast_mul]
    have hR : ((C' * 3 ^ a : Nat) : Int) * ((P * raw X i * 3 ^ j * p : Nat) : Int) +
        ((C' * 3 ^ a : Nat) : Int) * (((P * 2 ^ X.B i * 3 ^ j : Nat) : Int) * s) =
        (((P * C' * raw X i * 3 ^ a * p : Nat) : Int) +
          ((P * C' * 2 ^ X.B i * 3 ^ a : Nat) : Int) * s) * ((3 ^ j : Nat) : Int) := by
      simp only [Int.natCast_mul]; grind
    rw [hL, hR] at h1
    have h3j : ((3 ^ j : Nat) : Int) ≠ 0 := by
      have := Nat.pow_pos (n := j) (by decide : 0 < 3); omega
    exact Int.eq_of_mul_eq_mul_right h3j h1
  have hserr : (P * C' * 2 ^ X.B i * 3 ^ a * s.natAbs) * D ≤ P * C' * raw X i * 3 ^ a := by
    have h1 : s.natAbs * D ≤ X.x i := by
      have := Nat.mul_le_mul_left D hs; rw [Nat.mul_comm] at this; omega
    unfold raw
    calc
      P * C' * 2 ^ X.B i * 3 ^ a * s.natAbs * D
          = (P * C' * 2 ^ X.B i * 3 ^ a) * (s.natAbs * D) := by ac_rfl
      _ ≤ (P * C' * 2 ^ X.B i * 3 ^ a) * X.x i := Nat.mul_le_mul_left _ h1
      _ = _ := by ac_rfl
  have hraw_ge : ∀ t, 3 ^ t ≤ raw X t := by
    intro t
    have h0 : 1 * 3 ^ 0 ≤ 1 * raw X 0 := by
      have := X.odd 0; unfold raw; rw [X.base]; simp; omega
    simpa using rawMono h0 (Nat.zero_le t)
  have hc1 := hCauchy a i haN hiN
  have hc2 := hCauchy i a hiN haN
  have hXai_pos : 0 < raw X a * 3 ^ i * p :=
    Nat.mul_pos (Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (hraw_ge a))
      (Nat.pow_pos (by decide))) hp
  have hXia_pos : 0 < raw X i * 3 ^ a * p :=
    Nat.mul_pos (Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (hraw_ge i))
      (Nat.pow_pos (by decide))) hp
  have hs_abs_le : ((P * C' * 2 ^ X.B i * 3 ^ a : Nat) : Int) * s * (D : Int) ≤
      ((P * C' * raw X i * 3 ^ a * p : Nat) : Int) ∧
      -(((P * C' * raw X i * 3 ^ a * p : Nat) : Int)) ≤ ((P * C' * 2 ^ X.B i * 3 ^ a : Nat) : Int) * s * (D : Int) := by
    have hsn : -(s.natAbs : Int) ≤ s ∧ s ≤ (s.natAbs : Int) := by omega
    have hnn : (0 : Int) ≤ ((P * C' * 2 ^ X.B i * 3 ^ a : Nat) : Int) := Int.natCast_nonneg _
    have hDnn : (0 : Int) ≤ (D : Int) := Int.natCast_nonneg _
    have hbound : ((P * C' * 2 ^ X.B i * 3 ^ a * s.natAbs * D : Nat) : Int) ≤
        ((P * C' * raw X i * 3 ^ a * p : Nat) : Int) := by
      have hp1 : P * C' * raw X i * 3 ^ a ≤ P * C' * raw X i * 3 ^ a * p :=
        Nat.le_mul_of_pos_right _ hp
      exact Int.ofNat_le.mpr (Nat.le_trans hserr hp1)
    constructor
    · have h1 := Int.mul_le_mul_of_nonneg_left hsn.2 hnn
      have h2 := Int.mul_le_mul_of_nonneg_right h1 hDnn
      have heq : ((P * C' * 2 ^ X.B i * 3 ^ a : Nat) : Int) * (s.natAbs : Int) * (D : Int) =
          ((P * C' * 2 ^ X.B i * 3 ^ a * s.natAbs * D : Nat) : Int) := by
        simp only [Int.natCast_mul]
      omega
    · have h1 := Int.mul_le_mul_of_nonneg_left hsn.1 hnn
      have h2 := Int.mul_le_mul_of_nonneg_right h1 hDnn
      have heq : ((P * C' * 2 ^ X.B i * 3 ^ a : Nat) : Int) * -(s.natAbs : Int) * (D : Int) =
          -(((P * C' * 2 ^ X.B i * 3 ^ a * s.natAbs * D : Nat) : Int)) := by
        simp only [Int.natCast_mul]; grind
      omega
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : D * raw X i * 3 ^ a ≤ (D + 1) * raw X a * 3 ^ i := by
      have h1 : 3 ^ a ≤ raw X a := hraw_ge a
      have h2 : (D * raw X a + 3 ^ a) * 3 ^ i ≤ (D * raw X a + raw X a) * 3 ^ i :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_left h1 _)
      have h3 : (D * raw X a + raw X a) * 3 ^ i = (D + 1) * raw X a * 3 ^ i := by grind
      exact Nat.le_trans hc2 (h3 ▸ h2)
    have hD_rhs : D * (P' * C * raw X a * 3 ^ i * p) ≤ (D + 1) * (P * C' * raw X i * 3 ^ a * p) := by
      have h1 := congrArg (fun z => z * (D : Int)) hbridge
      rw [Int.add_mul] at h1
      have h2 := hs_abs_le.1
      have h3 : ((D * (P' * C * raw X a * 3 ^ i * p) : Nat) : Int) ≤
          (((D + 1) * (P * C' * raw X i * 3 ^ a * p) : Nat) : Int) := by
        simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
        grind
      exact Int.ofNat_le.mp h3
    have hD2 : D * D * (P' * C) * (raw X a * 3 ^ i * p) ≤
        (D + 1) * (D + 1) * (P * C') * (raw X a * 3 ^ i * p) := by
      calc
        D * D * (P' * C) * (raw X a * 3 ^ i * p)
            = D * (D * (P' * C * raw X a * 3 ^ i * p)) := by ac_rfl
        _ ≤ D * ((D + 1) * (P * C' * raw X i * 3 ^ a * p)) := Nat.mul_le_mul_left D hD_rhs
        _ = (D + 1) * (P * C' * p) * (D * raw X i * 3 ^ a) := by ac_rfl
        _ ≤ (D + 1) * (P * C' * p) * ((D + 1) * raw X a * 3 ^ i) := Nat.mul_le_mul_left _ hstep
        _ = _ := by ac_rfl
    have hcoef := Nat.le_of_mul_le_mul_right hD2 hXai_pos
    have hPC : 4 * (P * C') < D := by unfold D; have := Nat.mul_pos hP' hC; omega
    have hD8 : 8 ≤ D := by
      unfold D; have := Nat.mul_pos hP hC'; have := Nat.mul_pos hP' hC; omega
    have hgap : P * C' + 1 ≤ P' * C := hlt
    have hcontra : (D + 1) * (D + 1) * (P * C') < D * D * (P' * C) := by
      have h1 : D * D * (P * C') + D * D ≤ D * D * (P' * C) := by
        have := Nat.mul_le_mul_left (D * D) hgap
        rw [Nat.mul_add, Nat.mul_one] at this
        exact this
      have h2 : (D + 1) * (D + 1) * (P * C') = D * D * (P * C') + (2 * D + 1) * (P * C') := by grind
      have h3 : 4 * ((2 * D + 1) * (P * C')) = (2 * D + 1) * (4 * (P * C')) := by ac_rfl
      have h4 : (2 * D + 1) * (4 * (P * C')) < (2 * D + 1) * D :=
        Nat.mul_lt_mul_of_pos_left hPC (by omega)
      have h5 : (2 * D + 1) * D < 4 * (D * D) := by
        have hlt1 : 2 * D + 1 < 4 * D := by omega
        have := Nat.mul_lt_mul_of_pos_right hlt1 hD
        rw [Nat.mul_assoc] at this
        exact this
      omega
    omega
  · have hstep : D * raw X a * 3 ^ i ≤ (D + 1) * raw X i * 3 ^ a := by
      have h1 : 3 ^ i ≤ raw X i := hraw_ge i
      have h2 : (D * raw X i + 3 ^ i) * 3 ^ a ≤ (D * raw X i + raw X i) * 3 ^ a :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_left h1 _)
      have h3 : (D * raw X i + raw X i) * 3 ^ a = (D + 1) * raw X i * 3 ^ a := by grind
      exact Nat.le_trans hc1 (h3 ▸ h2)
    have hD_lhs : (D - 1) * (P * C' * raw X i * 3 ^ a * p) ≤ D * (P' * C * raw X a * 3 ^ i * p) := by
      have h1 := congrArg (fun z => z * (D : Int)) hbridge
      rw [Int.add_mul] at h1
      have h2 := hs_abs_le.2
      have h3 : (((D - 1) * (P * C' * raw X i * 3 ^ a * p) : Nat) : Int) ≤
          ((D * (P' * C * raw X a * 3 ^ i * p) : Nat) : Int) := by
        have hD1 : 1 ≤ D := hD
        rw [Int.natCast_mul, Int.natCast_sub hD1, Int.natCast_one, Int.natCast_mul]
        grind
      exact Int.ofNat_le.mp h3
    have hD2 : D * (D - 1) * (P * C') * (raw X i * 3 ^ a * p) ≤
        D * (D + 1) * (P' * C) * (raw X i * 3 ^ a * p) := by
      calc
        D * (D - 1) * (P * C') * (raw X i * 3 ^ a * p)
            = D * ((D - 1) * (P * C' * raw X i * 3 ^ a * p)) := by ac_rfl
        _ ≤ D * (D * (P' * C * raw X a * 3 ^ i * p)) := Nat.mul_le_mul_left D hD_lhs
        _ = D * (P' * C * p) * (D * raw X a * 3 ^ i) := by ac_rfl
        _ ≤ D * (P' * C * p) * ((D + 1) * raw X i * 3 ^ a) := Nat.mul_le_mul_left _ hstep
        _ = _ := by ac_rfl
    have hcoef := Nat.le_of_mul_le_mul_right hD2 hXia_pos
    have hcoef_assoc : D * ((D - 1) * (P * C')) ≤ D * ((D + 1) * (P' * C)) := by
      simpa only [Nat.mul_assoc] using hcoef
    have hcoef' := Nat.le_of_mul_le_mul_left hcoef_assoc hD
    have hPC' : 4 * (P' * C) < D := by unfold D; have := Nat.mul_pos hP hC'; omega
    have hD8 : 8 ≤ D := by
      unfold D; have := Nat.mul_pos hP hC'; have := Nat.mul_pos hP' hC; omega
    have hgap : P' * C + 1 ≤ P * C' := hgt
    have h1 : (D - 1) * (P' * C + 1) ≤ (D - 1) * (P * C') := Nat.mul_le_mul_left _ hgap
    have h2 : (D - 1) * (P' * C + 1) ≤ (D + 1) * (P' * C) := Nat.le_trans h1 hcoef'
    have h3 : D - 1 ≤ 2 * (P' * C) := by
      have hL : (D - 1) * (P' * C + 1) = (D - 1) * (P' * C) + (D - 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      have hR : (D + 1) * (P' * C) = (D - 1) * (P' * C) + 2 * (P' * C) := by
        have hsub : D + 1 = (D - 1) + 2 := by omega
        rw [hsub, Nat.add_mul]
      omega
    omega

/-- Immediate Corollary: Any `InhomRide X Y P C Smax` with `19 ∣ C`, `¬ (19 ∣ P)`
    on a `BoundedRaw X` host orbit NEVER merges with `X` at ANY step `(i, j)`. -/
theorem inhomRide_noMerge_of_mod19 {X Y : Orbit} {P C Smax : Nat}
    (hP : 0 < P) (hC : 0 < C) (h19C : 19 ∣ C) (h19P : ¬ 19 ∣ P)
    (fin : BoundedRaw X) (ride : InhomRide X Y P C Smax) :
    ∀ i j, X.x i ≠ Y.x j := by
  intro i j hm
  have heq := inhomRide_merge_forces_dyadic3_ratio hP hC fin ride hm
  have hd_rhs : 19 ∣ (2 ^ Y.B j * 3 ^ i) * C := Nat.dvd_mul_left_of_dvd h19C _
  rw [← heq] at hd_rhs
  have hc2 : Nat.Coprime 19 (2 ^ X.B i) := (by decide : Nat.Coprime 19 2).pow_right _
  have hc3 : Nat.Coprime 19 (3 ^ j) := (by decide : Nat.Coprime 19 3).pow_right _
  have hc23 : Nat.Coprime 19 (2 ^ X.B i * 3 ^ j) := hc2.mul_right hc3
  exact h19P (hc23.dvd_of_dvd_mul_right hd_rhs)

#print axioms uniqueMod19_oneStateFixedPoint
#print axioms closed_bijection_inv
#print axioms doubling_from_H8_H9
#print axioms commutator_translation
#print axioms schreierSingleSCC_coprime114
#print axioms schreierMod19_twoOrbits
#print axioms constantSlopeLowerBound
#print axioms arbitraryMod19_survives_anyFiniteBlockWord
#print axioms newTwoStateMod19Cover_47_76
#print axioms inhomRide_merge_forces_dyadic3_ratio
#print axioms inhomRide_noMerge_of_mod19

end GtSchreier
