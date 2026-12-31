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

/-- Exact `1806^j`-chain Hanson/Sylvester `lcm` bound (finite base `1..1806` + one-line
    multinomial `F_1806(h) ≤ C_1806^h`):
    `d_{m * 1806^j}^1805 ≤ C_1806^{m * 1806^j}` (and `C_1806^16 < 2^(25 * 1805)`). -/
theorem hanson_1806_lcm_bound :
  C1806 ^ 16 < 2 ^ (25 * 1805) ∧
  ∀ m j : Nat, 1 ≤ m → m ≤ 1806 →
    let N := m * 1806 ^ j
    lcmUpTo N ^ 1805 ≤ C1806 ^ N
 := by
  sorry
/-- Universal all-`N` Hanson `lcm` bound (`d_N^16 ≤ 2^(25 * N)` for EVERY `N ≥ 1`),
    combining `d_N | d_{floor(N/1806)} * H(N)` (`H(N) ≤ N^4 * C_1806^(N/1806)`) with
    finite base `d_N^2 ≤ 2^(3 * N)` on `1..1,020,000`. -/
theorem hanson_1806_all_N_bound :
  ∀ N : Nat, 1 ≤ N → lcmUpTo N ^ 16 ≤ 2 ^ (25 * N)
 := by
  sorry
-- ============================================================================
-- Round-5 Extension 2: Peak-Killing Kernel `R_7(x)` (`kappa_eff < 13.08 < Rhin 13.3`)
-- ============================================================================

/-- Exact integer capacity base `B_U7 = floor((M_7^8 / 2^1525)^(1/8))` for
    `R_7(x) = [(x-2)^6 (x-3)^7 (x-4)^4]^12 * (7x^2 - 42x + 60)^2 / x^86` (`M_7 = 147 * 2^228`). -/
def B_U7 : Nat := 26200731868212

/-- Zero-float effective slope certificate `kappa_eff = 583 / log_2(B_U7) < 13.08 < 13.10 < Rhin 13.3`. -/
theorem r7_slope_lt_1308 :
  2 ^ 58300 < B_U7 ^ 1308
 := by
  sorry
/-- Baker-free & PNT-free signed Laurent power-gap bound via Hanson `M = 1806` + `R_7(x)`
    holding for EVERY positive integer `q ≥ 1` (`kappa_eff < 13.08`, beating Rhin 1987's `13.3`):
    `U_7(q) = floor(B_U7^q / (12 * (122 * q + 1)))`, `K_7(q) = 583 * q + 16`. -/
theorem r7_peak_killed_power_gap :
  ∀ (w : Word) (q : Nat),
    Valid w → w.length ≤ E w → D w ≠ 0 →
    1 ≤ q →
    w.length ≤ B_U7 ^ q / (12 * (122 * q + 1)) →
    M w ≤ 2 ^ (583 * q + 16) * (D w).natAbs
 := by
  sorry
-- ============================================================================
-- Round-5 Extension 3: Unfloored Overlapping-Chain Theorem & Block-9 Cutoff
-- ============================================================================

/-- Complete unfloored `+1`-induction overlapping-chain period cutoff theorem
    (resolving `critic_entropy_zeroarc` §2.4 & §5: strictly unfloored overlap
    `(C * lamNum^k1 + lamDen^k1) * D(q0) ≤ B_U^q0 * lamDen^k1` ensures
    `C * (lamNum / lamDen)^{kSeq(q+1)} ≤ B_U^q / D(q) - 1 < U(q)` for all `q ≥ q0`). -/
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
  sorry
/-- Block-9 generators `(122)^3` and `(212)^3` for the positive-entropy subshift
    `{(122)^3, (212)^3}*` (`h_top = 1/9 ≈ 0.1111` bits/odd-step). -/
def block9A : Word := [1, 2, 2, 1, 2, 2, 1, 2, 2]
def block9B : Word := [2, 1, 2, 2, 1, 2, 2, 1, 2]

/-- Membership in the block-9 language `{(122)^3, (212)^3}*`. -/
inductive Block9Word : Word → Prop
  | nil : Block9Word []
  | consA {w : Word} : Block9Word w → Block9Word (block9A ++ w)
  | consB {w : Word} : Block9Word w → Block9Word (block9B ++ w)

/-- Combinatorial inclusion: every nonempty word in `{(122)^3, (212)^3}*` satisfies
    `Balanced w 2` (in fact `Balanced w 1`) and `ExpComplexity w 36 1081 1000`
    (since `2 * 1000^9 < 1081^9`). -/
theorem block9_language_inclusion :
  ∀ w : Word, Block9Word w → w ≠ [] →
    Balanced w 2 ∧ ExpComplexity w 36 1081 1000
 := by
  sorry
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
  sorry

/-- Bonus critic lemma: every nonempty word over `{[1,2,2], [2,1,2]}` has no positive `3n+1` cycle
    (exact 3-step transition `32y = 27x + B`, `B ∈ {23, 29}`, forcing `x mod 32 ∈ {11, 25}`
    and max boundary `X ≤ 5 < 11`). -/
inductive Tile122_212 : Word → Prop
  | nil : Tile122_212 []
  | consA {w : Word} : Tile122_212 w → Tile122_212 (1 :: 2 :: 2 :: w)
  | consB {w : Word} : Tile122_212 w → Tile122_212 (2 :: 1 :: 2 :: w)

theorem no_tile122_212_cycle :
    ∀ w : Word, Tile122_212 w → w ≠ [] → ¬ Cycle 1 w := by
  sorry

end SturmianCollision
