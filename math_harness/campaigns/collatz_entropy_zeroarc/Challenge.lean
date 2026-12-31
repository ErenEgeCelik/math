/- Frozen standalone challenge for Campaign #13 (collatz_entropy_zeroarc).
   Pure core `import Init`. 8 target theorems (critic-repaired C=48, lambda=1069/1000 nontrivial cutoff included). -/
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

def Params (L O : Nat) : Prop := 2 ≤ O ∧ O < L ∧ Nat.gcd L O = 1

def mech (L O : Nat) : Word :=
  (List.range O).map fun j => (j + 1) * L / O - j * L / O

def Sturmian (w : Word) (L O : Nat) : Prop :=
  Params L O ∧ ∃ j : Nat, j < O ∧ w = rot (mech L O) j

def Balanced (w : Word) (b : Nat) : Prop :=
  ∀ j r : Nat, j < w.length → r ≤ w.length →
    w.length * E ((rot w j).take r) ≤ E w * r + w.length * b

def ComplexityLE (w : Word) (k bound : Nat) : Prop :=
  ∃ vs : List Word, vs.length ≤ bound ∧
    ∀ j : Nat, j < w.length → (rot w j).take k ∈ vs

def Poly (w : Word) (C degree : Nat) : Prop :=
  ∀ k : Nat, 1 ≤ k → k < w.length → ComplexityLE w k (C * k ^ degree)

-- ============================================================================
-- Round-4 Extension 1: Baker-Free Positive Topological Entropy & Log Discrepancy (A2+)
-- ============================================================================

/-- Exact zero-float exponential factor complexity: `p_w(k) ≤ C * (lamNum / lamDen)^k`. -/
def ExpComplexity (w : Word) (C lamNum lamDen : Nat) : Prop :=
  0 < lamDen ∧
  ∀ k : Nat, 1 ≤ k → k < w.length →
    ∃ vs : List Word, vs.length * lamDen ^ k ≤ C * lamNum ^ k ∧
      ∀ j : Nat, j < w.length → (rot w j).take k ∈ vs

/-- Exact zero-float logarithmic discrepancy: `B_0(w) ≤ b0 + (c0Num / c0Den) * log_2(O)`,
    stated without truncated `Nat` subtraction as `2^(c0Den * b) ≤ 2^(c0Den * b0) * O^c0Num`. -/
def LogBalanced (w : Word) (b0 c0Num c0Den : Nat) : Prop :=
  0 < c0Den ∧
  ∃ b : Nat, Balanced w b ∧
    2 ^ (c0Den * b) ≤ 2 ^ (c0Den * b0) * w.length ^ c0Num

/-- Single-scale bridge upgrading `complexity_gap_bridge` to exponential factor complexity
    and logarithmic discrepancy (`A2+`). -/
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
  sorry
/-- Exact `lcm(1..s)` helper in pure `Init`. -/
def lcmUpTo : Nat → Nat
  | 0 => 1
  | n + 1 => Nat.lcm (lcmUpTo n) (n + 1)

/-- Elementary Chebyshev `d_{30h}` bound with `C_30 = 2^14 * 3^9 * 5^5 = 1007769600000`. -/
theorem chebyshev_30h_lcm_bound :
  ∀ m j : Nat, 1 ≤ m → m ≤ 216 →
    let q := m * 6 ^ j
    lcmUpTo (100 * q) ≤ 1007769600000 ^ (4 * q)
 := by
  sorry
/-- Upgraded Baker-free signed Laurent power-gap bound (`kappa_eff < 15.0` vs Round-3 `52`):
    `U_opt(q) = floor(3830305667^q / (12 * (100*q + 1)))`, `K_opt(q) = 476*q + 16`. -/
theorem optimized_laurent_power_gap :
  ∀ (w : Word) (m j : Nat),
    Valid w → w.length ≤ E w → D w ≠ 0 →
    1 ≤ m → m ≤ 216 →
    let q := m * 6 ^ j
    w.length ≤ 3830305667 ^ q / (12 * (100 * q + 1)) →
    M w ≤ 2 ^ (476 * q + 16) * (D w).natAbs
 := by
  sorry
-- ============================================================================
-- Round-4 Extension 2: Zero-Arc Syzygy-Divisibility Theorem
-- ============================================================================

def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotInt as bs

def sumInt : List Int → Int
  | [] => 0
  | a :: as => a + sumInt as

def l1Norm (c : List Int) : Nat := (c.map Int.natAbs).sum

def bsList (w : Word) : List Int :=
  (List.range w.length).map fun j => (B (rot w j) : Int)

/-- Kernel lattice `K(w) = B(w)^⊥ ∩ Z^O`. -/
def InKernel (w : Word) (c : List Int) : Prop :=
  c.length = w.length ∧ dotInt c (bsList w) = 0

/-- Transpose recurrence `M(w)^T v = g * c`, i.e.,
    `2^{e_{j-1}} v_{j-1} - 3 v_j = g c_j` for all `j ∈ Z/OZ`. -/
def RecurrenceDual (w : Word) (v : List Int) (g : Int) (c : List Int) : Prop :=
  v.length = w.length ∧ c.length = w.length ∧
  ∀ j : Nat, j < w.length →
    let prev := (j + w.length - 1) % w.length
    (2 : Int) ^ (w.getD prev 0) * v.getD prev 0 - 3 * v.getD j 0 = g * c.getD j 0

/-- Hypothesis on nonzero coordinates of `c`: either all coprime to 3, or all odd. -/
def SupportsCoprime3OrOdd (c : List Int) : Prop :=
  (∀ x ∈ c, x ≠ 0 → ¬ ((3 : Int) ∣ x)) ∨
  (∀ x ∈ c, x ≠ 0 → ¬ ((2 : Int) ∣ x))

def maxNatList : List Nat → Nat
  | [] => 0
  | x :: xs => max x (maxNatList xs)

/-- Exact adjugate entry maximum `M_adj(w) = max_{j, r} 3^{O-1-r} 2^{E_r(rot_j w)}`. -/
def M_adj (w : Word) : Nat :=
  maxNatList <| (List.range w.length).map fun j =>
    maxNatList <| (List.range w.length).map fun r =>
      3 ^ (w.length - 1 - r) * 2 ^ E ((rot w j).take r)

/-- Zero-arc of length `m` starting after `j0`: `c_{j0+1}, ..., c_{j0+m} = 0` (mod `O`). -/
def ZeroArc (c : List Int) (j0 m : Nat) : Prop :=
  ∀ t : Nat, t < m → c.getD ((j0 + 1 + t) % c.length) 0 = 0

/-- Exponent sum `E(A) = e_{j0} + e_{j0+1} + ... + e_{j0+m-1}` across the zero-arc transitions. -/
def arcExp (w : Word) (j0 m : Nat) : Nat :=
  E ((rot w (j0 % w.length)).take m)

/-- Exact lattice-index dual witness (`[K(w) : R(w)] = g = gcd(|D|, B_0)`):
    every `c ∈ K(w)` admits a unique `v ∈ 1^⊥ ∩ Z^O` solving `M(w)^T v = g c`. -/
theorem kernel_index_dual_witness :
  ∀ (w : Word) (c : List Int),
    Valid w → D w ≠ 0 → InKernel w c →
    let g : Int := (Nat.gcd (D w).natAbs (B w) : Int)
    ∃ v : List Int,
      sumInt v = 0 ∧ RecurrenceDual w v g c ∧
      ∀ v' : List Int, sumInt v' = 0 → RecurrenceDual w v' g c → v' = v
 := by
  sorry
/-- Nowhere-zero dual witness theorem: if `M(w)^T v = g c` with `gcd(|g|, 6) = 1`,
    `v ≠ 0`, and nonzero coordinates of `c` are all coprime to 3 or all odd,
    then every entry of `v` is nonzero. -/
theorem zero_arc_dual_nowhere_zero :
  ∀ (w : Word) (v c : List Int) (g : Int),
    Valid w → Nat.gcd g.natAbs 6 = 1 →
    RecurrenceDual w v g c →
    SupportsCoprime3OrOdd c →
    (∃ k : Nat, k < w.length ∧ v.getD k 0 ≠ 0) →
    ∀ j : Nat, j < w.length → v.getD j 0 ≠ 0
 := by
  sorry
/-- Zero-Arc Syzygy-Divisibility Theorem (general `W = ||c||_1` bound):
    for any nonzero `c ∈ K(w)` with nonzero coords coprime to 3 or odd, and any
    zero-arc `A` of length `m ≤ O`,
    `|D| * max(3^m, 2^{E(A)}) ≤ gcd(|D|, B_0) * ||c||_1 * M_adj(w)`. -/
theorem zero_arc_syzygy_bound :
  ∀ (w : Word) (c : List Int) (j0 m : Nat),
    Valid w → D w ≠ 0 →
    InKernel w c →
    (∃ i : Nat, i < w.length ∧ c.getD i 0 ≠ 0) →
    SupportsCoprime3OrOdd c →
    m ≤ w.length → ZeroArc c j0 m →
    (D w).natAbs * max (3 ^ m) (2 ^ arcExp w j0 m) ≤
      Nat.gcd (D w).natAbs (B w) * l1Norm c * M_adj w
 := by
  sorry
/-- Balanced sharpening (`sumInt c = 0`): because every entry of `D * M(w)^{-1}` is
    strictly positive, `2 * |D| * max(3^m, 2^{E(A)}) ≤ gcd(|D|, B_0) * ||c||_1 * M_adj(w)`. -/
theorem zero_arc_balanced_syzygy_bound :
  ∀ (w : Word) (c : List Int) (j0 m : Nat),
    Valid w → D w ≠ 0 →
    InKernel w c → sumInt c = 0 →
    (∃ i : Nat, i < w.length ∧ c.getD i 0 ≠ 0) →
    SupportsCoprime3OrOdd c →
    m ≤ w.length → ZeroArc c j0 m →
    2 * (D w).natAbs * max (3 ^ m) (2 ^ arcExp w j0 m) ≤
      Nat.gcd (D w).natAbs (B w) * l1Norm c * M_adj w
 := by
  sorry

/-- Nontrivial positive-entropy overlapping-chain cutoff (C=48, lambda=1069/1000, b0=2, c0=0, |d|=1).
    Contains the positive-entropy language `{(122)^4, (212)^4}*` (since `2 * 1000^12 < 1069^12`).
    Unfloored overlap covers all `O > 48 * (1069/1000)^17313` (1673-bit cutoff) with zero Baker bounds. -/
theorem positive_entropy_cutoff_48 :
    ∀ (w : Word),
      Cycle 1 w → Primitive w →
      Balanced w 2 →
      ExpComplexity w 48 1069 1000 →
      w.length * 1000 ^ 17313 ≤ 48 * 1069 ^ 17313 := by
  sorry

end SturmianCollision
