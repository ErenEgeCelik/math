import Init

/- Standalone proof. The collision and rational-mesh arguments adapt the
   local sturmian_collision and m_circuit_laurent campaigns respectively. -/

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

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1000000

private def Positive (w : Word) := ∀ e ∈ w, 0 < e

private theorem tailPos {e : Nat} {t : Word} (h : Positive (e :: t)) : Positive t :=
  fun a ha => h a (List.mem_cons_of_mem _ ha)

@[simp] private theorem lenRot (w : Word) (j : Nat) : (rot w j).length = w.length := by
  simp [rot]; omega

private theorem eCat (u v : Word) : E (u ++ v) = E u + E v := List.sum_append

@[simp] private theorem eRot (w : Word) (j : Nat) : E (rot w j) = E w := by
  rw [rot,eCat,Nat.add_comm,← eCat,List.take_append_drop]

private theorem posRot {w : Word} (p : Positive w) (j : Nat) : Positive (rot w j) := by
  intro a ha
  exact p a ((List.mem_append.mp ha).elim List.mem_of_mem_drop List.mem_of_mem_take)

private theorem bCat (u v : Word) : B (u ++ v) = 3^v.length * B u + 2^E u * B v := by
  induction u with
  | nil => simp [B,E]
  | cons a u ih =>
    rw [List.cons_append,B,B,ih,List.length_append,Nat.pow_add,
        show E (a::u) = a + E u from List.sum_cons,Nat.pow_add]
    grind

private theorem bPos {w : Word} (h : w ≠ []) : 0 < B w := by
  cases w with
  | nil => contradiction
  | cons a t => exact Nat.add_pos_left (Nat.pow_pos (by decide : 0 < 3)) _

private theorem walkEq {w : Word} {d : Int} {x y : Nat} (h : Walk d w x y) :
    (2:Int)^E w * y = 3^w.length * (x:Int) + d * B w := by
  induction w generalizing x with
  | nil => simp [Walk] at h; simp [h,B,E]
  | cons a t ih =>
    obtain ⟨z,_,hz,ht⟩ := h
    rw [show E (a::t) = a + E t from List.sum_cons, Int.pow_add,Int.mul_assoc,ih ht,
      List.length_cons,Int.pow_succ,B,Int.natCast_add,Int.natCast_mul,
      Int.natCast_pow,Int.natCast_pow]
    grind

private theorem walkCat (u v : Word) (d : Int) (x y : Nat) (hx : OddPos x) :
    Walk d (u++v) x y ↔ ∃ z, OddPos z ∧ Walk d u x z ∧ Walk d v z y := by
  induction u generalizing x with
  | nil =>
    simp only [List.nil_append,Walk]
    constructor
    · exact fun h => ⟨x,hx,rfl,h⟩
    · rintro ⟨z,_,rfl,h⟩; exact h
  | cons e u ih =>
    constructor
    · rintro ⟨a,ha,eq,h⟩
      obtain ⟨z,hz,hu,hv⟩ := (ih a ha).mp h
      exact ⟨z,hz,⟨a,ha,eq,hu⟩,hv⟩
    · rintro ⟨z,hz,⟨a,ha,eq,hu⟩,hv⟩
      exact ⟨a,ha,eq,(ih a ha).mpr ⟨z,hz,hu,hv⟩⟩

private theorem cycleEq {d : Int} {w : Word} {x : Nat} (h : Walk d w x x) :
    D w * x = d * B w := by
  rw [D,Int.sub_mul,walkEq h]; omega

private theorem cutDvd {w : Word} {d : Int} (cy : Cycle d w) (j : Nat) :
    D w ∣ d * B (rot w j) := by
  obtain ⟨_,x,hx,h⟩ := cy
  obtain ⟨z,hz,hu,hv⟩ := (walkCat (w.take j) (w.drop j) d x x hx).mp (by simpa)
  have hc : Walk d (rot w j) z z :=
    (walkCat _ _ _ _ _ hz).mpr ⟨x,hx,hv,hu⟩
  refine ⟨z,?_⟩
  simpa [D] using (cycleEq hc).symm

private theorem oddThree (n : Nat) : 3^n % 2 = 1 := by
  rw [Nat.pow_mod]; simp

private theorem evenTwo {n : Nat} (hn : 0 < n) : 2^n % 2 = 0 := by
  cases n with
  | zero => contradiction
  | succ n => rw [Nat.pow_succ,Nat.mul_mod_left]

private theorem gapOdd {w : Word} (h : Valid w) : (D w).natAbs % 2 = 1 := by
  have hp : 0 < E w := by
    obtain ⟨hne,p⟩ := h
    cases w with
    | nil => contradiction
    | cons a t => exact Nat.add_pos_left (p a (by simp)) _
  have he := evenTwo hp
  have ho := oddThree w.length
  rw [D,show (2:Int)^E w = ↑(2^E w : Nat) by rw [Int.natCast_pow]; rfl,
    show (3:Int)^w.length = ↑(3^w.length : Nat) by rw [Int.natCast_pow]; rfl]
  omega

private theorem copTwo {n : Nat} (h : n % 2 = 1) : Nat.Coprime n 2 := by
  show n.gcd 2 = 1
  rw [Nat.gcd_comm,Nat.gcd_rec,h]; decide

private theorem stripTwo {w : Word} (h : Valid w) (e : Nat) {z : Int}
    (hd : D w ∣ (2:Int)^e * z) : D w ∣ z := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_pow] at hd
  exact Int.natAbs_dvd_natAbs.mp (((copTwo (gapOdd h)).pow_right e).dvd_of_dvd_mul_left hd)

private theorem factor_collision_divisibility :
  ∀ (d : Int) (w v u₁ u₂ : Word) (i j : Nat), Cycle d w →
    i < w.length → j < w.length →
    rot w i = v ++ u₁ → rot w j = v ++ u₂ →
    D w ∣ d * ((B u₁ : Int) - (B u₂ : Int))
 := by
  intro d w v u₁ u₂ i j cy _ _ hi hj
  have hl : u₁.length = u₂.length := by
    have h₁ := congrArg List.length hi
    have h₂ := congrArg List.length hj
    simp only [lenRot,List.length_append] at h₁ h₂
    omega
  have hd := Int.dvd_sub (cutDvd cy i) (cutDvd cy j)
  rw [hi,hj,bCat,bCat,hl] at hd
  apply stripTwo cy.1 (E v)
  have eq : (2:Int)^E v * (d * ((B u₁ : Int) - B u₂)) =
      d * ↑(3^u₂.length * B v + 2^E v * B u₁ : Nat) -
      d * ↑(3^u₂.length * B v + 2^E v * B u₂ : Nat) := by
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
    grind
  rw [eq]; exact hd

-- Counting with multiplicities allowed in the covering list.
private theorem countCover {α : Type} [DecidableEq α] (f : Nat → α) (n : Nat)
    (xs : List α) (mem : ∀ i, i < n → f i ∈ xs)
    (inj : ∀ i j, i < n → j < n → f i = f j → i = j) : n ≤ xs.length := by
  induction n generalizing xs with
  | zero => omega
  | succ n ih =>
    have h := ih (xs.erase (f n)) (fun i hi =>
      (List.mem_erase_of_ne (show f i ≠ f n from fun e =>
        (Nat.ne_of_lt hi) (inj i n (by omega) (by omega) e))).mpr (mem i (by omega)))
      (fun i j hi hj => inj i j (by omega) (by omega))
    have hm := mem n (by omega)
    have hx : xs ≠ [] := by intro e; simp [e] at hm
    rw [List.length_erase_of_mem hm] at h
    have : 0 < xs.length := by cases xs <;> simp_all
    omega

private theorem summand {n r s L b : Nat} (hn : 0 < n) (hr : r ≤ n)
    (h : n*s ≤ L*r + n*b) :
    3^(n-r) * 2^s ≤ 2^b * max (2^L) (3^n) := by
  let m := max (2^L) (3^n)
  apply Nat.le_of_not_gt
  intro bad
  apply Nat.not_lt_of_ge _ (Nat.pow_lt_pow_left bad (Nat.ne_of_gt hn))
  calc
    (3^(n-r) * 2^s)^n = (3^n)^(n-r) * 2^(n*s) := by
      rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,
        Nat.mul_comm (n-r) n,Nat.mul_comm s n]
    _ ≤ m^(n-r) * 2^(L*r+n*b) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_max_right _ _) _)
        (Nat.pow_le_pow_right (by decide) h)
    _ = m^(n-r) * ((2^L)^r * (2^b)^n) := by
      rw [Nat.pow_add,Nat.pow_mul,Nat.mul_comm n b,Nat.pow_mul]
    _ ≤ m^(n-r) * (m^r * (2^b)^n) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_max_left _ _) _))
    _ = (2^b * m)^n := by
      rw [← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel hr,Nat.mul_pow,Nat.mul_comm]

private theorem prefixBound {w : Word} {b j : Nat} (bal : Balanced w b)
    (hj : j < w.length) (r : Nat) (hr : r ≤ w.length) :
    3^(w.length-r+1) * B ((rot w j).take r) ≤ r * 2^b * M w := by
  induction r with
  | zero => simp [B]
  | succ r ih =>
    have hlt : r < (rot w j).length := by rw [lenRot]; omega
    have h₁ := ih (by omega)
    have h₂ : 3^(w.length-r) * 2^E ((rot w j).take r) ≤ 2^b * M w :=
      summand (by omega) (by omega) (bal j r hj (by omega))
    rw [List.take_succ_eq_append_getElem hlt,bCat,show w.length-r.succ+1 = w.length-r by omega]
    simp only [List.length_cons,List.length_nil,B,Nat.pow_zero,Nat.mul_zero,
      Nat.add_zero,Nat.mul_one]
    rw [Nat.mul_add,← Nat.mul_assoc,← Nat.pow_succ,Nat.succ_mul,Nat.add_mul]
    exact Nat.add_le_add h₁ h₂

private theorem balanced_factor_collision_bound :
  ∀ (w : Word) (b k j : Nat), Valid w → Balanced w b →
    k ≤ w.length → j < w.length →
    3 ^ (k + 1) * B ((rot w j).take (w.length - k)) ≤
      (w.length - k) * 2 ^ b * M w
 := by
  intro w b k j _ bal hk hj
  have h := prefixBound bal hj (w.length-k) (by omega)
  rw [show w.length-(w.length-k) = k by omega] at h
  exact h

private theorem dropRot {w : Word} {i k : Nat} (hi : i < w.length) (hk : k ≤ w.length) :
    ∃ j, j < w.length ∧ (rot w i).drop k = (rot w j).take (w.length-k) := by
  by_cases h : i+k < w.length
  · refine ⟨i+k,h,?_⟩
    rw [rot,rot,List.drop_append_of_le_length (by rw [List.length_drop]; omega),
      List.drop_drop,List.take_append,
      List.take_of_length_le (l := w.drop (i+k)) (i := w.length-k) (by rw [List.length_drop]; omega),
      List.length_drop,List.take_take,Nat.min_eq_left (by omega),
      show w.length-k-(w.length-(i+k)) = i by omega]
  · let j := k - (w.length-i)
    have hj : j ≤ i := by unfold j; omega
    refine ⟨j,by omega,?_⟩
    rw [rot,rot,List.drop_append,List.drop_eq_nil_of_le (by rw [List.length_drop]; omega),
      List.nil_append,List.length_drop,List.drop_take,
      List.take_append_of_le_length (by rw [List.length_drop]; unfold j; omega),
      show i - (k-(w.length-i)) = w.length-k by omega]

-- At fixed length and total, each non-final letter is the valuation of a
-- nonzero multiple of the odd numerator of the remaining suffix.
private theorem oddB {w : Word} (p : Positive w) (h : w ≠ []) : B w % 2 = 1 := by
  cases w with
  | nil => contradiction
  | cons a t =>
    have he := evenTwo (p a (by simp))
    rw [B,Nat.add_mod,Nat.mul_mod,he,oddThree]; simp

private theorem valuationLe {a b u v : Nat} (hv : v%2 = 1)
    (h : 2^a * u = 2^b * v) : a ≤ b := by
  apply Nat.le_of_not_gt
  intro hlt
  rw [← Nat.sub_add_cancel (Nat.le_of_lt hlt),Nat.pow_add,Nat.mul_comm _ (2^b),
    Nat.mul_assoc] at h
  have e := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) h
  rw [← e,Nat.mul_mod,evenTwo (by omega)] at hv
  simp at hv

private theorem bInj {x y : Word} (px : Positive x) (py : Positive y)
    (hl : x.length = y.length) (he : E x = E y) (hb : B x = B y) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a x ih =>
    cases y with
    | nil => contradiction
    | cons b y =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      rw [B,B,hl] at hb
      have eq := Nat.add_left_cancel hb
      rw [show E (a::x) = a+E x from List.sum_cons,
        show E (b::y) = b+E y from List.sum_cons] at he
      by_cases hx : x = []
      · subst x
        have hy : y = [] := by cases y <;> simp_all
        subst y
        rw [show a=b by omega]
      have hy : y ≠ [] := by intro h; subst y; simp_all
      have ab := Nat.le_antisymm (valuationLe (oddB (tailPos py) hy) eq)
        (valuationLe (oddB (tailPos px) hx) eq.symm)
      subst b
      exact congrArg (List.cons a) (ih (tailPos px) (tailPos py) hl (Nat.add_left_cancel he)
        (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) eq))

private theorem nonzeroOffset {w : Word} {d : Int} (cy : Cycle d w) : d ≠ 0 := by
  intro e
  have h := gapOdd cy.1
  obtain ⟨_,x,hx,hw⟩ := cy
  have eq := cycleEq hw
  rw [e,Int.zero_mul,Int.mul_eq_zero] at eq
  have := hx.1
  omega

private theorem tailSize {w : Word} {d : Int} {b k K i : Nat} (cy : Cycle d w)
    (bal : Balanced w b) (hk : k ≤ w.length) (hi : i < w.length)
    (gap : M w ≤ 2^K * (D w).natAbs)
    (cut : d.natAbs * w.length * 2^(b+K) ≤ 3^(k+1)) :
    d.natAbs * B ((rot w i).drop k) ≤ (D w).natAbs := by
  obtain ⟨j,hj,e⟩ := dropRot hi hk
  rw [e]
  have h := balanced_factor_collision_bound w b k j cy.1 bal hk hj
  let u := (rot w j).take (w.length-k)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := k+1) (by decide : 0 < 3))
  calc
    3^(k+1) * (d.natAbs * B u) = d.natAbs * (3^(k+1) * B u) := by
      rw [← Nat.mul_assoc,Nat.mul_comm (3^(k+1)),Nat.mul_assoc]
    _ ≤ d.natAbs * ((w.length-k) * 2^b * M w) := Nat.mul_le_mul_left _ h
    _ ≤ d.natAbs * (w.length * 2^b * (2^K * (D w).natAbs)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) gap)
    _ = d.natAbs * w.length * 2^(b+K) * (D w).natAbs := by
      simp only [Nat.pow_add,Nat.mul_assoc]
    _ ≤ 3^(k+1) * (D w).natAbs := Nat.mul_le_mul_right _ cut

private theorem closeTails {d g : Int} {u v : Nat} (hd : d ≠ 0) (hu : 0 < u) (hv : 0 < v)
    (su : d.natAbs * u ≤ g.natAbs) (sv : d.natAbs * v ≤ g.natAbs)
    (div : g ∣ d * ((u:Int)-v)) : u = v := by
  have lt : (d * ((u:Int)-v)).natAbs < g.natAbs := by
    rw [Int.natAbs_mul]
    have pos := Int.natAbs_pos.mpr hd
    by_cases h : u ≤ v
    · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) pos) sv
    · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) pos) su
  have eq := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs div lt
  have := (Int.mul_eq_zero.mp eq).resolve_left hd
  omega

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
  intro d w C num den b₀ α β k K cy prim logb exp hk hlt gap scale
  obtain ⟨hβ,b,bal,hb⟩ := logb
  have cut : d.natAbs * w.length * 2^(b+K) ≤ 3^(k+1) := by
    apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hβ)).mp
    rw [Nat.mul_comm β (k+1),Nat.pow_mul] at scale
    apply Nat.le_trans _ scale
    simp only [Nat.pow_add,Nat.mul_pow,← Nat.pow_mul]
    rw [Nat.mul_comm β b,Nat.mul_comm β b₀] at hb
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right (2^(K*β)) hb))
    exact Nat.le_of_eq (by ac_rfl)
  obtain ⟨vs,hle,mem⟩ := exp.2 k hk hlt
  apply Nat.le_trans _ hle
  apply Nat.mul_le_mul_right
  -- An equal factor forces equal tails, so the cover contains at least one entry per cut.
  apply countCover (fun i => (rot w i).take k) _ vs mem
  intro i j hi hj same
  let v := (rot w i).take k
  let x := (rot w i).drop k
  let y := (rot w j).drop k
  have a : rot w i = v ++ x := (List.take_append_drop _ _).symm
  have b' : rot w j = v ++ y := by
    unfold v y
    rw [same,List.take_append_drop]
  have dx : x ≠ [] := by
    intro e
    have h : x.length = w.length-k := by simp [x]
    rw [e,List.length_nil] at h; omega
  have dy : y ≠ [] := by
    intro e
    have h : y.length = w.length-k := by simp [y]
    rw [e,List.length_nil] at h; omega
  have eq := closeTails (nonzeroOffset cy) (bPos dx) (bPos dy)
    (tailSize cy bal (Nat.le_of_lt hlt) hi gap cut)
    (tailSize cy bal (Nat.le_of_lt hlt) hj gap cut)
    (factor_collision_divisibility d w v x y i j cy hi hj a b')
  have px : Positive x := fun e he => posRot cy.1.2 i e (List.mem_of_mem_drop he)
  have py : Positive y := fun e he => posRot cy.1.2 j e (List.mem_of_mem_drop he)
  have ex : E x = E y := by
    have e := (eRot w i).trans (eRot w j).symm
    rw [a,b',eCat,eCat] at e
    exact Nat.add_left_cancel e
  have xy := bInj px py (by simp [x,y]) ex eq
  exact prim i j hi hj (by rw [a,b',xy])

/-- Exact `lcm(1..s)` helper in pure `Init`. -/
def lcmUpTo : Nat → Nat
  | 0 => 1
  | n + 1 => Nat.lcm (lcmUpTo n) (n + 1)

/- Bounding the least common multiple. All factorial valuations are truncated
   at an explicit natural index. -/
private def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

private theorem facSucc (i : Nat) : fac (i+1) = (i+1)*fac i := rfl

private theorem facPos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

private def Prime (p : Nat) := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private theorem primeDvd (n : Nat) (hn : 1 < n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : Prime n
    · exact ⟨n,h,Nat.dvd_refl _⟩
    apply Classical.byContradiction
    intro fail
    apply h
    refine ⟨hn, fun d hd => ?_⟩
    have h₁ := Nat.le_of_dvd (by omega : 0 < n) hd
    have h₂ : d ≠ 0 := by intro he; rw [he, Nat.zero_dvd] at hd; omega
    by_cases hh : 1 < d ∧ d < n
    · obtain ⟨p,hp,hpd⟩ := ih d hh.2 hh.1
      exact False.elim (fail ⟨p,hp,Nat.dvd_trans hpd hd⟩)
    omega

private theorem stripP {p : Nat} (hp : Prime p) (n : Nat) (hn : 0 < n) :
    ∃ r t, n = p^r*t ∧ Nat.Coprime p t := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : p ∣ n
    · obtain ⟨r,t,e,c⟩ := ih (n/p) (Nat.div_lt_self hn hp.1)
        (Nat.div_pos (Nat.le_of_dvd hn h) (by have := hp.1; omega))
      refine ⟨r+1,t,?_,c⟩
      calc
        n = p*(n/p) := (Nat.mul_div_cancel' h).symm
        _ = _ := by rw [e, Nat.pow_succ]; ac_rfl
    · refine ⟨0,n,by simp,?_⟩
      rcases hp.2 _ (Nat.gcd_dvd_left p n) with he|he
      · exact he
      · exact False.elim (h (he ▸ Nat.gcd_dvd_right p n))

private theorem byPowers {n z : Nat} (hn : 0 < n)
    (h : ∀ p r, Prime p → p^r ∣ n → p^r ∣ z) : n ∣ z := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : n = 1
    · simp [he]
    obtain ⟨p,hp,hd⟩ := primeDvd n (by omega)
    obtain ⟨r,t,eq,c⟩ := stripP hp n hn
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
      h q i hq (Nat.dvd_trans hqi (eq.symm ▸ Nat.dvd_mul_left t (p^r) : t ∣ n)))
    have hd' : p^r ∣ n := ⟨t,eq⟩
    rw [eq]
    exact (c.pow_left r).mul_dvd_of_dvd_of_dvd (h p r hp hd') ht'

private def valF (p n : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => valF p n i + n / p^(i+1)

private theorem valStep {n p r t : Nat} (hp : Prime p)
    (he : n+1 = p^r*t) (hc : Nat.Coprime p t) (i : Nat) :
    valF p (n+1) i = valF p n i + min i r := by
  induction i with
  | zero => simp [valF]
  | succ i ih =>
    simp only [valF, ih, Nat.succ_div]
    have hh : p^(i+1) ∣ n+1 ↔ i+1 ≤ r := by
      rw [he, ← Nat.pow_dvd_pow_iff_le_right hp.1]
      exact ⟨(hc.pow_left _).dvd_of_dvd_mul_right, fun h => Nat.dvd_mul_right_of_dvd h _⟩
    split <;> omega

private theorem valFac {p : Nat} (hp : Prime p) (n i : Nat) (h : n ≤ i) :
    ∃ t, fac n = p^(valF p n i)*t ∧ Nat.Coprime p t := by
  induction n with
  | zero =>
    have h₀ : valF p 0 i = 0 := by induction i <;> simp_all [valF]
    exact ⟨1, by simp [fac,h₀], Nat.coprime_one_right _⟩
  | succ n ih =>
    obtain ⟨a,ha,ca⟩ := ih (by omega)
    obtain ⟨r,b,hb,cb⟩ := stripP hp (n+1) (Nat.succ_pos _)
    have hr : r ≤ i := by
      have h₁ := Nat.le_of_dvd (Nat.succ_pos n) (show p^r ∣ n+1 from ⟨b,hb⟩)
      have h₂ : 2^r ≤ p^r := Nat.pow_le_pow_left hp.1 r
      have h₃ : r < 2^r := Nat.lt_two_pow_self
      omega
    refine ⟨a*b, ?_, ca.mul_right cb⟩
    rw [valStep hp hb cb, Nat.min_eq_right hr, Nat.pow_add, facSucc, ha]
    rw [hb]
    ac_rfl

private def denom (m : Nat) := fac (15*m)*fac (10*m)*fac (6*m)
private def cost (p m i : Nat) :=
  valF p (15*m) i + valF p (10*m) i + valF p (6*m) i

private theorem denomVal {p : Nat} (hp : Prime p) (m : Nat) :
    ∃ t, denom m = p^(cost p m (30*m))*t ∧ Nat.Coprime p t := by
  obtain ⟨a,ha,ca⟩ := valFac hp (15*m) (30*m) (by omega)
  obtain ⟨b,hb,cb⟩ := valFac hp (10*m) (30*m) (by omega)
  obtain ⟨c,hc,cc⟩ := valFac hp (6*m) (30*m) (by omega)
  refine ⟨a*b*c,?_, (ca.mul_right cb).mul_right cc⟩
  unfold denom cost
  rw [ha,hb,hc,Nat.pow_add,Nat.pow_add]
  ac_rfl

private theorem floors (m v : Nat) (hv : 0 < v) :
    15*m/v + 10*m/v + 6*m/v + (if 5*m < v ∧ v ≤ 30*m then 1 else 0) ≤ 30*m/v + m/v := by
  have eq (a b : Nat) (e : 30*m = a*b) (ha : 0 < a) : 30*m/v/a = b/v := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm v a, ← Nat.div_div_eq_div_mul, e,
      Nat.mul_div_cancel_left _ ha]
  have h₂ := eq 2 (15*m) (by omega) (by decide)
  have h₃ := eq 3 (10*m) (by omega) (by decide)
  have h₆ := eq 6 (5*m) (by omega) (by decide)
  have h₅ := eq 5 (6*m) (by omega) (by decide)
  have h₃₀ := eq 30 m rfl (by decide)
  split
  next h =>
    have lo : 0 < 30*m/v := Nat.div_pos h.2 hv
    have hi : 30*m/v < 6 := (Nat.div_lt_iff_lt_mul hv).mpr (by omega)
    have small : ∀ i : Fin 6, 0 < i.val →
        i.val/2 + i.val/3 + i.val/5 + 1 ≤ i.val := by decide
    rw [← h₂,← h₃,← h₅]
    exact Nat.le_trans (small ⟨_,hi⟩ lo) (Nat.le_add_right _ _)
  next => omega

private theorem valNonneg {p : Nat} (hp : Prime p) (m i : Nat) :
    cost p m i ≤ valF p (30*m) i + valF p m i := by
  have hh := hp.1
  unfold cost
  induction i with
  | zero => simp [valF]
  | succ i ih =>
    have := floors m (p^(i+1)) (Nat.pow_pos (by omega))
    simp only [valF]
    omega

private theorem valBound {m p r : Nat} (hp : Prime p) (hm : 0 < m)
    (hr : p^r ≤ 30*m) (i : Nat) :
    ∃ s, p^s ≤ 5*m ∧ cost p m i + min i r ≤ valF p (30*m) i + valF p m i + s := by
  induction i with
  | zero => exact ⟨0,by simp; omega,by simp [cost,valF]⟩
  | succ i ih =>
    obtain ⟨s,hs,hi⟩ := ih
    have hh := hp.1
    have hf := floors m (p^(i+1)) (Nat.pow_pos (by omega))
    unfold cost at hi ⊢
    simp only [valF]
    by_cases e : p^(i+1) ≤ 5*m
    · refine ⟨min (i+1) r, Nat.le_trans (Nat.pow_le_pow_right (by omega)
        (Nat.min_le_left _ _)) e, Nat.add_le_add_right (valNonneg hp m (i+1)) _⟩
    · refine ⟨s,hs,?_⟩
      by_cases f : i+1 ≤ r
      · have := Nat.le_trans (Nat.pow_le_pow_right (by omega : 0 < p) f) hr
        rw [ite_eq_left (by omega)] at hf
        omega
      omega

private theorem dPos (i : Nat) : 0 < lcmUpTo i := by
  induction i with
  | zero => decide
  | succ i ih => exact Nat.lcm_pos ih (Nat.succ_pos _)

private theorem clears {i k : Nat} (hk : 0 < k) (hle : k ≤ i) : k ∣ lcmUpTo i := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases he : k = i+1
    · rw [he]; exact Nat.dvd_lcm_right _ _
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

private theorem leastD {z i : Nat} (h : ∀ k, 0 < k → k ≤ i → k ∣ z) : lcmUpTo i ∣ z := by
  induction i with
  | zero => exact Nat.one_dvd _
  | succ i ih =>
    exact Nat.lcm_dvd (ih (fun k hk hl => h k hk (by omega))) (h _ (by omega) (by omega))

private theorem lcmThirty (m : Nat) (hm : 0 < m) :
    lcmUpTo (30*m) * denom m ∣ fac (30*m)*fac m*lcmUpTo (5*m) := by
  apply byPowers (Nat.mul_pos (dPos _) (Nat.mul_pos
    (Nat.mul_pos (facPos _) (facPos _)) (facPos _)))
  intro p r hp hd
  obtain ⟨a,ha,ca⟩ := denomVal hp m
  obtain ⟨b,f,hb,cb⟩ := stripP hp (lcmUpTo (30*m)) (dPos _)
  have hpos : 0 < p := Nat.lt_trans (by decide) hp.1
  have hpr : p^b ≤ 30*m := by
    apply Nat.le_of_not_lt
    intro h
    have hb0 : b ≠ 0 := by intro e; simp [e] at h; omega
    -- Each divisor up to 30m loses at least one p in this putative excess.
    have bad : lcmUpTo (30*m) ∣ p^(b-1)*f := by
      apply leastD
      intro k hk hkm
      obtain ⟨i,t,he,ct⟩ := stripP hp k hk
      have hi : i < b := Nat.lt_of_not_ge (fun g =>
        Nat.not_le_of_gt h (Nat.le_trans (Nat.pow_le_pow_right hpos g)
          (Nat.le_trans (Nat.le_of_dvd hk (show p^i ∣ k from ⟨t,he⟩)) hkm)))
      have htk := Nat.dvd_trans (show t ∣ k by rw [he]; exact Nat.dvd_mul_left _ _) (clears hk hkm)
      rw [hb] at htk
      rw [he]
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega))
        ((ct.symm.pow_right b).dvd_of_dvd_mul_left htk)
    have ht := dPos (30*m)
    rw [hb] at bad ht
    exact Nat.not_le_of_gt (Nat.pow_lt_pow_right hp.1 (show b-1 < b by omega))
      (Nat.le_of_dvd (Nat.pow_pos hpos) (Nat.dvd_of_mul_dvd_mul_right
        (Nat.pos_of_mul_pos_left ht) bad))
  have hr : b ≤ 30*m := by
    have := Nat.lt_two_pow_self (n := b)
    have h₂ : 2^b ≤ p^b := Nat.pow_le_pow_left hp.1 b
    omega
  obtain ⟨s,hs,he⟩ := valBound hp hm hpr (30*m)
  rw [Nat.min_eq_right hr] at he
  obtain ⟨t,ht,_⟩ := valFac hp (30*m) (30*m) (Nat.le_refl _)
  obtain ⟨u,hu,_⟩ := valFac hp m (30*m) (by omega)
  change p^r ∣ lcmUpTo (30*m) * denom m at hd
  rw [hb,ha] at hd
  rw [show p^b*f*(p^(cost p m (30*m)) * a) = p^(cost p m (30*m)+b)*(f*a) by rw [Nat.pow_add]; ac_rfl] at hd
  have hh := Nat.dvd_trans (((cb.mul_right ca).pow_left r).dvd_of_dvd_mul_right hd)
    (Nat.pow_dvd_pow p he)
  rw [Nat.pow_add,Nat.pow_add] at hh
  exact Nat.dvd_trans hh (Nat.mul_dvd_mul (Nat.mul_dvd_mul ⟨t,ht⟩ ⟨u,hu⟩)
    (clears (Nat.pow_pos hpos) hs))

private def linear (a b : Nat) : Nat → List Nat → List Nat
  | k, [] => [k]
  | k, c::cs => (a*c+k) :: linear a b (b*c) cs

private def evalN (x : Nat) : List Nat → Nat
  | [] => 0
  | c::cs => c+x*evalN x cs

private theorem evalLin (a b x : Nat) (cs : List Nat) (k : Nat) :
    evalN x (linear a b k cs) = k + (a+b*x)*evalN x cs := by
  induction cs generalizing k with
  | nil => simp [linear,evalN]
  | cons c cs ih => rw [linear,evalN,ih,evalN]; grind

private def factors (a : Nat) (cs : List Nat) : Nat → List Nat
  | 0 => cs
  | k+1 => linear (k+1) a 0 (factors a cs k)

private theorem blockFac (a x : Nat) (cs : List Nat) (i : Nat) :
    evalN x (factors a cs i)*fac (a*x) = fac (a*x+i)*evalN x cs := by
  induction i with
  | zero => simp [factors,Nat.mul_comm]
  | succ i ih =>
    rw [factors,evalLin,Nat.zero_add,Nat.mul_assoc,ih,← Nat.add_assoc,facSucc]
    rw [show i+1+a*x = a*x+i+1 by omega,Nat.mul_assoc]

private def majorizes : List Nat → List Nat → Bool
  | [], [] => true
  | c::cs, d::ds => decide (d ≤ c) && majorizes cs ds
  | _, _ => false

private theorem evalLe (x : Nat) (cs ds : List Nat) (h : majorizes cs ds = true) :
    evalN x ds ≤ evalN x cs := by
  induction cs generalizing ds with
  | nil => cases ds <;> simp_all [majorizes,evalN]
  | cons c cs ih =>
    cases ds with
    | nil => contradiction
    | cons e es =>
      simp only [majorizes,Bool.and_eq_true,decide_eq_true_eq] at h
      exact Nat.add_le_add h.1 (Nat.mul_le_mul_left x (ih es h.2))

private abbrev C30 := 1007769600000
private def upper := factors 15 (factors 10 (factors 6 [C30] 6) 10) 15
private def lower := factors 30 [1,1] 30
private theorem polyCert : majorizes upper lower = true := by decide +kernel

private theorem ratioBound (m : Nat) : fac (30*m)*fac m ≤ denom m * C30^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have lo : evalN m lower * (fac (30*m)*fac m) = fac (30*(m+1))*fac (m+1) := by
      rw [lower,← Nat.mul_assoc,blockFac,Nat.mul_succ 30,facSucc m]
      simp only [evalN,Nat.mul_zero,Nat.add_zero,Nat.mul_one,Nat.add_comm 1 m,Nat.mul_assoc]
    have up : evalN m upper * denom m = denom (m+1)*C30 := by
      unfold upper denom
      rw [← Nat.mul_assoc,← Nat.mul_assoc,blockFac,Nat.mul_assoc (fac (15*m+15)) _ (fac (10*m)),blockFac,
        Nat.mul_assoc (fac (15*m+15)) _ (fac (6*m)),Nat.mul_assoc (fac (10*m+10)) _ (fac (6*m)),blockFac]
      rw [Nat.mul_succ 15 m,Nat.mul_succ 10 m,Nat.mul_succ 6 m,show evalN m [C30] = C30 by simp [evalN]]
      exact (by ac_rfl)
    rw [← lo]
    apply Nat.le_trans (Nat.mul_le_mul (evalLe m _ _ polyCert) ih)
    rw [← Nat.mul_assoc,up,Nat.pow_succ]
    exact Nat.le_of_eq (by ac_rfl)

private def chunk (i a : Nat) : Nat → Nat
  | 0 => a
  | k+1 => Nat.lcm (chunk i a k) (i+k+1)

private def checks (i a : Nat) : Nat → Bool
  | 0 => true
  | k+1 =>
    let b := chunk (100*i) a 100
    decide (b ≤ C30 ^ (4*(i+1))) && checks (i+1) b k

private theorem baseCert : checks 0 1 216 = true := by decide +kernel

private theorem baseBound (i k : Nat) (h : checks i (lcmUpTo (100*i)) k = true)
    (m : Nat) (hl : i < m) (hu : m ≤ i+k) : lcmUpTo (100*m) ≤ C30^(4*m) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    have eq (n : Nat) : chunk (100*i) (lcmUpTo (100*i)) n = lcmUpTo (100*i+n) := by
      induction n with
      | zero => rfl
      | succ n hn => rw [chunk,hn,← Nat.add_assoc,lcmUpTo]
    simp only [checks,eq,← Nat.mul_succ,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases e : m = i+1
    · rw [e]; exact h.1
    exact ih (i+1) h.2 (by omega) (by omega)

theorem chebyshev_30h_lcm_bound :
  ∀ m j : Nat, 1 ≤ m → m ≤ 216 →
    let q := m * 6 ^ j
    lcmUpTo (100 * q) ≤ 1007769600000 ^ (4 * q)
 := by
  intro m j hm hu
  dsimp only
  induction j with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one]
    exact baseBound 0 216 baseCert m hm hu
  | succ j ih =>
    let q := m*6^j
    have hq := Nat.mul_pos hm (Nat.pow_pos (n := j) (by decide : 0 < 6))
    have hl := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (facPos _) (facPos _)) (dPos _))
      (lcmThirty (20*q) (by unfold q; omega))
    have up := Nat.le_trans hl (Nat.mul_le_mul_right _ (ratioBound (20*q)))
    rw [Nat.pow_succ,← Nat.mul_assoc m]
    change lcmUpTo (100*(q*6)) ≤ C30^(4*(q*6))
    rw [show 100*(q*6) = 30*(20*q) by omega,show 4*(q*6) = 20*q+4*q by omega,Nat.pow_add]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < denom (20*q) from
      Nat.mul_pos (Nat.mul_pos (facPos _) (facPos _)) (facPos _))
    apply Nat.le_trans up
    rw [show 5*(20*q) = 100*q by omega]
    change lcmUpTo (100*q) ≤ C30^(4*q) at ih
    exact Nat.le_trans (Nat.mul_le_mul_left _ ih) (Nat.le_of_eq (by ac_rfl))


/- Laurent polynomials in -x, with a second numerator for the reverse gap.
   Evaluating at -2 majorizes the constant term without collecting powers. -/
private def scaleM (n : Nat) := (10*n+1)*lcmUpTo (10*n)
private def sizeR (n : Nat) := 575000^n
private def mass (n : Nat) := 30*3240000000^n

private abbrev Terms := List (Int × Nat)

private def good (D : Nat) (p : Terms) : Prop :=
  ∀ t ∈ p, t.1.natAbs ≤ D ∧ 12^(-t.1).toNat ∣ t.2

private def hasC (p : Terms) := ∃ m, (0,m) ∈ p ∧ 0 < m
private def ev (x : Rat) : Terms → Rat
  | [] => 0
  | t::p => t.2 * (-x)^t.1 + ev x p

private def timesT (t : Int × Nat) (p : Terms) : Terms :=
  p.map (fun s => (t.1+s.1,t.2*s.2))
private def times (p q : Terms) : Terms := p.flatMap (fun t => timesT t q)

private theorem timesMem {p q : Terms} {t : Int × Nat} : t ∈ times p q ↔
    ∃ u ∈ p, ∃ v ∈ q, (u.1+v.1,u.2*v.2) = t := by
  simp [times,timesT]

private theorem timesGood {p q : Terms} {a b : Nat} (hp : good a p) (hq : good b q) :
    good (a+b) (times p q) := by
  intro t ht
  obtain ⟨u,hu,v,hv,rfl⟩ := timesMem.mp ht
  obtain ⟨h₁,h₂⟩ := hp u hu
  obtain ⟨h₃,h₄⟩ := hq v hv
  refine ⟨Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add h₁ h₃), ?_⟩
  have h := Nat.mul_dvd_mul h₂ h₄
  rw [← Nat.pow_add] at h
  exact Nat.dvd_trans (Nat.pow_dvd_pow 12 (by dsimp; omega)) h

private theorem timesC {p q : Terms} (hp : hasC p) (hq : hasC q) : hasC (times p q) := by
  obtain ⟨m,hm,h₁⟩ := hp
  obtain ⟨n,hn,h₂⟩ := hq
  exact ⟨m*n,timesMem.mpr ⟨_,hm,_,hn,rfl⟩,Nat.mul_pos h₁ h₂⟩

private theorem timesEv (p q : Terms) (x : Rat) (hx : x ≠ 0) :
    ev x (times p q) = ev x p * ev x q := by
  have ap (s t : Terms) : ev x (s++t) = ev x s + ev x t := by
    induction s <;> simp_all [ev,Rat.add_assoc,Rat.zero_add]
  have mt (u : Int × Nat) : ev x (timesT u q) = u.2*(-x)^u.1*ev x q := by
    induction q with
    | nil => simp [timesT,ev]
    | cons t q ih =>
      change (↑(u.2*t.2) : Rat)*(-x)^(u.1+t.1) + ev x (timesT u q) = _
      rw [ih,Rat.natCast_mul,Rat.zpow_add (by grind : -x ≠ 0),ev]
      grind
  induction p with
  | nil => simp [times,ev]
  | cons t p ih =>
    change ev x (timesT t q ++ times p q) = _
    rw [ap,mt,ih,ev,Rat.add_mul]


private def Expansion (D : Nat) (f : Rat → Rat) : Prop :=
  ∃ p, good D p ∧ hasC p ∧ ∀ x, x ≠ 0 → ev x p = f x

private theorem Expansion.mul {D E : Nat} {f g : Rat → Rat}
    (hf : Expansion D f) (hg : Expansion E g) :
    Expansion (D+E) (fun x => f x*g x) := by
  obtain ⟨p,hp,cp,ep⟩ := hf
  obtain ⟨q,hq,cq,eq⟩ := hg
  refine ⟨times p q,timesGood hp hq,timesC cp cq,fun x hx => ?_⟩
  rw [timesEv _ _ _ hx, ep x hx, eq x hx]

private theorem Expansion.pow {D : Nat} {f : Rat → Rat}
    (hf : Expansion D f) (n : Nat) : Expansion (D*n) (fun x => (f x)^n) := by
  induction n with
  | zero =>
    refine ⟨[(0,1)],?_,⟨1,by simp,by decide⟩,?_⟩
    · simp [good]
    · intro x hx; simp [ev,Rat.add_zero]
  | succ n ih =>
    rw [Nat.mul_succ]
    simp only [Rat.pow_succ]
    exact ih.mul hf

private def quad (x : Rat) := 7-x-12/x
private def cubic (x : Rat) := 16-7*x+x^2-12/x
private def R (x : Rat) := cubic x ^ 3 * quad x ^ 4
private def F (n : Nat) (x : Rat) := (3-x) * R x ^ n

private def kernelF (rev : Bool) (n : Nat) (x : Rat) :=
  (if rev then 12-36/x else 3-x) * R x ^ n

private theorem expandF (rev : Bool) (n : Nat) : Expansion (10*n+1) (kernelF rev n) := by
  have hz (x : Rat) : (-x)^(-1 : Int) = -(x⁻¹) := by
    rw [Rat.zpow_neg, Rat.zpow_one]
    grind
  have hl : Expansion 1 (fun x => if rev then 12-36/x else 3-x) := by
    cases rev
    · refine ⟨[(0,3),(1,1)],?_,⟨3,by simp,by decide⟩,?_⟩
      · simp [good]
      · intro x hx; simp [ev]; grind
    · refine ⟨[(0,12),(-1,36)],?_,⟨12,by simp,by decide⟩,?_⟩
      · simp [good] <;> decide
      · intro x hx; simp [ev,hz]; grind
  have hq : Expansion 1 quad := by
    refine ⟨[(0,7),(1,1),(-1,12)],?_,⟨7,by simp,by decide⟩,?_⟩
    · simp [good]
    · intro x hx; simp [ev,quad,hz]; grind
  have hc : Expansion 2 cubic := by
    refine ⟨[(0,16),(1,7),(2,1),(-1,12)],?_,⟨16,by simp,by decide⟩,?_⟩
    · simp [good]
    · intro x hx
      have h₂ : (-x)^(2:Int) = (-x)^2 := rfl
      simp [ev,cubic,hz,h₂]; grind
  have hr : Expansion 10 R := (hc.pow 3).mul (hq.pow 4)
  rw [Nat.add_comm]
  exact hl.mul (hr.pow n)

/- Homogeneous Horner evaluation includes both endpoints. -/
private def hor (u v : Rat) : List Nat → Rat
  | [] => 0
  | c::cs => c*u^cs.length + v*hor u v cs

private def grow (a b : Nat) (cs : List Nat) : Nat → List Nat
  | 0 => cs
  | n+1 => linear a b 0 (grow a b cs n)

private theorem horLinear (a b : Nat) (u v : Rat) (cs : List Nat) (k : Nat) :
    hor u v (linear a b k cs) = k*u^cs.length + (a*u+b*v)*hor u v cs := by
  have len (ts : List Nat) (m : Nat) : (linear a b m ts).length = ts.length+1 := by
    induction ts generalizing m <;> simp_all [linear]
  induction cs generalizing k with
  | nil => simp [linear,hor,Rat.add_zero]
  | cons c cs ih =>
    rw [linear,hor,len,ih,hor,List.length_cons,Rat.pow_succ,Rat.natCast_add,
      Rat.natCast_mul,Rat.natCast_mul]
    grind

private theorem horGrow (a b : Nat) (u v : Rat) (cs : List Nat) (n : Nat) :
    hor u v (grow a b cs n) = (a*u+b*v)^n*hor u v cs := by
  induction n with
  | zero => simp [grow]
  | succ n ih =>
    rw [grow,horLinear,ih,Rat.pow_succ]
    grind

private def dominates : List Nat → List Nat → Bool
  | [], [] => true
  | c::cs, d::ds => decide (d < c) && dominates cs ds
  | _, _ => false

private theorem horLe (u v : Rat) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (cs ds : List Nat) (h : dominates cs ds = true) :
    ds.length = cs.length ∧ hor u v ds ≤ hor u v cs := by
  induction cs generalizing ds with
  | nil => cases ds <;> simp_all [dominates,hor]
  | cons c cs ih =>
    cases ds with
    | nil => contradiction
    | cons e es =>
      simp only [dominates,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨hl,he⟩ := ih es h.2
      refine ⟨by simp [hl],?_⟩
      rw [hor,hor,hl]
      have := Rat.mul_le_mul_of_nonneg_left he hv
      have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (Nat.le_of_lt h.1))
        (Rat.pow_nonneg (n := cs.length) hu)
      grind

private theorem horLt (u v : Rat) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v = 1)
    (cs ds : List Nat) (h : dominates cs ds = true) (hne : cs ≠ []) :
    hor u v ds < hor u v cs := by
  induction cs generalizing ds with
  | nil => contradiction
  | cons c cs ih =>
    cases ds with
    | nil => contradiction
    | cons e es =>
      simp only [dominates,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨hl,he⟩ := horLe u v hu hv cs es h.2
      rw [hor,hor,hl]
      have lt := Rat.natCast_lt_natCast.mpr h.1
      have le := Rat.mul_le_mul_of_nonneg_left he hv
      by_cases hp : 0 < u^cs.length
      · have := Rat.mul_lt_mul_of_pos_right lt hp
        grind
      have hn : cs ≠ [] := by intro eq; rw [eq,List.length_nil,Rat.pow_zero] at hp; grind
      have hv' : 0 < v := by
        have hzero : ¬ 0 < u := fun hpos => hp (Rat.pow_pos hpos)
        grind
      have := Rat.mul_lt_mul_of_pos_left (ih es h.2 hn) hv'
      have := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt lt) (Rat.pow_nonneg (n := cs.length) hu)
      grind

private theorem linearNE (a b k : Nat) (cs : List Nat) : linear a b k cs ≠ [] := by
  cases cs <;> simp [linear]

private def cert (l r d a b c e f g : Nat) :=
  dominates (grow 1 1 (grow l r [d^10] 7) 10)
    (grow f g (grow c e (grow a b [575000] 6) 7) 4)

private theorem horOne (d : Nat) (u v : Rat) : hor u v [d] = d := by
  simp [hor,Rat.add_zero]

private theorem useCert (l r d a b c e f g : Nat) (hc : cert l r d a b c e f g = true)
    (u v x y : Rat) (hd : 0 < (d : Rat)) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u+v = 1) (hw : l*u+r*v = d*x) (ha : a*u+b*v = d*(x-2))
    (hb : c*u+e*v = d*y) (hf : f*u+g*v = d*(4-x)) :
    575000*((x-2)^6*y^7*(4-x)^4) < x^7 := by
  unfold cert at hc
  have he := horLt u v hu hv h _ _ hc (linearNE 1 1 0 (grow 1 1 (grow l r [d^10] 7) 9))
  simp only [horGrow,horOne,hw,ha,hb,hf,Rat.natCast_pow,Rat.natCast_ofNat,
    Rat.one_mul,h] at he
  apply Rat.lt_of_mul_lt_mul_left (c := (d:Rat)^17) _ (Rat.le_of_lt (Rat.pow_pos hd))
  rw [Lean.Grind.CommSemiring.mul_pow (d:Rat) x,
      Lean.Grind.CommSemiring.mul_pow (d:Rat) (x-2),
      Lean.Grind.CommSemiring.mul_pow (d:Rat) y,
      Lean.Grind.CommSemiring.mul_pow (d:Rat) (4-x)] at he
  grind

private theorem cert1 : cert 16 19 8 0 3 8 5 16 13 = true := by decide
private theorem cert2 : cert 19 24 8 3 8 5 0 13 8 = true := by decide
private theorem cert3 : cert 300 367 100 100 167 0 67 100 33 = true := by decide
private theorem cert4 : cert 367 400 100 167 200 67 100 33 0 = true := by decide

private theorem Ridentity (x : Rat) (hx : 0 < x) :
    x^7*R x = (x-2)^6*(x-3)^7*(4-x)^4 := by
  have h : x*cubic x = (x-2)^2*(x-3) := by unfold cubic; grind
  have g : x*quad x = (x-3)*(4-x) := by unfold quad; grind
  have aux (a b c d e : Rat) (hp : x*a=b^2*c) (hq : x*d=c*e) :
      x^7*(a^3*d^4) = b^6*c^7*e^4 := by
    calc
      _ = (x*a)^3*(x*d)^4 := by grind
      _ = _ := by rw [hp,hq]; grind
  exact aux _ _ _ _ _ h g

private theorem ratPowLe {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) (n : Nat) : x^n ≤ y^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih hx)
      (Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (Rat.le_trans hx h)))

private theorem reverseOdd (a b x z : Rat) (hz : 0 < z)
    (lo : 0 ≤ a*(3-x)^7*b) (hi : 575000*(a*(3-x)^7*b) < z) :
    -z < 575000*(a*(x-3)^7*b) ∧ 575000*(a*(x-3)^7*b) < z := by
  grind

private theorem Rsmall (x : Rat) (hl : 2 ≤ x) (hr : x ≤ 4) :
    -1 < 575000*R x ∧ 575000*R x < 1 := by
  have hw := Ridentity x (by grind)
  have hp : 0 < x^7 := Rat.pow_pos (by grind)
  have hn := Rat.pow_nonneg (n := 6) (by grind : 0 ≤ x-2)
  have hq := Rat.pow_nonneg (n := 4) (by grind : 0 ≤ 4-x)
  suffices ht : -x^7 < 575000*(x^7*R x) ∧ 575000*(x^7*R x) < x^7 by
    exact ⟨Rat.lt_of_mul_lt_mul_left (by grind) (Rat.le_of_lt hp), Rat.lt_of_mul_lt_mul_left (by grind) (Rat.le_of_lt hp)⟩
  rw [hw]
  rcases Rat.le_total (a := x) (b := 3) with h|h
  · have h₁ : 575000*((x-2)^6*(3-x)^7*(4-x)^4) < x^7 := by
      by_cases he : 8*x ≤ 19
      · apply useCert _ _ _ _ _ _ _ _ _ cert1 ((19-8*x)/3) ((8*x-16)/3) <;> grind
      · apply useCert _ _ _ _ _ _ _ _ _ cert2 ((24-8*x)/5) ((8*x-19)/5) <;> grind
    have h₂ := Rat.mul_nonneg (Rat.mul_nonneg hn (Rat.pow_nonneg (n := 7)
      (by grind : 0 ≤ 3-x))) hq
    exact reverseOdd _ _ x _ hp h₂ h₁
  · have h₁ : 575000*((x-2)^6*(x-3)^7*(4-x)^4) < x^7 := by
      by_cases he : 100*x ≤ 367
      · apply useCert _ _ _ _ _ _ _ _ _ cert3 ((367-100*x)/67) ((100*x-300)/67) <;> grind
      · apply useCert _ _ _ _ _ _ _ _ _ cert4 ((400-100*x)/33) ((100*x-367)/33) <;> grind
    have h₂ := Rat.mul_nonneg (Rat.mul_nonneg hn (Rat.pow_nonneg (n := 7)
      (by grind : 0 ≤ x-3))) hq
    grind

private theorem evenPower (r : Rat) (a : -1 ≤ r) (b : r ≤ 1) (n : Nat)
    (he : ∃ k, n = 2*k) : 0 ≤ r^n ∧ r^n ≤ 1 := by
  obtain ⟨k,rfl⟩ := he
  induction k with
  | zero => simp; decide
  | succ k ih =>
    rw [Nat.mul_succ, Lean.Grind.Semiring.pow_add]
    have h : 0 ≤ r^2 := by
      rcases Rat.le_total (a := 0) (b := r) with hr|hr
      · exact Rat.pow_nonneg hr
      · have := Rat.mul_nonneg (by grind : 0 ≤ -r) (by grind : 0 ≤ -r)
        grind
    have := Rat.mul_nonneg (by grind : 0 ≤ 1-r) (by grind : 0 ≤ 1+r)
    exact ⟨Rat.mul_nonneg ih.1 h,Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
      (by grind : r^2 ≤ 1) ih.1) (by grind)⟩

private theorem Fbound (n : Nat) (he : ∃ k, n = 2*k) (x : Rat) (hl : 2 ≤ x) (hr : x ≤ 4) :
    (x ≤ 3 → 0 ≤ sizeR n * F n x ∧ sizeR n * F n x ≤ 1) ∧
    (3 ≤ x → -1 ≤ sizeR n * F n x ∧ sizeR n * F n x ≤ 0) := by
  obtain ⟨a,b⟩ := Rsmall x hl hr
  obtain ⟨c,d⟩ := evenPower _ (Rat.le_of_lt a) (Rat.le_of_lt b) n he
  rw [Lean.Grind.CommSemiring.mul_pow] at c d
  have h : (sizeR n : Rat)*F n x = (3-x)*(575000^n*R x^n) := by
    unfold sizeR F
    rw [Rat.natCast_pow, Rat.natCast_ofNat]
    grind
  rw [h]
  constructor
  · intro hx
    exact ⟨Rat.mul_nonneg (by grind) c,
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left d (by grind)) (by grind)⟩
  · intro hx
    have := Rat.mul_nonneg (by grind : 0 ≤ x-3) c
    have := Rat.mul_le_mul_of_nonneg_left d (by grind : 0 ≤ x-3)
    grind

/- First differences on a rational mesh. The variation majorant V
   telescopes, so we need no explicit bound on its magnitude. -/
private def Within (e b : Rat) : Prop := -b ≤ e ∧ e ≤ b

private theorem Within.add {e b f c : Rat} (h : Within e b) (g : Within f c) :
    Within (e+f) (b+c) := by unfold Within at *; grind

private theorem Within.scale {e b : Rat} (h : Within e b) (z : Rat) :
    Within (z*e) (z.abs*b) := by
  unfold Within at *
  rcases Rat.le_total (a := 0) (b := z) with hz|hz
  · rw [Rat.abs_of_nonneg hz]
    have := Rat.mul_le_mul_of_nonneg_left h.1 hz
    have := Rat.mul_le_mul_of_nonneg_left h.2 hz
    grind
  · rw [Rat.abs_of_nonpos hz]
    have := Rat.mul_le_mul_of_nonneg_left h.1 (by grind : 0 ≤ -z)
    have := Rat.mul_le_mul_of_nonneg_left h.2 (by grind : 0 ≤ -z)
    grind

private theorem secant (x y k : Rat) (hx : 0 < x) (hxy : x ≤ y)
    (he : k*(y-x) = x) (i : Nat) :
    i*x^i ≤ k*(y^i-x^i) ∧ k*(y^i-x^i) ≤ i*y^i := by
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
    have eq := congrArg (fun z => z*y^i) he
    rw [Rat.natCast_add,Rat.pow_succ,Rat.pow_succ]
    grind

private theorem monomial (j : Int) (hj : j ≠ 0) :
    ∃ V : Rat → Rat, ∀ x y k : Rat, 0 < x → x ≤ y → k*(y-x) = x →
      Within (k*(y^j/j-x^j/j) - x^j) (V y - V x) := by
  let i := j.natAbs
  have hi : 0 < (i:Rat) := Rat.natCast_pos.mpr (Int.natAbs_pos.mpr hj)
  rcases Int.natAbs_eq j with e|e
  · refine ⟨fun x => x^i,fun x y k hx hxy he => ?_⟩
    have hh := secant x y k hx hxy he i
    rw [show j = (i:Int) from e,Rat.zpow_natCast,Rat.zpow_natCast,Rat.intCast_natCast]
    have h₁ : x^i ≤ k*(y^i/i-x^i/i) := Rat.le_of_mul_le_mul_left (by grind) hi
    have h₂ : k*(y^i/i-x^i/i) ≤ y^i := Rat.le_of_mul_le_mul_left (by grind) hi
    unfold Within; grind
  · refine ⟨fun x => -((x^i : Rat)⁻¹),fun x y k hx hxy he => ?_⟩
    have hh := secant x y k hx hxy he i
    rw [show j = -(i:Int) from e,Rat.zpow_neg,Rat.zpow_neg,Rat.zpow_natCast,
      Rat.zpow_natCast,Rat.intCast_neg,Rat.intCast_natCast]
    have hp : 0 < x^i := Rat.pow_pos hx
    have hq : 0 < y^i := Rat.pow_pos (by grind)
    have hpq := Rat.mul_pos (Rat.mul_pos hi hp) hq
    have h₁ : (y^i)⁻¹ ≤ k*((y^i)⁻¹/(-↑i)-(x^i)⁻¹/(-↑i)) :=
      Rat.le_of_mul_le_mul_left (by grind) hpq
    have h₂ : k*((y^i)⁻¹/(-↑i)-(x^i)⁻¹/(-↑i)) ≤ (x^i)⁻¹ :=
      Rat.le_of_mul_le_mul_left (by grind) hpq
    unfold Within; grind

private theorem monSign (m : Nat) (j : Int) :
    ∃ z : Rat, ∀ x : Rat, m*(-x)^j = z*x^j := by
  obtain ⟨i,e|e⟩ : ∃ i : Nat, j = (i:Int) ∨ j = -(i:Int) := ⟨_,Int.natAbs_eq j⟩
  · refine ⟨m*(-1:Rat)^i,fun x => ?_⟩
    have h : (-x)^i = (-1:Rat)^i * x^i := by
      rw [← Lean.Grind.CommSemiring.mul_pow]; congr 1; grind
    rw [e,Rat.zpow_natCast,Rat.zpow_natCast,h]
    grind
  · refine ⟨m*((-1:Rat)^i)⁻¹,fun x => ?_⟩
    have h : (-x)^i = (-1:Rat)^i * x^i := by
      rw [← Lean.Grind.CommSemiring.mul_pow]; congr 1; grind
    rw [e,Rat.zpow_neg,Rat.zpow_neg,Rat.zpow_natCast,Rat.zpow_natCast,h,Rat.inv_mul_rev]
    grind

private theorem integralMon (j : Int) (m v : Nat)
    (hm : 12^(-j).toNat ∣ m) (hv : 0 < v) (hd : v ∣ 12) :
    ∃ z : Int, (m:Rat)*(-(v:Rat))^j = z := by
  obtain ⟨i,e|e⟩ : ∃ i : Nat, j = (i:Int) ∨ j = -(i:Int) := ⟨_,Int.natAbs_eq j⟩
  · refine ⟨(m:Int)*(-(v:Int))^i,?_⟩
    rw [e,Rat.zpow_natCast,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_neg,
      Rat.intCast_natCast,Rat.intCast_natCast]
  · rw [e,Int.neg_neg,Int.toNat_natCast] at hm
    have he : (-(v:Int))^i ∣ (m:Int) := by
      apply Int.dvd_trans _ (Int.natCast_dvd_natCast.mpr hm)
      rw [Int.natCast_pow]
      obtain ⟨q,hq⟩ := Int.neg_dvd.mpr (Int.natCast_dvd_natCast.mpr hd)
      rw [hq,Int.mul_pow]
      exact ⟨_,rfl⟩
    obtain ⟨z,hz⟩ := he
    have he' := congrArg (fun t : Int => (t:Rat)) hz
    simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_neg,Rat.intCast_natCast] at he'
    have hpos : ((-(v:Rat))^i : Rat) ≠ 0 := by
      have hv' := Rat.natCast_pos.mpr hv
      have h₁ := Rat.pow_pos (n := i) hv'
      have heq : (-(v:Rat))^i * (-(v:Rat))^i = ((v:Rat)^i)*((v:Rat)^i) := by
        rw [← Lean.Grind.CommSemiring.mul_pow, ← Lean.Grind.CommSemiring.mul_pow]
        congr 1; grind
      have := Rat.mul_pos h₁ h₁
      grind
    refine ⟨z,?_⟩
    rw [e,Rat.zpow_neg,Rat.zpow_natCast,he']
    grind

private def Model (M C : Nat) (f G V : Rat → Rat) : Prop :=
  (∀ v : Nat, 0 < v → v ∣ 12 → ∃ z : Int, (M:Rat)*G v = z) ∧
  ∀ x y k : Rat, 0 < x → x ≤ y → k*(y-x) = x →
    Within (k*(G y-G x) + C - f x) (V y-V x)

private theorem modelAtom (M m : Nat) (j : Int) (hj : j ≠ 0)
    (hd : j.natAbs ∣ M) (hm : 12^(-j).toNat ∣ m) :
    ∃ G V, Model M 0 (fun x => m*(-x)^j) G V := by
  obtain ⟨V,hV⟩ := monomial j hj
  obtain ⟨z,hz⟩ := monSign m j
  refine ⟨fun x => m*(-x)^j/j,fun x => z.abs*V x,?_,?_⟩
  · intro v hv hdiv
    obtain ⟨b,hb⟩ := integralMon j m v hm hv hdiv
    obtain ⟨a,ha⟩ := Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr hd)
    have hr := congrArg (fun t : Int => (t:Rat)) ha
    rw [Rat.intCast_natCast,Rat.intCast_mul] at hr
    have hn : (j:Rat) ≠ 0 := fun h => hj (Rat.intCast_eq_zero_iff.mp h)
    refine ⟨a*b,?_⟩
    dsimp only
    rw [hb,hr,Rat.intCast_mul]
    grind
  · intro x y k hx hxy he
    have hw := (hV x y k hx hxy he).scale z
    dsimp only
    rw [hz y,hz x]
    unfold Within at *
    grind

private theorem modelSum {M C D : Nat} {f g G H V W : Rat → Rat}
    (ha : Model M C f G V) (hb : Model M D g H W) :
    Model M (C+D) (fun x => f x+g x) (fun x => G x+H x) (fun x => V x+W x) := by
  constructor
  · intro v hv hd
    obtain ⟨a,ea⟩ := ha.1 v hv hd
    obtain ⟨b,eb⟩ := hb.1 v hv hd
    exact ⟨a+b,by rw [Rat.intCast_add]; grind⟩
  · intro x y k hx hxy he
    have ht := (ha.2 x y k hx hxy he).add (hb.2 x y k hx hxy he)
    rw [Rat.natCast_add]
    unfold Within at *
    grind

/-- Collected coefficient in the basis (-x)^j. -/
private def coeff (j : Int) : Terms → Nat
  | [] => 0
  | t::ts => (if t.1 = j then t.2 else 0) + coeff j ts


private theorem saddle (p : Terms) :
    (↑(coeff 0 p) : Rat) ≤ ev (-2) p ∧ (hasC p → 0 < coeff 0 p) := by
  induction p with
  | nil => simp [coeff,ev,hasC] <;> exact Rat.le_refl
  | cons t p ih =>
    obtain ⟨j,m⟩ := t
    obtain ⟨hu,hc⟩ := ih
    constructor
    · simp only [coeff,ev,Rat.natCast_add]
      by_cases e : j = 0
      · simp [e]; grind
      · have hp := Rat.mul_nonneg (Rat.natCast_nonneg (a := m))
          (Rat.zpow_nonneg (n := j) (by decide : (0:Rat) ≤ -(-2)))
        simp only [e,↓reduceIte,Rat.natCast_ofNat]; grind
    · rintro ⟨b,hb,h₁⟩
      rcases List.mem_cons.mp hb with he|he
      · cases he
        simp only [coeff,↓reduceIte]
        omega
      · exact Nat.add_pos_right _ (hc ⟨b,he,h₁⟩)
private theorem modelList (D M : Nat) (hd : ∀ k, 0 < k → k ≤ D → k ∣ M)
    (p : Terms) (hp : good D p) :
    ∃ G V, Model M (coeff 0 p) (fun x => ev x p) G V := by
  induction p with
  | nil =>
    refine ⟨fun _ => 0,fun _ => 0,?_,?_⟩
    · intro v _ _; exact ⟨0,by simp⟩
    · intro x y k _ _ _; simp [ev,coeff,Within]; grind
  | cons t p ih =>
    obtain ⟨j,m⟩ := t
    have hg : j.natAbs ≤ D ∧ 12^(-j).toNat ∣ m := hp (j,m) (by simp)
    obtain ⟨G,V,hM⟩ := ih (fun s hs => hp s (by simp [hs]))
    by_cases hj : j = 0
    · subst j
      have hc : Model M m (fun x => m*(-x)^(0:Int)) (fun _ => 0) (fun _ => 0) := by
        constructor
        · intro v _ _; exact ⟨0,by simp⟩
        · intro x y k _ _ _; simp [Within]; grind
      exact ⟨_,_,modelSum hc hM⟩
    · obtain ⟨A,B,hA⟩ := modelAtom M m j hj (hd _ (Int.natAbs_pos.mpr hj) hg.1) hg.2
      simp only [coeff,hj,↓reduceIte]
      exact ⟨_,_,modelSum hA hM⟩


private theorem modelF (rev : Bool) (n : Nat) (hd : ∀ k, 0 < k → k ≤ 10*n+1 → k ∣ scaleM n) :
    ∃ C G V, 0 < C ∧ C ≤ mass n ∧ Model (scaleM n) C (kernelF rev n) G V := by
  obtain ⟨p,hp,h₁,h₂⟩ := expandF rev n
  obtain ⟨hc,he⟩ := saddle p
  obtain ⟨G,V,h⟩ := modelList _ _ hd p hp
  refine ⟨coeff 0 p,G,V,he h₁,?_,h.1,?_⟩
  · apply Rat.natCast_le_natCast.mp
    apply Rat.le_trans hc
    rw [h₂ _ (by decide),kernelF,mass,Rat.natCast_mul,Rat.natCast_pow,
      show R (-2) = (↑(3240000000:Nat):Rat) by
        rw [R,show cubic (-2) = 40 by unfold cubic; grind,show quad (-2) = 15 by unfold quad; grind,Rat.natCast_ofNat]
        grind]
    exact Rat.mul_le_mul_of_nonneg_right (by cases rev <;> simp only [Rat.natCast_ofNat] <;> grind)
      (Rat.pow_nonneg Rat.natCast_nonneg)
  · intro x y k hx hxy hk
    rw [← h₂ x (Rat.ne_of_gt hx)]
    exact h.2 x y k hx hxy hk

/- Harmonic differences and potential estimates on one step. -/
private def H : Nat → Rat
  | 0 => 0
  | k+1 => H k + (k:Rat)⁻¹

private theorem telescope (T V : Nat → Rat) (l r : Rat) (a b : Nat) (hab : a ≤ b)
    (h : ∀ k, a ≤ k → k < b →
      l - (V (k+1)-V k) ≤ T (k+1)-T k ∧ T (k+1)-T k ≤ r + (V (k+1)-V k)) :
    (b-a:Rat)*l - (V b-V a) ≤ T b-T a ∧ T b-T a ≤ (b-a:Rat)*r + (V b-V a) := by
  induction b with
  | zero => have he : a = 0 := by omega
            subst a; grind
  | succ b ih =>
    by_cases he : a = b+1
    · subst a; grind
    have := ih (by omega) (fun k hk hk' => h k hk (by omega))
    have := h b (by omega) (by omega)
    rw [Rat.natCast_add]
    grind

private theorem drift (k s m g f c v l r : Rat) (hs : 0 < s) (hk : s ≤ k) (hm : 0 ≤ m)
    (hl : l ≤ 0) (hr : 0 ≤ r) (hf : l ≤ m*f ∧ m*f ≤ r)
    (hv : Within (k*g + c - f) v) :
    l-m*v ≤ s*(m*g+m*c*k⁻¹) ∧ s*(m*g+m*c*k⁻¹) ≤ r+m*v := by
  unfold Within at hv
  have h₁ := Rat.mul_le_mul_of_nonneg_left hv.1 hm
  have h₂ := Rat.mul_le_mul_of_nonneg_left hv.2 hm
  have hp : 0 < k := by grind
  have iden : k*(m*g+m*c*k⁻¹) = m*(k*g+c) := by
    have eq : k*(m*c*k⁻¹) = m*c := by
      rw [Rat.mul_comm k, Rat.mul_assoc, Rat.inv_mul_cancel k (Rat.ne_of_gt hp), Rat.mul_one]
    rw [Rat.mul_add,eq]
    grind
  have hh : l-m*v ≤ k*(m*g+m*c*k⁻¹) ∧ k*(m*g+m*c*k⁻¹) ≤ r+m*v := by rw [iden]; grind
  have h₃ := Rat.mul_nonneg hm (by grind : 0 ≤ v)
  rcases Rat.le_total (a := m*g+m*c*k⁻¹) (b := 0) with h|h
  · have := Rat.mul_le_mul_of_nonneg_right hk (by grind : 0 ≤ -(m*g+m*c*k⁻¹))
    have := Rat.mul_nonneg (Rat.le_of_lt hs) (by grind : 0 ≤ -(m*g+m*c*k⁻¹))
    grind
  · have := Rat.mul_le_mul_of_nonneg_right hk h
    have := Rat.mul_nonneg (Rat.le_of_lt hs) h
    grind

private theorem gridPoint (a s k : Nat) (ha : 1 ≤ a) (hs : 0 < s)
    (hk : a*s ≤ k) (hu : k < (a+1)*s) :
    s ≤ k ∧ (a:Rat) ≤ (k:Rat)/s ∧ (k:Rat)/s ≤ a+1 ∧
    (k:Rat)*(((↑(k+1) : Rat)/s) - (k:Rat)/s) = (k:Rat)/s := by
  have hs' := Rat.natCast_pos.mpr hs
  have h₁ := Rat.natCast_le_natCast.mpr hk
  have h₂ := Rat.natCast_lt_natCast.mpr hu
  rw [Rat.natCast_mul] at h₁
  rw [Rat.natCast_mul,Rat.natCast_add] at h₂
  refine ⟨Nat.le_trans (Nat.le_mul_of_pos_left s ha) hk,?_,?_,?_⟩
  · exact Rat.le_of_mul_le_mul_right (by grind) hs'
  · apply Rat.le_of_mul_le_mul_right _ hs'
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hs')]
    exact Rat.le_of_lt h₂
  · rw [Rat.natCast_add]; grind

private def Oriented (M : Nat) (C : Rat) (f G V : Rat → Rat) : Prop :=
  (∀ v : Nat, 0 < v → v ∣ 12 → ∃ z : Int, (M:Rat)*G v = z) ∧
  ∀ x y k : Rat, 0 < x → x ≤ y → k*(y-x) = x →
    Within (k*(G y-G x) + C - f x) (V y-V x)


private theorem reverseModel {M C : Nat} {G V f : Rat → Rat} (hm : Model M C f G V) :
    Oriented M (-(C:Rat)) (fun x => -f x) (fun x => -G x) V := by
  constructor
  · intro v hv hd
    obtain ⟨z,hz⟩ := hm.1 v hv hd
    exact ⟨-z,by rw [Rat.intCast_neg]; grind⟩
  · intro x y k hx hy hk
    have h := hm.2 x y k hx hy hk
    unfold Within at *
    grind

private theorem mesh {M : Nat} {C : Rat} {G V f : Rat → Rat} (hm : Oriented M C f G V)
    (a s : Nat) (ha : 1 ≤ a) (hs : 0 < s) (l r : Rat) (hl : l ≤ 0) (hr : 0 ≤ r)
    (hf : ∀ x : Rat, a ≤ x → x ≤ a+1 → l ≤ M*f x ∧ M*f x ≤ r) :
    (s:Rat)*l - M*(V (a+1)-V a) ≤
      (s:Rat)*(M*C*(H ((a+1)*s)-H (a*s)) + M*(G (a+1)-G a)) ∧
    (s:Rat)*(M*C*(H ((a+1)*s)-H (a*s)) + M*(G (a+1)-G a)) ≤
      (s:Rat)*r + M*(V (a+1)-V a) := by
  let T (k : Nat) := (s:Rat)*(M*C*H k + M*G ((k:Rat)/s))
  let W (k : Nat) := (M:Rat)*V ((k:Rat)/s)
  have hs' := Rat.natCast_pos.mpr hs
  have ha' := Rat.natCast_pos.mpr ha
  have hstep (k : Nat) (hk : a*s ≤ k) (hu : k < (a+1)*s) :
      l - (W (k+1)-W k) ≤ T (k+1)-T k ∧ T (k+1)-T k ≤ r + (W (k+1)-W k) := by
    obtain ⟨hks,hx,hy,he⟩ := gridPoint a s k ha hs hk hu
    have hxy : (k:Rat)/s ≤ (↑(k+1):Rat)/s := by
      rw [Rat.natCast_add]
      exact Rat.le_of_mul_le_mul_right (by grind) hs'
    have hv := hm.2 _ _ _ (by grind : (0:Rat) < (k:Rat)/s) hxy he
    have h := drift _ _ _ _ _ _ _ _ _ hs' (Rat.natCast_le_natCast.mpr hks)
      Rat.natCast_nonneg hl hr (hf _ hx hy) hv
    unfold W T
    rw [H]
    grind
  have h := telescope T W l r (a*s) ((a+1)*s) (Nat.mul_le_mul_right _ (by omega)) hstep
  unfold T W at h
  have hs₀ := Rat.ne_of_gt hs'
  simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat,Rat.mul_div_cancel hs₀] at h
  grind

private theorem fineEnough (a δ : Rat) (hδ : 0 < δ) :
    ∃ N : Nat, 0 < N ∧ ∀ s : Nat, N ≤ s → a ≤ s*δ := by
  refine ⟨(a/δ).ceil.toNat+1,Nat.succ_pos _,fun s hs => ?_⟩
  have hc : (a/δ).ceil ≤ (s:Int) := by omega
  have h := Rat.le_trans Rat.le_ceil (Rat.intCast_le_intCast.mpr hc)
  rw [Rat.intCast_natCast] at h
  have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hδ)
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt hδ)] at this

private def Near (W l r : Rat) (p q : Nat) : Prop :=
  ∃ z : Int, l ≤ W*(H q-H p)+z ∧ W*(H q-H p)+z ≤ r

private theorem slab {M : Nat} {C : Rat} {G V f : Rat → Rat} (hm : Oriented M C f G V)
    (a : Nat) (ha : 1 ≤ a) (h₁ : a ∣ 12) (h₂ : a+1 ∣ 12)
    (l r δ : Rat) (hl : l ≤ 0) (hr : 0 ≤ r) (hδ : 0 < δ)
    (hf : ∀ x : Rat, a ≤ x → x ≤ a+1 → l ≤ M*f x ∧ M*f x ≤ r) :
    ∃ N : Nat, 0 < N ∧ ∀ s, N ≤ s → Near (M*C:Rat) (l-δ) (r+δ) (a*s) ((a+1)*s) := by
  obtain ⟨N,hN,hn⟩ := fineEnough (M*(V (a+1)-V a)) δ hδ
  obtain ⟨b,hb⟩ := hm.1 _ ha h₁
  obtain ⟨c,hc⟩ := hm.1 (a+1) (Nat.succ_pos _) h₂
  rw [Rat.natCast_add] at hc
  refine ⟨N,hN,fun s hs => ⟨c-b,?_⟩⟩
  have hp := Nat.lt_of_lt_of_le hN hs
  have he := mesh hm a s ha hp l r hl hr hf
  have hv := hn s hs
  have hs' := Rat.natCast_pos.mpr hp
  have hx : (M:Rat)*(G (a+1)-G a) = ((c-b:Int):Rat) := by
    rw [Rat.intCast_sub]
    change (M:Rat)*G ((a:Rat)+1) = c at hc
    grind
  rw [hx] at he
  exact ⟨Rat.le_of_mul_le_mul_left (by grind) hs', Rat.le_of_mul_le_mul_left (by grind) hs'⟩

private def Steps (N : Nat) (W b δ : Rat) :=
  ∀ s : Nat, N ≤ s → ∀ v : Nat, v = 2 ∨ v = 4 → Near W (-b-δ) δ (3*s) (v*s)


private def signedF (rev : Bool) (n : Nat) (x : Rat) :=
  if rev then -kernelF rev n x else kernelF rev n x

private theorem signedBound (rev : Bool) (n : Nat) (he : ∃ k, n = 2*k)
    (x : Rat) (hl : 2 ≤ x) (hr : x ≤ 4) :
    (x ≤ 3 → 0 ≤ sizeR n * signedF rev n x ∧ sizeR n * signedF rev n x ≤ 6) ∧
    (3 ≤ x → -6 ≤ sizeR n * signedF rev n x ∧ sizeR n * signedF rev n x ≤ 0) := by
  have h := Fbound n he x hl hr
  cases rev
  · change (x ≤ 3 → 0 ≤ sizeR n * F n x ∧ sizeR n * F n x ≤ 6) ∧
      (3 ≤ x → -6 ≤ sizeR n * F n x ∧ sizeR n * F n x ≤ 0)
    grind
  · have hx : 0 < x := by grind
    have eq : x*(sizeR n * signedF true n x) = 12*(sizeR n * F n x) := by
      simp only [signedF,kernelF,F,↓reduceIte]
      grind
    constructor
    · intro ha
      have := h.1 ha
      exact ⟨Rat.le_of_mul_le_mul_left (by grind) hx,Rat.le_of_mul_le_mul_left (by grind) hx⟩
    · intro ha
      have := h.2 ha
      exact ⟨Rat.le_of_mul_le_mul_left (by grind) hx,Rat.le_of_mul_le_mul_left (by grind) hx⟩

private theorem makeSteps (rev : Bool) {M n : Nat} {C : Rat} {G V : Rat → Rat} (hm : Oriented M C (signedF rev n) G V)
    (he : ∃ k, n = 2*k) (δ : Rat) (hδ : 0 < δ) :
    ∃ N, 0 < N ∧ Steps N (M*C:Rat) (6*((M:Rat)/sizeR n)) δ := by
  let b := 6*((M:Rat)/sizeR n)
  have hp : 0 < (sizeR n:Rat) := Rat.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 575000))
  have hb : 0 ≤ b := Rat.mul_nonneg (by decide)
    (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hp)))
  have hbm : b*(sizeR n:Rat) = 6*M := by
    unfold b; rw [Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt hp)]
  have down : ∀ x : Rat, (2:Nat) ≤ x → x ≤ ((2:Nat):Rat)+1 → 0 ≤ M*signedF rev n x ∧ M*signedF rev n x ≤ b := by
    intro x hx hy
    obtain ⟨a,c⟩ := (signedBound rev n he x (by grind) (by grind)).1 (by grind)
    have := Rat.mul_nonneg hb a
    have := Rat.mul_le_mul_of_nonneg_left c hb
    have := congrArg (fun z => z*signedF rev n x) hbm
    grind
  have up : ∀ x : Rat, (3:Nat) ≤ x → x ≤ ((3:Nat):Rat)+1 → -b ≤ M*signedF rev n x ∧ M*signedF rev n x ≤ 0 := by
    intro x hx hy
    obtain ⟨a,c⟩ := (signedBound rev n he x (by grind) (by grind)).2 (by grind)
    have := Rat.mul_le_mul_of_nonneg_left a hb
    have := Rat.mul_le_mul_of_nonneg_left c hb
    have := congrArg (fun z => z*signedF rev n x) hbm
    grind
  obtain ⟨A,hA,ha⟩ := slab hm 2 (by decide) (by decide) (by decide) 0 b δ
    Rat.le_refl hb hδ down
  obtain ⟨B,hB,hb'⟩ := slab hm 3 (by decide) (by decide) (by decide) (-b) 0 δ
    (by grind) Rat.le_refl hδ up
  refine ⟨A+B,by omega,?_⟩
  intro s hs v hv
  rcases hv with hv|hv <;> subst v
  · obtain ⟨z,hz⟩ := ha s (by omega)
    refine ⟨-z,?_⟩
    change -(b:Rat)-δ ≤ _ ∧ _ ≤ δ
    rw [Rat.intCast_neg]
    change 0-δ ≤ (M*C:Rat)*(H (3*s)-H (2*s))+z ∧
      (M*C:Rat)*(H (3*s)-H (2*s))+z ≤ b+δ at hz
    grind
  · simpa only [Rat.zero_add] using hb' s (by omega)

private theorem Near.join {W l r l' r' : Rat} {x y z : Nat}
    (h : Near W l r x y) (g : Near W l' r' y z) :
    Near W (l+l') (r+r') x z := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  exact ⟨a+b,by rw [Rat.intCast_add]; grind⟩

private theorem path {N : Nat} {W b δ : Rat} (h : Steps N W b δ)
    (L O S : Nat) (h₁ : O ≤ L) (h₂ : L ≤ 2*O) (hS : N ≤ S) :
    Near W (O*(-b-δ)) (O*δ) (S*3^O) (S*2^L) := by
  induction O generalizing L S with
  | zero =>
    have : L = 0 := by omega
    subst L
    exact ⟨0,by simp [Rat.add_zero]; grind⟩
  | succ O ih =>
    have hn := Nat.le_trans hS (Nat.le_mul_of_pos_right S (Nat.pow_pos (n := O) (by decide : 0 < 3)))
    rw [Rat.natCast_add, Rat.add_mul, Rat.add_mul, Nat.pow_succ,
      show S*(3^O*3) = 3*(S*3^O) by ac_rfl]
    change Near W (O*(-b-δ)+1*(-b-δ)) (O*δ+1*δ) _ _
    rw [Rat.one_mul,Rat.one_mul,Rat.add_comm ((O:Rat)*_),Rat.add_comm ((O:Rat)*δ)]
    by_cases hl : L ≤ 2*O+1
    · have ht := ih (L-1) (S*2) (by omega) (by omega) (by omega)
      have he : S*2*2^(L-1) = S*2^L := by
        rw [Nat.mul_assoc, Nat.mul_comm 2, ← Nat.pow_succ, show (L-1).succ = L by omega]
      rw [he,show S*2*3^O = 2*(S*3^O) by ac_rfl] at ht
      exact (h _ hn 2 (.inl rfl)).join ht
    · have ht := ih (L-2) (S*4) (by omega) (by omega) (by omega)
      have he : S*4*2^(L-2) = S*2^L := by
        rw [Nat.mul_assoc, Nat.mul_comm 4, show 4 = 2^2 by decide, ← Nat.pow_add,
          Nat.sub_add_cancel (by omega)]
      rw [he,show S*4*3^O = 4*(S*3^O) by ac_rfl] at ht
      exact (h _ hn 4 (.inr rfl)).join ht

private theorem harmonic (N Q P : Nat) (hn : 0 < N) (hq : 0 < Q) (h : Q < P) :
    1 ≤ (P:Rat)*(H (N*P)-H (N*Q)) ∧ (Q:Rat)*(H (N*P)-H (N*Q)) ≤ (P:Rat)-Q := by
  have h₁ := Rat.natCast_pos.mpr hn
  have h₂ := Rat.natCast_pos.mpr hq
  have h₃ := Rat.natCast_lt_natCast.mpr h
  have ht : (Q:Rat)+1 ≤ P := by
    have := Rat.natCast_le_natCast.mpr (show Q+1 ≤ P from h)
    rw [Rat.natCast_add] at this; exact this
  have ha := Rat.natCast_pos.mpr (Nat.mul_pos hn hq)
  have hb := Rat.natCast_pos.mpr (Nat.mul_pos hn (Nat.lt_trans hq h))
  have aux (x y : Rat) (hx : 0 < x) (hy : x ≤ y) : y⁻¹ ≤ x⁻¹ := by
    have hxy := Rat.mul_pos hx (by grind : 0 < y)
    exact Rat.le_of_mul_le_mul_right (by grind) hxy
  have he := telescope H (fun _ => 0) ((↑(N*P):Rat)⁻¹) ((↑(N*Q):Rat)⁻¹)
    (N*Q) (N*P) (Nat.mul_le_mul_left _ (Nat.le_of_lt h)) (by
      intro k hk hkp
      have hk' := Rat.natCast_le_natCast.mpr hk
      have hl := aux _ _ (by grind : (0:Rat) < k)
        (Rat.natCast_le_natCast.mpr (Nat.le_of_lt hkp))
      have hu := aux _ _ ha hk'
      rw [H]
      grind)
  have hl := Rat.mul_le_mul_of_nonneg_left he.1 (Rat.le_of_lt hb)
  have hu := Rat.mul_le_mul_of_nonneg_left he.2 (Rat.le_of_lt ha)
  have hlow : ((↑(N*P):Rat)-(↑(N*Q):Rat)) ≤ (↑(N*P):Rat)*(H (N*P)-H (N*Q)) := by grind
  have hupp : (↑(N*Q):Rat)*(H (N*P)-H (N*Q)) ≤ ((↑(N*P):Rat)-(↑(N*Q):Rat)) := by grind
  rw [Rat.natCast_mul,Rat.natCast_mul] at hlow hupp
  have hres : (P:Rat)-Q ≤ (P:Rat)*(H (N*P)-H (N*Q)) :=
    Rat.le_of_mul_le_mul_left (by grind) h₁
  exact ⟨by grind, Rat.le_of_mul_le_mul_left (by grind) h₁⟩

private theorem noInteger (P Q A W b δ O K : Rat) (z : Int)
    (hp : 1 ≤ P) (hq : 0 < Q) (ha : 2 ≤ A) (hw : 1 ≤ W) (hW : 8*W ≤ A)
    (hb : 2*O*b ≤ 1) (hδ : 4*P*(O*δ) = 1)
    (hf : A*(P-Q) < P) (hk : 1 ≤ P*K ∧ Q*K ≤ P-Q)
    (hz : O*(-b-δ) ≤ W*K+z ∧ W*K+z ≤ O*δ) : False := by
  have h₁ : 0 < P := by grind
  have h₂ : 0 < K := by
    apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt h₁)
    grind
  have h₃ := Rat.mul_le_mul_of_nonneg_right hw (Rat.le_of_lt h₂)
  have h₄ := Rat.mul_le_mul_of_nonneg_left h₃ (Rat.le_of_lt h₁)
  have h₅ : 0 ≤ P-Q := by
    have := Rat.mul_pos hq h₂
    grind
  have h₆ := Rat.mul_le_mul_of_nonneg_right ha h₅
  have h₇ := Rat.mul_le_mul_of_nonneg_left hk.2 (by grind : 0 ≤ A)
  have h₈ := Rat.mul_le_mul_of_nonneg_right hW (Rat.mul_nonneg (Rat.le_of_lt hq) (Rat.le_of_lt h₂))
  have h₉ : 4*W*K < 1 := Rat.lt_of_mul_lt_mul_left (by grind) (Rat.le_of_lt hq)
  have h₁₀ : 4*(O*δ) ≤ 1 := Rat.le_of_mul_le_mul_left (by grind) h₁
  by_cases e : 0 ≤ z
  · have hz₀ := Rat.intCast_nonneg.mpr e
    have := Rat.mul_le_mul_of_nonneg_left (by grind : W*K ≤ O*δ) (Rat.le_of_lt h₁)
    grind
  · have := Rat.intCast_le_intCast.mpr (show z ≤ -1 by omega)
    rw [Rat.intCast_neg, Rat.intCast_one] at this
    grind

private abbrev BK := C30^4 * 3240000000^10
private theorem massBudget (q : Nat) : 240*(100*q+1)*BK^q ≤ 2^(476*q+16) := by
  induction q with
  | zero => decide +kernel
  | succ q ih =>
    by_cases low : q < 4
    · have base : ∀ i : Fin 4, 240*(100*(i.val+1)+1)*BK^(i.val+1) ≤
          2^(476*(i.val+1)+16) := by decide +kernel
      exact base ⟨q,low⟩
    have ha : 4*(100*(q+1)+1) ≤ 5*(100*q+1) := by omega
    have hb : 5*BK ≤ 4*2^476 := by decide +kernel
    have step : (100*(q+1)+1)*BK ≤ (100*q+1)*2^476 := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
      rw [← Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_right _ ha)
      rw [Nat.mul_comm 5,Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ hb) (Nat.le_of_eq (by ac_rfl))
    rw [Nat.pow_succ BK,show 476*(q+1)+16 = 476*q+16+476 by omega,Nat.pow_add]
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ ih)
    exact Nat.le_trans (Nat.le_of_eq (show _ = 240*BK^q*((100*(q+1)+1)*BK) by ac_rfl))
      (Nat.le_trans (Nat.mul_le_mul_left _ step) (Nat.le_of_eq (by ac_rfl)))

private theorem scaleFacts (q O : Nat) (hd : lcmUpTo (100*q) ≤ C30^(4*q))
    (ho : O * (12*(100*q+1)) ≤ 3830305667^q) :
    let n := 10*q
    0 < scaleM n ∧ (∀ k, 0 < k → k ≤ 10*n+1 → k ∣ scaleM n) ∧
    12*O*scaleM n ≤ sizeR n ∧ 8*scaleM n*mass n ≤ 2^(476*q+16) := by
  dsimp only [scaleM,sizeR,mass]
  rw [show 10*(10*q) = 100*q by omega]
  refine ⟨Nat.mul_pos (by omega) (dPos _), ?_, ?_, ?_⟩
  · intro k hk hl
    by_cases e : k = 100*q+1
    · rw [e]; exact Nat.dvd_mul_right _ _
    exact Nat.dvd_mul_left_of_dvd (clears hk (by omega)) _
  · rw [Nat.pow_mul] at hd
    have h := Nat.mul_le_mul ho hd
    rw [← Nat.mul_pow] at h
    rw [Nat.pow_mul]
    apply Nat.le_trans _ (Nat.pow_le_pow_left
      (by decide +kernel : 3830305667*C30^4 ≤ 575000^10) q)
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) h
  · apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ hd)))
    apply Nat.le_trans _ (massBudget q)
    rw [BK,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul]
    rw [show 240 = 8*30 by decide]
    exact Nat.le_of_eq (by ac_rfl)

private theorem directedPath (L O n : Nat) (hL : O ≤ L) (hU : L ≤ 2*O)
    (he : ∃ k, n = 2*k) (hd : ∀ k, 0 < k → k ≤ 10*n+1 → k ∣ scaleM n)
    (P Q : Nat) (dir : (P = 2^L ∧ Q = 3^O) ∨ (P = 3^O ∧ Q = 2^L))
    (δ : Rat) (hδ : 0 < δ) :
    ∃ C N, 0 < C ∧ C ≤ mass n ∧ 0 < N ∧
      Near ((scaleM n:Rat)*C) (O*(-(6*((scaleM n:Rat)/sizeR n))-δ)) (O*δ) (N*Q) (N*P) := by
  rcases dir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨C,G,V,hC,hc,Hm⟩ := modelF false n hd
    obtain ⟨N,hN,Hs⟩ := makeSteps false (M := scaleM n) (C := C) (G := G) (V := V)
      (n := n) Hm he δ hδ
    exact ⟨C,N,hC,hc,hN,path Hs L O N hL hU (Nat.le_refl _)⟩
  · obtain ⟨C,G,V,hC,hc,Hm⟩ := modelF true n hd
    obtain ⟨N,hN,Hs⟩ := makeSteps true (n := n) (reverseModel Hm) he δ hδ
    obtain ⟨z,hz⟩ := path Hs L O N hL hU (Nat.le_refl _)
    exact ⟨C,N,hC,hc,hN,z,by grind⟩

private theorem gapCore (L O q P Q : Nat) (ho : 0 < O) (h : Q < P) (hQ : 0 < Q)
    (hL : O ≤ L) (hU : L ≤ 2*O)
    (dir : (P = 2^L ∧ Q = 3^O) ∨ (P = 3^O ∧ Q = 2^L))
    (hd₀ : lcmUpTo (100*q) ≤ C30^(4*q)) (cap : O * (12*(100*q+1)) ≤ 3830305667^q) :
    P ≤ 2^(476*q+16)*(P-Q) := by
  let n := 10*q
  let a := 476*q+16
  let A := 2^a
  obtain ⟨hm,hd,hb,hw⟩ := scaleFacts q O hd₀ cap
  have hP := Nat.lt_trans hQ h
  have hp' := Rat.natCast_pos.mpr hP
  have ho' := Rat.natCast_pos.mpr ho
  let δ : Rat := (4*P*O:Rat)⁻¹
  have hpos : 0 < (4*P*O:Rat) := Rat.mul_pos (Rat.mul_pos (by decide) hp') ho'
  have hδ : 4*(P:Rat)*(O*δ) = 1 := by
    rw [← Rat.mul_assoc]; exact Rat.mul_inv_cancel _ (Rat.ne_of_gt hpos)
  obtain ⟨C,N,hC,hc,hN,z,hz⟩ := directedPath L O n hL hU
    ⟨5*q,by unfold n; omega⟩ hd P Q dir δ (Rat.inv_pos.mpr hpos)
  have hK := harmonic N Q P hN hQ h
  apply Nat.le_of_not_lt
  intro hf
  have hf' := Rat.natCast_lt_natCast.mpr (show A*(P-Q) < P from hf)
  rw [Rat.natCast_mul] at hf'
  have hsub : (↑(P-Q):Rat) = (P:Rat)-Q := by
    have h' := congrArg (fun t : Nat => (t:Rat)) (Nat.sub_add_cancel (Nat.le_of_lt
      (show Q < P from h)))
    rw [Rat.natCast_add] at h'
    grind
  rw [hsub] at hf'
  have hw' := Rat.natCast_le_natCast.mpr
    (Nat.le_trans (Nat.mul_le_mul_left (8*scaleM n) hc) hw)
  rw [Rat.natCast_mul,Rat.natCast_mul] at hw'
  have hw₀ := Rat.natCast_le_natCast.mpr (show 1 ≤ scaleM n*C from Nat.mul_pos hm hC)
  rw [Rat.natCast_mul] at hw₀
  have hb' := Rat.natCast_le_natCast.mpr hb
  rw [Rat.natCast_mul,Rat.natCast_mul] at hb'
  have hs' : 0 < (sizeR n:Rat) := Rat.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 575000))
  have scale : 2*(O:Rat)*(6*((scaleM n:Rat)/sizeR n)) ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ hs'
    rw [Rat.mul_assoc,Rat.mul_assoc 6,Rat.div_mul_cancel (Rat.ne_of_gt hs'),Rat.one_mul]
    change (↑(12:Nat):Rat)*O*scaleM n ≤ sizeR n at hb'
    grind
  have hA : 2 ≤ A := Nat.pow_le_pow_right (i := 1) (by decide : 0 < 2) (by unfold a; omega)
  exact noInteger P Q A ((scaleM n:Rat)*C) _ δ O _ z
    (Rat.natCast_le_natCast.mpr (show 1 ≤ P from hP)) (Rat.natCast_pos.mpr hQ)
    (Rat.natCast_le_natCast.mpr hA) hw₀ (by change 8*((scaleM n:Rat)*C) ≤ (2^a:Nat); grind)
    scale hδ hf' hK hz

theorem optimized_laurent_power_gap :
  ∀ (w : Word) (m j : Nat),
    Valid w → w.length ≤ E w → D w ≠ 0 →
    1 ≤ m → m ≤ 216 →
    let q := m * 6 ^ j
    w.length ≤ 3830305667 ^ q / (12 * (100 * q + 1)) →
    M w ≤ 2 ^ (476 * q + 16) * (D w).natAbs
 := by
  intro w m j hv hL hn hm hu q cap
  have hd := chebyshev_30h_lcm_bound m j hm hu
  have hc := (Nat.le_div_iff_mul_le (by omega : 0 < 12*(100*q+1))).mp cap
  have ho : 0 < w.length := List.length_pos_iff.mpr hv.1
  have eq : D w = (↑(2^E w : Nat):Int) - ↑(3^w.length : Nat) := by
    simp [D]
  rw [eq] at hn ⊢
  unfold M
  rcases Nat.lt_or_ge (3^w.length) (2^E w) with h|h
  · rw [Nat.max_eq_left (Nat.le_of_lt h),
      show ((↑(2^E w : Nat):Int)-↑(3^w.length : Nat)).natAbs = 2^E w-3^w.length by omega]
    by_cases ht : E w ≤ 2*w.length
    · exact gapCore _ _ q _ _ ho h (Nat.pow_pos (by decide)) hL ht (.inl ⟨rfl,rfl⟩) hd hc
    have big : 3^w.length*2 ≤ 2^E w := by
      apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _))
      rw [← Nat.pow_mul,← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (i := 1) (by decide : 0 < 2) (show 1 ≤ 476*q+16 by omega)))
    omega
  · have hh : 2^E w < 3^w.length := by omega
    rw [Nat.max_eq_right h,
      show ((↑(2^E w : Nat):Int)-↑(3^w.length : Nat)).natAbs = 3^w.length-2^E w by omega]
    have ht : E w ≤ 2*w.length := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      rw [Nat.pow_mul]; exact Nat.le_trans h (Nat.pow_le_pow_left (by decide) _)
    exact gapCore _ _ q _ _ ho hh (Nat.pow_pos (by decide)) hL ht (.inr ⟨rfl,rfl⟩) hd hc

/- A period has 162 unit steps and 18 steps of size six. The overlap
   comparison is cross-multiplied before any rounding of the capacity. -/
private abbrev baseU := 3830305667
private def denU (q : Nat) := 12*(100*q+1)
private def Fit (q k : Nat) := 2^16*(baseU*2^476)^q ≤ 3^k
private def Link (q k : Nat) := 48*1069^k*denU q ≤ baseU^q*1000^k
private def Large (o k : Nat) := 48*1069^k < o*1000^k

private theorem fitScale (q k j : Nat) (h : Fit q k) : Fit (q*6^j) (k*6^j) := by
  unfold Fit at *
  rw [Nat.pow_mul,Nat.pow_mul 3]
  have a := Nat.pow_le_pow_left h (6^j)
  rw [Nat.mul_pow] at a
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (i := 1)
    (by decide : 0 < 2^16) (Nat.pow_pos (by decide)))) a

private theorem linkScale (q k j : Nat) (h : Link q k) : Link (q*6^j) (k*6^j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    unfold Link at *
    rw [Nat.pow_succ,← Nat.mul_assoc q,← Nat.mul_assoc k]
    have step (x : Nat) : denU (x*6) ≤ denU x ^ 6 := by
      have a : 6 ≤ denU x ^ 5 := by
        apply Nat.le_trans (by unfold denU; omega : 6 ≤ denU x)
        simpa only [Nat.pow_one] using
          Nat.pow_le_pow_right (n := denU x) (i := 1) (j := 5) (by unfold denU; omega) (by decide)
      rw [Nat.pow_succ]
      exact Nat.le_trans (by unfold denU; omega : denU (x*6) ≤ 6*denU x)
        (Nat.mul_le_mul_right _ a)
    have hx := Nat.pow_le_pow_left ih 6
    rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow] at hx
    rw [Nat.pow_mul 1069, Nat.pow_mul baseU, Nat.pow_mul 1000]
    exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 48 ≤ 48^6))
      (step _)) hx

private theorem nextLink (q k r t : Nat) (h : Link q k)
    (hd : 10*denU (q+r) ≤ 11*denU q)
    (ha : 11*1069^t ≤ 10*(baseU^r*1000^t)) : Link (q+r) (k+t) := by
  unfold Link at *
  have step : 1069^t * denU (q+r) ≤ denU q * (baseU^r*1000^t) := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 10)
    calc
      _ = 1069^t * (10*denU (q+r)) := by ac_rfl
      _ ≤ 1069^t * (11*denU q) := Nat.mul_le_mul_left _ hd
      _ = denU q * (11*1069^t) := by ac_rfl
      _ ≤ denU q * (10*(baseU^r*1000^t)) := Nat.mul_le_mul_left _ ha
      _ = _ := by ac_rfl
  rw [Nat.pow_add,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc 48,Nat.mul_assoc (48*1069^k)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ step)
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.le_of_eq (by ac_rfl))

private theorem progression (q k r t : Nat) (hq : 10*r ≤ q) (hf : Fit q k)
    (hl : Link q (k+t)) (hs : (baseU*2^476)^r ≤ 3^t)
    (ha : 11*1069^t ≤ 10*(baseU^r*1000^t)) (i : Nat) :
    Fit (q+r*i) (k+t*i) ∧ Link (q+r*i) (k+t*i+t) := by
  induction i with
  | zero => simpa using And.intro hf hl
  | succ i ih =>
    rw [Nat.mul_succ,Nat.mul_succ,← Nat.add_assoc q,← Nat.add_assoc k]
    refine ⟨?_,nextLink _ _ _ _ ih.2 (by unfold denU; omega) ha⟩
    unfold Fit
    rw [Nat.pow_add,Nat.pow_add 3,← Nat.mul_assoc]
    exact Nat.mul_le_mul ih.1 hs

private theorem firstRun (i : Nat) :
    Fit (54+1*i) (17313+321*i) ∧ Link (54+1*i) (17313+321*i+321) :=
  progression 54 17313 1 321 (by decide) (by unfold Fit; decide +kernel)
    (by unfold Link; decide +kernel) (by decide +kernel) (by decide +kernel) i

private theorem secondRun (i : Nat) :
    Fit (216+6*i) (69264+1923*i) ∧ Link (216+6*i) (69264+1923*i+1923) :=
  progression 216 69264 6 1923 (by decide) (by unfold Fit; decide +kernel)
    (by unfold Link; decide +kernel) (by decide +kernel) (by decide +kernel) i

private theorem largeLt {o k : Nat} (h : Large o k) : k < o := by
  have aux (i : Nat) : (i+15)*1000^i ≤ 48*1069^i := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc 48]
      apply Nat.le_trans _ (Nat.mul_le_mul_right _ ih)
      rw [Nat.mul_comm (1000^i),← Nat.mul_assoc,Nat.mul_right_comm (i+15)]
      exact Nat.mul_le_mul_right _ (by omega)
  have := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (aux k) h)
  omega

private theorem largeDown {o k l : Nat} (h : Large o k) (hl : l ≤ k) : Large o l := by
  unfold Large at *
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 1000 ≤ 1069) i)) h)

private theorem passBox {w : Word} (cy : Cycle 1 w) (pr : Primitive w) (bal : Balanced w 2)
    (ex : ExpComplexity w 48 1069 1000) (hL : w.length ≤ E w) (hn : D w ≠ 0)
    (m j k l : Nat) (hm : 1 ≤ m) (hu : m ≤ 216) (hk : 1 ≤ k)
    (hf : Fit (m*6^j) k) (hl : Link (m*6^j) l) :
    Large w.length k → Large w.length l := by
  intro big
  let q := m*6^j
  by_cases cap : w.length*denU q ≤ baseU^q
  · have gap := optimized_laurent_power_gap w m j cy.1 hL hn hm hu
      ((Nat.le_div_iff_mul_le (by unfold denU; omega : 0 < denU q)).mpr cap)
    have size : w.length*2^(2+(476*q+16)) ≤ 3^(k+1) := by
      have lo : w.length*4 ≤ baseU^q :=
        Nat.le_trans (Nat.mul_le_mul_left _ (by unfold denU; omega : 4 ≤ denU q)) cap
      apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_succ k))
      apply Nat.le_trans _ hf
      change _ ≤ 2^16*(baseU*2^476)^q
      rw [Nat.mul_pow,← Nat.pow_mul,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc w.length]
      exact Nat.le_trans (Nat.mul_le_mul_right _ lo) (Nat.le_of_eq (by ac_rfl))
    have logb : LogBalanced w 2 0 1 := ⟨by decide,2,bal,by simp⟩
    have eq := positive_entropy_gap_bridge 1 w 48 1069 1000 2 0 1 k (476*q+16)
      cy pr logb ex hk (largeLt big) gap (by simpa using size)
    exact False.elim (Nat.not_lt_of_ge eq big)
  · apply Nat.lt_of_mul_lt_mul_right (a := denU q)
    apply Nat.lt_of_le_of_lt hl
    rw [Nat.mul_right_comm w.length]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge cap) (Nat.pow_pos (by decide))

private theorem advancePeriod {w : Word} (cy : Cycle 1 w) (pr : Primitive w)
    (bal : Balanced w 2) (ex : ExpComplexity w 48 1069 1000)
    (hL : w.length ≤ E w) (hn : D w ≠ 0) (j : Nat)
    (h : Large w.length (17313*6^j)) : Large w.length (17313*6^(j+1)) := by
  have h6 : 0 < 6^j := Nat.pow_pos (by decide)
  have one (i : Nat) (hi : i ≤ 162) : Large w.length ((17313+321*i)*6^j) := by
    induction i with
    | zero => exact h
    | succ i ih =>
      obtain ⟨hf,hl⟩ := firstRun i
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact passBox cy pr bal ex hL hn (54+1*i) j _ _ (by omega) (by omega)
        (Nat.mul_pos (by omega) h6) (fitScale _ _ j hf) (linkScale _ _ j hl) (ih (by omega))
  have two (i : Nat) (hi : i ≤ 18) : Large w.length ((69264+1923*i)*6^j) := by
    induction i with
    | zero => exact largeDown (one 162 (by decide)) (Nat.mul_le_mul_right _ (by decide))
    | succ i ih =>
      obtain ⟨hf,hl⟩ := secondRun i
      have e : (216+6*i)*6^j = (36+i)*6^(j+1) := by
        rw [Nat.pow_succ',← Nat.mul_assoc,show (36+i)*6 = 216+6*i by omega]
      have a := fitScale _ _ j hf
      have b := linkScale _ _ j hl
      rw [e] at a b
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact passBox cy pr bal ex hL hn (36+i) (j+1) _ _ (by omega) (by omega)
        (Nat.mul_pos (by omega) h6) a b (ih (by omega))
  rw [Nat.pow_succ',← Nat.mul_assoc]
  exact two 18 (by decide)

private theorem lengthLeSum (w : Word) (h : Positive w) : w.length ≤ E w := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons e w ih =>
    have := ih (tailPos h)
    have := h e (by simp)
    rw [List.length_cons,show E (e::w) = e+E w from List.sum_cons]
    omega

theorem positive_entropy_cutoff_48 :
    ∀ (w : Word),
      Cycle 1 w → Primitive w →
      Balanced w 2 →
      ExpComplexity w 48 1069 1000 →
      w.length * 1000 ^ 17313 ≤ 48 * 1069 ^ 17313 := by
  intro w cy pr bal ex
  apply Nat.le_of_not_gt
  intro fail
  have hn : D w ≠ 0 := by
    intro eq
    have h := gapOdd cy.1
    simp [eq] at h
  have go (j : Nat) : Large w.length (17313*6^j) := by
    induction j with
    | zero => exact fail
    | succ j ih => exact advancePeriod cy pr bal ex (lengthLeSum w cy.1.2) hn j ih
  have lt := largeLt (go w.length)
  have gt := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n := w.length))
    (Nat.pow_le_pow_left (by decide : 2 ≤ 6) _)
  omega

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

/- Cyclic coordinates. Indices in a row are measured forward from its start. -/
private abbrev prev (n j : Nat) := (j+n-1)%n
private def off (n i j : Nat) := if i ≤ j then j-i else n-i+j
private def entry (w : Word) (i r : Nat) :=
  3^(w.length-1-r)*2^E ((rot w i).take r)
private def adj (w : Word) (i j : Nat) := entry w i (off w.length i j)
private def tot (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => tot f n + f n
private def col (w : Word) (c : List Int) (j : Nat) :=
  tot (fun i => c.getD i 0 * (adj w i j : Int)) w.length

private theorem gd {α : Type} (l : List α) (a : α) {i : Nat} (h : i < l.length) :
    l.getD i a = l[i] := by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]

private theorem wrap {n i r : Nat} (hi : i < n) (hr : r < n) :
    (i+r)%n = if i+r < n then i+r else i+r-n := by
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

private theorem offset {n i j : Nat} (hi : i < n) (hj : j < n) :
    off n i j < n ∧ (i+off n i j)%n = j := by
  have lt : off n i j < n := by unfold off; split <;> omega
  refine ⟨lt,?_⟩
  rw [wrap hi lt]
  unfold off; split <;> split <;> omega

private theorem offRot {n i r : Nat} (hi : i < n) (hr : r < n) :
    off n i ((i+r)%n) = r := by
  rw [wrap hi hr]; unfold off; split <;> split <;> omega

private theorem prevStep (n a : Nat) (hn : 0 < n) :
    prev n ((a+1)%n) = a%n := by
  unfold prev
  rw [show (a+1)%n+n-1 = (a+1)%n+(n-1) by omega,Nat.mod_add_mod,
    show a+1+(n-1) = a+n by omega,Nat.add_mod_right]

private theorem rotAt (w : Word) (i r : Nat) (hi : i < w.length) (hr : r < w.length) :
    (rot w i).getD r 0 = w.getD ((i+r)%w.length) 0 := by
  rw [gd _ _ (by simpa using hr : r < (rot w i).length),wrap hi hr]
  unfold rot
  split
  · rw [List.getElem_append_left (by rw [List.length_drop]; omega),List.getElem_drop,
      gd _ _ (by omega : i+r < w.length)]
  · rw [List.getElem_append_right (by rw [List.length_drop]; omega),List.getElem_take]
    rw [show i+r-w.length = r-(w.drop i).length by rw [List.length_drop]; omega,
      gd _ _ (by rw [List.length_drop]; omega : r-(w.drop i).length < w.length)]

private theorem takeNext (w : Word) (i r : Nat) (hi : i < w.length) (hr : r < w.length) :
    E ((rot w i).take (r+1)) =
    E ((rot w i).take r) + w.getD ((i+r)%w.length) 0 := by
  have h : r < (rot w i).length := by simpa using hr
  rw [List.take_succ_eq_append_getElem h,eCat,← rotAt w i r hi hr,gd _ _ h]
  simp [E]

private theorem maxMem (l : List Nat) (x : Nat) (h : x ∈ l) : x ≤ maxNatList l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [maxNatList]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

private theorem adjLe {w : Word} {i j : Nat} (hi : i < w.length) (hj : j < w.length) :
    adj w i j ≤ M_adj w := by
  unfold M_adj
  apply Nat.le_trans _ (maxMem _ _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
  exact maxMem _ _ (List.mem_map.mpr ⟨_,List.mem_range.mpr (offset hi hj).1,rfl⟩)

private theorem rowStep {w : Word} {i j : Nat} (hi : i < w.length) (hj : j < w.length) :
    (2:Int)^w.getD (prev w.length j) 0 * adj w i (prev w.length j) - 3*(adj w i j:Int) =
      if i = j then D w else 0 := by
  have hn : 0 < w.length := by omega
  by_cases eq : i = j
  · subst j
    have hp : prev w.length i = (i+(w.length-1))%w.length := by
      unfold prev; rw [show i+w.length-1 = i+(w.length-1) by omega]
    have ht := takeNext w i (w.length-1) hi (by omega)
    rw [Nat.sub_add_cancel hn,List.take_of_length_le (by simp),eRot] at ht
    rw [ite_eq_left rfl,hp,adj,adj,offRot hi (by omega),show off w.length i i = 0 by simp [off]]
    simp only [entry,Nat.sub_self,Nat.sub_zero,Nat.pow_zero,Nat.one_mul,List.take_zero,
      show E [] = 0 by rfl,Nat.mul_one,Int.natCast_pow]
    rw [D,ht,Int.pow_add,show (3:Int)^w.length = 3^(w.length-1)*3 by
      rw [← Int.pow_succ,show (w.length-1).succ = w.length by omega]]
    grind
  · obtain ⟨hr,he⟩ := offset hi hj
    obtain ⟨r,er⟩ : ∃ r, off w.length i j = r+1 := by
      unfold off; split
      · exact ⟨j-i-1,by omega⟩
      · exact ⟨w.length-i+j-1,by omega⟩
    rw [er,← Nat.add_assoc] at he
    rw [er] at hr
    have hp : prev w.length j = (i+r)%w.length := by
      rw [← he,prevStep _ _ hn]
    rw [ite_eq_right eq,hp,adj,adj,offRot hi (by omega),er,entry,entry,takeNext w i r hi (by omega),
      show w.length-1-r = w.length-1-(r+1)+1 by omega,Nat.pow_succ,Nat.pow_add]
    simp only [Int.natCast_mul,Int.natCast_pow]
    grind

private theorem totEq {f g : Nat → Int} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    tot f n = tot g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tot,tot,ih (fun i hi => h i (by omega)),h n (by omega)]

private theorem totLin (f g : Nat → Int) (a b : Int) (n : Nat) :
    tot (fun i => a*f i-b*g i) n = a*tot f n-b*tot g n := by
  induction n with
  | zero => simp [tot]
  | succ n ih => rw [tot,tot,tot,ih]; grind

private theorem totMul (f : Nat → Int) (a : Int) (n : Nat) :
    tot (fun i => a*f i) n = a*tot f n := by
  induction n with
  | zero => simp [tot]
  | succ n ih => rw [tot,tot,ih]; grind

private theorem totAdd (f g : Nat → Int) (n : Nat) :
    tot (fun i => f i + g i) n = tot f n + tot g n := by
  induction n with
  | zero => simp [tot]
  | succ n ih => rw [tot,tot,tot,ih]; grind

private theorem swapSum (f : Nat → Nat → Int) (n m : Nat) :
    tot (fun i => tot (f i) m) n = tot (fun j => tot (fun i => f i j) n) m := by
  induction n with
  | zero =>
    have h : tot (fun _ => 0) m = 0 := by induction m <;> simp_all [tot]
    exact h.symm
  | succ n ih =>
    rw [tot,ih,← totAdd]
    rfl

private theorem deltaSum (j n : Nat) (f : Nat → Int) :
    tot (fun i => if i = j then f i else 0) n = if j < n then f j else 0 := by
  induction n with
  | zero => simp [tot]
  | succ n ih =>
    rw [tot,ih]
    by_cases e : n = j
    · subst j; simp
    · simp only [ite_eq_right e,Int.add_zero,show (j < n+1) ↔ (j < n) by omega]

private theorem colStep (w : Word) (c : List Int) (j : Nat) (hj : j < w.length) :
    (2:Int)^w.getD (prev w.length j) 0 * col w c (prev w.length j) - 3*col w c j =
      D w * c.getD j 0 := by
  unfold col
  have eq := deltaSum j w.length (fun i => D w*c.getD i 0)
  rw [ite_eq_left hj] at eq
  rw [← totLin,← eq]
  apply totEq
  intro i hi
  have h := congrArg (fun t => c.getD i 0*t) (rowStep hi hj)
  by_cases e : i = j <;> simp only [e,↓reduceIte] at h ⊢ <;> grind

private theorem cyclicSum (f : Nat → Int) (n i : Nat) :
    tot (fun r => f ((i+r)%n)) n = tot f n := by
  induction i with
  | zero =>
    apply totEq
    intro r hr
    rw [Nat.zero_add,Nat.mod_eq_of_lt hr]
  | succ i ih =>
    have tel (k : Nat) : tot (fun r => f ((i+1+r)%n)) k + f (i%n) =
        tot (fun r => f ((i+r)%n)) k + f ((i+k)%n) := by
      induction k with
      | zero => simp [tot]
      | succ k hk =>
        rw [tot,tot,show i+1+k=i+(k+1) by omega]
        omega
    have h := tel n
    rw [Nat.add_mod_right,ih] at h
    omega

private theorem prefixSum (w : Word) (i k : Nat) (hk : k ≤ w.length) :
    tot (fun r => (entry w i r : Int)) k =
      (3:Int)^(w.length-k)*B ((rot w i).take k) := by
  induction k with
  | zero => simp [tot,B]
  | succ k ih =>
    have h : k < (rot w i).length := by rw [lenRot]; omega
    rw [tot,ih (by omega),List.take_succ_eq_append_getElem h,bCat,
      show w.length-k=w.length-(k+1)+1 by omega,Int.pow_succ]
    simp only [entry,List.length_cons,List.length_nil,B,Nat.pow_zero,Nat.mul_zero,
      Nat.add_zero,Nat.mul_one,Int.natCast_mul,Int.natCast_add,Int.natCast_pow,
      show w.length-1-k=w.length-(k+1) by omega]
    grind

private theorem rowSum (w : Word) (i : Nat) (hi : i < w.length) :
    tot (fun j => (adj w i j : Int)) w.length = B (rot w i) := by
  rw [← cyclicSum _ _ i]
  have h := prefixSum w i w.length (Nat.le_refl _)
  rw [List.take_of_length_le (by simp),Nat.sub_self,Int.pow_zero,Int.one_mul] at h
  apply Eq.trans _ h
  apply totEq
  intro r hr
  rw [adj,offRot hi hr]

private theorem dotSnoc (a b : List Int) (x y : Int) (hl : a.length = b.length) :
    dotInt (a++[x]) (b++[y]) = dotInt a b + x*y := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [dotInt]
  | cons u a ih =>
    cases b with
    | nil => simp at hl
    | cons v b =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      rw [List.cons_append,List.cons_append,dotInt,dotInt,ih _ hl,Int.add_assoc]

private theorem kernelSum (w : Word) (c : List Int) (h : InKernel w c) :
    tot (col w c) w.length = 0 := by
  have hd (k : Nat) (hk : k ≤ w.length) :
      tot (fun i => c.getD i 0 * (B (rot w i) : Int)) k =
        dotInt (c.take k) ((List.range k).map fun i => (B (rot w i) : Int)) := by
    induction k with
    | zero => simp [tot,dotInt]
    | succ k ih =>
      have hc : k < c.length := by rw [h.1]; omega
      rw [tot,ih (by omega),List.range_succ,List.map_append,List.map_singleton,
        List.take_succ_eq_append_getElem hc,gd _ _ hc,dotSnoc (hl := by simp; omega)]
  have eq := hd w.length (Nat.le_refl _)
  rw [List.take_of_length_le (Nat.le_of_eq h.1)] at eq
  unfold col
  rw [swapSum (fun j i => c.getD i 0 * (adj w i j : Int))]
  apply Eq.trans _ (eq.trans h.2)
  apply totEq
  intro i hi
  rw [totMul (fun j => (adj w i j:Int)),rowSum w i hi]

private theorem sumIndex (v : List Int) :
    sumInt v = tot (fun i => v.getD i 0) v.length := by
  have snoc (a : List Int) (x : Int) : sumInt (a++[x]) = sumInt a+x := by
    induction a <;> simp_all [sumInt,Int.add_assoc]
  have h (i : Nat) (hi : i ≤ v.length) : sumInt (v.take i) = tot (fun j => v.getD j 0) i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [List.take_succ_eq_append_getElem hi,snoc,ih (by omega),tot,gd _ _ hi]
  simpa using h v.length (Nat.le_refl _)

private theorem lOneIndex (c : List Int) :
    (l1Norm c : Int) = tot (fun i => ((c.getD i 0).natAbs:Int)) c.length := by
  have h (i : Nat) (hi : i ≤ c.length) :
      (↑(l1Norm (c.take i)) : Int) = tot (fun j => ((c.getD j 0).natAbs:Int)) i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [List.take_succ_eq_append_getElem hi,tot,← ih (by omega),gd _ _ hi]
      unfold l1Norm; rw [List.map_append,List.sum_append,Int.natCast_add]; simp
  simpa using h c.length (Nat.le_refl _)

private theorem copThree {w : Word} (hv : Valid w) : Nat.Coprime (D w).natAbs 3 := by
  have hn := List.length_pos_iff.mpr hv.1
  let a := Nat.gcd (D w).natAbs 3
  have ha : (a:Int) ∣ D w := Int.natAbs_dvd_natAbs.mp (Nat.gcd_dvd_left _ _)
  have hb : a ∣ 3 := Nat.gcd_dvd_right _ _
  have hc : a ∣ 3^w.length := Nat.dvd_trans hb
    (by simpa using Nat.pow_dvd_pow 3 (show 1 ≤ w.length from hn))
  have hh := Int.dvd_add ha (Int.natCast_dvd_natCast.mpr hc)
  rw [D,Int.natCast_pow,show (↑(3:Nat):Int) = 3 by rfl,Int.sub_add_cancel] at hh
  have he : a ∣ 2^E w := by
    rw [← Int.natCast_dvd_natCast,Int.natCast_pow]; exact hh
  exact (Nat.Coprime.coprime_dvd_left hb ((by decide : Nat.Coprime 3 2).pow_right _)).eq_one_of_dvd he

private def Flow (w : Word) (f : Nat → Int) (d : Int) :=
  ∀ j, j < w.length → d ∣ (2:Int)^w.getD (prev w.length j) 0 * f (prev w.length j) - 3*f j

private theorem sameDvd {a b : Int} (e : a = b) : a ∣ b := e ▸ Int.dvd_refl a

private theorem flowPath {w : Word} {f : Nat → Int} {d : Int} (h : Flow w f d)
    (hn : 0 < w.length) (r : Nat) (hr : r ≤ w.length) :
    d ∣ (2:Int)^E (w.take r)*f 0 - 3^r*f (r%w.length) := by
  induction r with
  | zero => simp [E]
  | succ r ih =>
    have step := h ((r+1)%w.length) (Nat.mod_lt _ hn)
    rw [prevStep _ _ hn,Nat.mod_eq_of_lt hr] at step
    have a := ih (by omega)
    rw [Nat.mod_eq_of_lt hr] at a
    have eq : E (w.take (r+1)) = E (w.take r) + w.getD r 0 := by
      rw [List.take_succ_eq_append_getElem hr,eCat,gd _ _ hr]
      simp [E]
    rw [eq,Int.pow_add,Int.pow_succ]
    have u := Int.dvd_mul_of_dvd_right (b := (2:Int)^w.getD r 0) a
    have v := Int.dvd_mul_of_dvd_right (b := (3:Int)^r) step
    apply Int.dvd_trans (Int.dvd_add u v)
    exact sameDvd (by grind)

private theorem flowDvd {w : Word} {f : Nat → Int} (hv : Valid w) (h : Flow w f (D w))
    (a : Int) (ha : D w ∣ a*f 0) (j : Nat) (hj : j < w.length) : D w ∣ a*f j := by
  have hp := flowPath h (by omega) j (by omega)
  rw [Nat.mod_eq_of_lt hj] at hp
  have ht : D w ∣ (3:Int)^j*(a*f j) := by
    apply Int.dvd_trans (Int.dvd_sub (Int.dvd_mul_of_dvd_right (b := (2:Int)^E (w.take j)) ha)
      (Int.dvd_mul_of_dvd_right (b := a) hp))
    exact sameDvd (by grind)
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_pow] at ht
  exact Int.natAbs_dvd_natAbs.mp (((copThree hv).pow_right j).dvd_of_dvd_mul_left ht)

private theorem flowZero {w : Word} {f : Nat → Int} (hn : D w ≠ 0)
    (h : Flow w f 0) (j : Nat) (hj : j < w.length) : f j = 0 := by
  have ht := flowPath h (by omega) w.length (Nat.le_refl _)
  rw [Int.zero_dvd,List.take_length,Nat.mod_self,← Int.sub_mul] at ht
  have hz := (Int.mul_eq_zero.mp ht).resolve_left hn
  have hp := flowPath h (by omega) j (by omega)
  rw [Int.zero_dvd,Nat.mod_eq_of_lt hj,hz,Int.mul_zero,Int.zero_sub,Int.neg_eq_zero] at hp
  exact (Int.mul_eq_zero.mp hp).resolve_left (Int.pow_ne_zero (by decide))

private theorem totDvd {d : Int} {f : Nat → Int} (n : Nat) (h : ∀ i, i < n → d ∣ f i) :
    d ∣ tot f n := by
  induction n with
  | zero => exact Int.dvd_zero _
  | succ n ih => exact Int.dvd_add (ih (fun i hi => h i (by omega))) (h n (by omega))

private abbrev divisor (w : Word) := Nat.gcd (D w).natAbs (B w)

private theorem integralCol {w : Word} {c : List Int} (hv : Valid w) (hk : InKernel w c)
    (j : Nat) (hj : j < w.length) : D w ∣ (divisor w:Int)*col w c j := by
  let f := col w c
  have h : Flow w f (D w) := by
    intro k hkw
    unfold f
    rw [colStep _ _ _ hkw]
    exact Int.dvd_mul_right _ _
  refine flowDvd hv h _ ?_ j hj
  have hn : 0 < w.length := by omega
  have part (r : Nat) (hr : r < w.length) :
      D w ∣ f 0*(entry w 0 r:Int) - 3^(w.length-1)*f r := by
    have p := flowPath h hn r (by omega)
    rw [Nat.mod_eq_of_lt hr] at p
    have ht := Int.dvd_mul_of_dvd_right (b := (3:Int)^(w.length-1-r)) p
    apply Int.dvd_trans ht
    apply sameDvd
    simp only [entry,rot,List.drop_zero,List.take_zero,List.append_nil,Int.natCast_mul,Int.natCast_pow]
    have he : (3:Int)^(w.length-1-r)*3^r = 3^(w.length-1) := by
      rw [← Int.pow_add,Nat.sub_add_cancel (by omega)]
    grind
  have total := totDvd _ part
  rw [totLin (fun r => (entry w 0 r:Int)) f, prefixSum w 0 _ (Nat.le_refl _),
    Nat.sub_self,Int.pow_zero,Int.one_mul, List.take_of_length_le (by simp),
    show rot w 0 = w by simp [rot],show tot f w.length = 0 from kernelSum w c hk,
    Int.mul_zero,Int.sub_zero] at total
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast] at total ⊢
  unfold divisor
  rw [← Nat.gcd_mul_right]
  exact Nat.dvd_gcd (Nat.dvd_mul_right _ _) (by rw [Nat.mul_comm]; exact total)

private theorem adjEquation {w : Word} {c v : List Int} {g : Int}
    (hn : D w ≠ 0) (hv : RecurrenceDual w v g c) (j : Nat) (hj : j < w.length) :
    D w * v.getD j 0 = g*col w c j := by
  let f (k : Nat) := D w * v.getD k 0 - g*col w c k
  have h : Flow w f 0 := by
    intro k hk
    rw [Int.zero_dvd]
    have a := hv.2.2 k hk
    change (2:Int)^w.getD (prev w.length k) 0 * v.getD (prev w.length k) 0 - 3*v.getD k 0 =
      g*c.getD k 0 at a
    have b := colStep w c k hk
    unfold f
    have := congrArg (fun x => D w*x) a
    have := congrArg (fun x => g*x) b
    grind
  exact Int.sub_eq_zero.mp (flowZero hn h j hj)

theorem kernel_index_dual_witness :
  ∀ (w : Word) (c : List Int),
    Valid w → D w ≠ 0 → InKernel w c →
    let g : Int := (Nat.gcd (D w).natAbs (B w) : Int)
    ∃ v : List Int,
      sumInt v = 0 ∧ RecurrenceDual w v g c ∧
      ∀ v' : List Int, sumInt v' = 0 → RecurrenceDual w v' g c → v' = v
 := by
  intro w c hv hn hk g
  let v := (List.range w.length).map fun j => g * col w c j / D w
  have len : v.length = w.length := by simp [v]
  have eq (j : Nat) (hj : j < w.length) : D w * v.getD j 0 = g*col w c j := by
    rw [gd _ _ (by omega : j < v.length)]
    unfold v
    rw [List.getElem_map,List.getElem_range]
    exact Int.mul_ediv_cancel' (integralCol hv hk j hj)
  refine ⟨v,?_,⟨len,hk.1,?_⟩,?_⟩
  · apply Int.eq_of_mul_eq_mul_left hn
    rw [sumIndex,len,← totMul,totEq eq,totMul,kernelSum w c hk,Int.mul_zero,Int.mul_zero]
  · intro j hj
    change (2:Int)^w.getD (prev w.length j) 0 * v.getD (prev w.length j) 0 -
      3*v.getD j 0 = g*c.getD j 0
    apply Int.eq_of_mul_eq_mul_left hn
    rw [Int.mul_sub,Int.mul_left_comm (D w) _ (v.getD _ _),eq _ (Nat.mod_lt _ (by omega)),
      Int.mul_left_comm (D w) 3,eq j hj]
    have := congrArg (fun t => g*t) (colStep w c j hj)
    grind
  · intro v' _ h'
    apply List.ext_getElem (h'.1.trans len.symm)
    intro j hj hj'
    have h : j < w.length := by omega
    rw [← gd _ 0 hj,← gd _ 0 hj']
    exact Int.eq_of_mul_eq_mul_left hn ((adjEquation hn h' j h).trans (eq j h).symm)

private theorem propagate {n : Nat} (P : Nat → Prop)
    (step : ∀ j, j < n → P (prev n j) → P j) (i j : Nat) (hi : i < n) (hj : j < n)
    (h : P i) : P j := by
  have go (r : Nat) : P ((i+r)%n) := by
    induction r with
    | zero => simpa [Nat.mod_eq_of_lt hi] using h
    | succ r ih =>
      apply step _ (Nat.mod_lt _ (by omega))
      rw [← Nat.add_assoc,prevStep _ _ (by omega)]
      exact ih
  exact (offset hi hj).2 ▸ go (off n i j)

private theorem noFactor {g x : Int} {p : Nat} (hg : Nat.gcd g.natAbs 6 = 1)
    (hp : p ∣ 6) (h : (p:Int) ∣ g*x) : (p:Int) ∣ x := by
  have cop := Nat.Coprime.coprime_dvd_right hp (show Nat.Coprime g.natAbs 6 from hg)
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Int.natAbs_mul] at h
  exact Int.natAbs_dvd_natAbs.mp (cop.symm.dvd_of_dvd_mul_left h)

private theorem isMem {α : Type} (l : List α) (a : α) {i : Nat} (h : i < l.length) :
    l.getD i a ∈ l := by rw [gd _ _ h]; exact List.getElem_mem h

theorem zero_arc_dual_nowhere_zero :
  ∀ (w : Word) (v c : List Int) (g : Int),
    Valid w → Nat.gcd g.natAbs 6 = 1 →
    RecurrenceDual w v g c →
    SupportsCoprime3OrOdd c →
    (∃ k : Nat, k < w.length ∧ v.getD k 0 ≠ 0) →
    ∀ j : Nat, j < w.length → v.getD j 0 ≠ 0
 := by
  rintro w v c g hw hg hv hs ⟨k,hk,hne⟩ j hj
  have hc (i : Nat) (hi : i < w.length) := isMem c 0 (i := i) (by rw [hv.2.1]; omega)
  rcases hs with hs|hs
  · intro hz
    apply hne
    refine propagate (fun i => v.getD i 0 = 0) ?_ j k hj hk hz
    intro i hi hp
    have h := hv.2.2 i hi
    change (2:Int)^w.getD (prev w.length i) 0 * v.getD (prev w.length i) 0 -
      3*v.getD i 0 = g*c.getD i 0 at h
    rw [hp,Int.mul_zero,Int.zero_sub] at h
    have hd : (3:Int) ∣ g*c.getD i 0 := ⟨-v.getD i 0,by grind⟩
    have he : c.getD i 0 = 0 := Classical.byContradiction (fun ne =>
      hs _ (hc i hi) ne (noFactor (p := 3) hg (by decide) hd))
    rw [he,Int.mul_zero] at h
    omega
  · refine propagate (fun i => v.getD i 0 ≠ 0) ?_ k j hk hj hne
    intro i hi hp hz
    have h := hv.2.2 i hi
    let a := prev w.length i
    change (2:Int)^w.getD a 0 * v.getD a 0 - 3*v.getD i 0 = g*c.getD i 0 at h
    rw [hz,Int.mul_zero,Int.sub_zero] at h
    have ha := hw.2 _ (isMem w 0 (i := a) (Nat.mod_lt _ (by omega)))
    have hd : (2:Int) ∣ g*c.getD i 0 := by
      rw [← h]
      apply Int.dvd_mul_of_dvd_left
      exact Int.natAbs_dvd_natAbs.mp (by
        rw [Int.natAbs_pow]
        simpa using Nat.pow_dvd_pow 2 (show 1 ≤ w.getD a 0 from ha))
    have he : c.getD i 0 = 0 := Classical.byContradiction (fun ne =>
      hs _ (hc i hi) ne (noFactor (p := 2) hg (by decide) hd))
    rw [he,Int.mul_zero] at h
    exact hp ((Int.mul_eq_zero.mp h).resolve_left (Int.pow_ne_zero (by decide)))

/- Center each column at half its upper bound in the zero-sum case.
   Parameters a,b are (1,0) for the direct estimate and (2,1) for centering. -/
private theorem colBound {w : Word} {c : List Int} (hc : c.length = w.length)
    (a b : Nat) (h : (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 1 ∧ sumInt c = 0))
    (j : Nat) (hj : j < w.length) : a*(col w c j).natAbs ≤ l1Norm c * M_adj w := by
  let f (i : Nat) := c.getD i 0 * (adj w i j:Int)
  let t (i : Nat) := c.getD i 0
  let u (i : Nat) := ((t i).natAbs:Int)
  let m := M_adj w
  have bound (k : Nat) (hk : k ≤ w.length) :
      (↑((a:Int)*tot f k - (b:Int)*m*tot t k).natAbs:Int) ≤ tot u k * m := by
    induction k with
    | zero => simp [tot]
    | succ k ih =>
      have he : ((a:Int)*adj w k j - (b:Int)*m).natAbs ≤ m := by
        have hl : adj w k j ≤ m := adjLe hk hj
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl,_⟩ <;> omega
      have le := Nat.mul_le_mul_left (t k).natAbs he
      have iden : (a:Int)*tot f (k+1) - (b:Int)*m*tot t (k+1) =
          ((a:Int)*tot f k - (b:Int)*m*tot t k) + t k*((a:Int)*adj w k j - (b:Int)*m) := by
        rw [tot,tot]
        change (a:Int)*(tot f k + t k*(adj w k j:Int)) - _ = _
        grind
      rw [iden,show tot u (k+1) = tot u k + u k from rfl,Int.add_mul]
      have hl : (↑(t k*((a:Int)*adj w k j - (b:Int)*m)).natAbs:Int) ≤ u k * m := by
        rw [Int.natAbs_mul]
        unfold u
        rw [← Int.natCast_mul (t k).natAbs m]
        omega
      have := ih (by omega)
      have := Int.natAbs_add_le ((a:Int)*tot f k - (b:Int)*m*tot t k)
        (t k*((a:Int)*adj w k j - (b:Int)*m))
      omega
  have eq : (b:Int)*m*tot t w.length = 0 := by
    rcases h with ⟨_,rfl⟩|⟨_,_,hz⟩
    · simp
    · rw [sumIndex,hc] at hz
      rw [show tot t w.length = 0 from hz,Int.mul_zero]
  have hl := bound w.length (Nat.le_refl _)
  have eu := lOneIndex c
  rw [hc] at eu
  rw [eq,Int.sub_zero,Int.natAbs_mul,Int.natAbs_natCast,show tot u w.length = ↑(l1Norm c) from
    eu.symm,← Int.natCast_mul] at hl
  change a*(tot f w.length).natAbs ≤ l1Norm c*m
  omega

private theorem arcWalk {w : Word} {v c : List Int} {g : Int} (h : RecurrenceDual w v g c)
    (hn : 0 < w.length) (j m : Nat) (hm : m ≤ w.length) (hz : ZeroArc c j m) :
    (2:Int)^arcExp w j m * v.getD (j%w.length) 0 =
      3^m * v.getD ((j+m)%w.length) 0 := by
  induction m with
  | zero => simp [arcExp,E]
  | succ m ih =>
    have e := ih (by omega) (fun t ht => hz t (by omega))
    have s := h.2.2 ((j+m+1)%w.length) (Nat.mod_lt _ hn)
    have z := hz m (by omega)
    rw [h.2.1,show j+1+m=j+m+1 by omega] at z
    dsimp only at s
    change (2:Int)^w.getD (prev w.length ((j+m+1)%w.length)) 0 *
      v.getD (prev w.length ((j+m+1)%w.length)) 0 - 3*v.getD ((j+m+1)%w.length) 0 =
      g*c.getD ((j+m+1)%w.length) 0 at s
    rw [prevStep _ _ hn,z,Int.mul_zero,Int.sub_eq_zero] at s
    have he : arcExp w j (m+1) = arcExp w j m + w.getD ((j+m)%w.length) 0 := by
      unfold arcExp
      rw [takeNext w _ m (Nat.mod_lt _ hn) hm,Nat.mod_add_mod]
    rw [he,Int.pow_add,Int.mul_right_comm,e,Int.pow_succ,← Nat.add_assoc]
    rw [Int.mul_assoc,Int.mul_comm (v.getD _ _),s,Int.mul_assoc]

private theorem arcEstimate {w : Word} {c : List Int} (hw : Valid w) (hd : D w ≠ 0)
    (hk : InKernel w c) (hne : ∃ i, i < w.length ∧ c.getD i 0 ≠ 0)
    (hs : SupportsCoprime3OrOdd c) (j m : Nat) (hm : m ≤ w.length) (hz : ZeroArc c j m)
    (a b : Nat) (hab : (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 1 ∧ sumInt c = 0)) :
    a*(D w).natAbs * max (3^m) (2^arcExp w j m) ≤ divisor w * l1Norm c * M_adj w := by
  let g : Int := divisor w
  obtain ⟨v,_,hv,_⟩ := kernel_index_dual_witness w c hw hd hk
  have hn := List.length_pos_iff.mpr hw.1
  have hg : Nat.gcd g.natAbs 6 = 1 := by
    change Nat.Coprime (divisor w) (2*3)
    exact Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _)
      ((copTwo (gapOdd hw)).mul_right (copThree hw))
  have ng : g ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt
    (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hd)))
  have ex : ∃ k, k < w.length ∧ v.getD k 0 ≠ 0 := by
    obtain ⟨i,hi,hc⟩ := hne
    by_cases he : v.getD i 0 = 0
    · refine ⟨prev w.length i,Nat.mod_lt _ hn,fun hp => ?_⟩
      have h := hv.2.2 i hi
      change (2:Int)^w.getD (prev w.length i) 0 * v.getD (prev w.length i) 0 -
        3*v.getD i 0 = g*c.getD i 0 at h
      rw [hp,he,Int.mul_zero,Int.mul_zero,Int.sub_zero] at h
      exact hc ((Int.mul_eq_zero.mp h.symm).resolve_left ng)
    exact ⟨i,hi,he⟩
  have nz := zero_arc_dual_nowhere_zero w v c g hw hg hv hs ex
  have upper (i : Nat) (hi : i < w.length) :
      a*(D w).natAbs*(v.getD i 0).natAbs ≤ divisor w * l1Norm c * M_adj w := by
    have he := congrArg Int.natAbs (adjEquation hd hv i hi)
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at he
    rw [Nat.mul_assoc,he,Nat.mul_left_comm, Nat.mul_assoc (divisor w)]
    exact Nat.mul_le_mul_left _ (colBound hk.1 a b hab i hi)
  have ht := congrArg Int.natAbs (arcWalk hv hn j m hm hz)
  simp only [Int.natAbs_mul,Int.natAbs_pow] at ht
  change 2^arcExp w j m * (v.getD (j%w.length) 0).natAbs =
    3^m * (v.getD ((j+m)%w.length) 0).natAbs at ht
  have cop := ((by decide : Nat.Coprime 2 3).pow_left (arcExp w j m)).pow_right m
  have left := Nat.le_of_dvd (Int.natAbs_pos.mpr (nz _ (Nat.mod_lt j hn)))
    (cop.symm.dvd_of_dvd_mul_left ⟨_,ht⟩)
  have right := Nat.le_of_dvd (Int.natAbs_pos.mpr (nz _ (Nat.mod_lt (j+m) hn)))
    (cop.dvd_of_dvd_mul_left ⟨_,ht.symm⟩)
  rcases Nat.le_total (3^m) (2^arcExp w j m) with h|h
  · rw [Nat.max_eq_right h]
    exact Nat.le_trans (Nat.mul_le_mul_left _ right) (upper _ (Nat.mod_lt _ hn))
  · rw [Nat.max_eq_left h]
    exact Nat.le_trans (Nat.mul_le_mul_left _ left) (upper _ (Nat.mod_lt _ hn))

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
  intro w c j m hw hd hk hn hs hm hz
  simpa only [Nat.one_mul] using arcEstimate hw hd hk hn hs j m hm hz 1 0 (.inl ⟨rfl,rfl⟩)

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
  intro w c j m hw hd hk hb hn hs hm hz
  exact arcEstimate hw hd hk hn hs j m hm hz 2 1 (.inr ⟨rfl,rfl,hb⟩)

end SturmianCollision
