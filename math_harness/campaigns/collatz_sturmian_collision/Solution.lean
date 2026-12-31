/- Circular factor collisions for positive odd walks with signed offset. -/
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

-- Binary walk lemmas from collatz_single_run_laurent.
private def ones : Word → Nat
  | [] => 0
  | a :: w => (if a then 1 else 0) + ones w

/- Concatenation and the exact integer walk carried by a closing word. -/
private theorem qPow (w : Word) : threes w = 3^ones w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [threes,ones,ih,Nat.pow_add]; cases a <;> simp

private theorem qPos (w : Word) : 0 < threes w := by
  rw [qPow]; exact Nat.pow_pos (by decide)

private theorem pCons (a : Bool) (w : Word) : twos (a::w) = 2*twos w := by
  simp [twos,Nat.pow_succ,Nat.mul_comm]

private theorem catP (u v : Word) : twos (u++v) = twos u*twos v := by
  simp [twos,Nat.pow_add]

private theorem catO (u v : Word) : ones (u++v) = ones u+ones v := by
  induction u <;> simp_all [ones,Nat.add_assoc]

private theorem catQ (u v : Word) : threes (u++v) = threes u*threes v := by
  rw [qPow,catO,Nat.pow_add,qPow,qPow]

private theorem catB (u v : Word) : B (u++v) = threes v*B u + twos u*B v := by
  induction u with
  | nil => simp [B,twos]
  | cons b u ih =>
    rw [List.cons_append,B,B,pCons,ih,catQ]
    cases b <;> simp <;> grind

private theorem positiveB (w : Word) (h : 0 < ones w) : 0 < B w := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    cases a with
    | false => simp [ones] at h; simpa [B] using Nat.mul_pos (by decide : 0 < 2) (ih h)
    | true => exact Nat.add_pos_left (qPos w) _

private def Walk (w : Word) (x z : Nat) := twos w*z = threes w*x+B w

private theorem firstStep {w : Word} {x z : Nat} {b : Bool} (h : Walk (b::w) x z) :
    ∃ y, 2*y = (if b then 3*x+1 else x) ∧ Walk w y z := by
  have e : 2*(twos w*z) = threes w*(if b then 3*x+1 else x) + 2*B w := by
    unfold Walk at h
    rw [pCons,threes,B] at h
    cases b <;> simp_all <;> grind
  have co : Nat.Coprime 2 (threes w) := by
    rw [qPow]; exact Nat.Coprime.pow_right _ (by decide)
  have hd : 2 ∣ threes w*(if b then 3*x+1 else x) :=
    (Nat.dvd_add_left (Nat.dvd_mul_right 2 (B w))).mp (by rw [← e]; exact Nat.dvd_mul_right _ _)
  obtain ⟨y,hy⟩ := co.dvd_of_dvd_mul_left hd
  refine ⟨y,hy.symm,?_⟩
  unfold Walk
  rw [hy] at e
  grind

private theorem walkSplit (u v : Word) (x z : Nat) (h : Walk (u++v) x z) :
    ∃ y, Walk u x y ∧ Walk v y z := by
  induction u generalizing x with
  | nil => exact ⟨x,by simp [Walk,twos,threes,B],h⟩
  | cons b u ih =>
    obtain ⟨t,ht,he⟩ := firstStep (w := u++v) (b := b) h
    obtain ⟨y,hy,hv⟩ := ih t he
    refine ⟨y,?_,hv⟩
    unfold Walk at hy ⊢
    rw [pCons,threes,B]
    have eq := congrArg (fun z => threes u*z) ht
    cases b <;> simp_all <;> grind

private theorem walkJoin {u v : Word} {x y z : Nat} (hu : Walk u x y) (hv : Walk v y z) :
    Walk (u++v) x z := by
  unfold Walk at *
  rw [catP,catQ,catB,Nat.mul_assoc,hv,Nat.mul_add,
    ← Nat.mul_assoc, Nat.mul_comm (twos u) (threes v), Nat.mul_assoc,hu]
  grind

private theorem cutsOfNoWalk (w : Word) (ho : 0 < ones w)
    (h : ∀ x, Walk w x x → False) : Cuts w := by
  intro u v e hd
  have hv : 0 < ones (v++u) := by rw [catO,Nat.add_comm,← catO,← e]; exact ho
  obtain ⟨x,hx⟩ := hd
  have hl : threes (v++u) < twos (v++u) := by
    have := positiveB _ hv
    by_cases hh : twos (v++u) ≤ threes (v++u)
    · rw [Nat.sub_eq_zero_of_le hh,Nat.zero_mul] at hx; omega
    omega
  have hw : Walk (v++u) x x := by
    unfold Walk
    rw [hx,Nat.sub_mul]
    have := Nat.mul_le_mul_right x (Nat.le_of_lt hl)
    omega
  obtain ⟨y,h₁,h₂⟩ := walkSplit v u x x hw
  apply h y
  rw [e]; exact walkJoin h₂ h₁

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

private def Positive (w : Word) := ∀ e ∈ w, 0 < e

private theorem tailPos {e : Nat} {t : Word} (h : Positive (e :: t)) : Positive t :=
  fun a ha => h a (List.mem_cons_of_mem _ ha)

private theorem expandCons (e : Nat) (t : Word) :
    expand (e :: t) = (true :: List.replicate (e-1) false) ++ expand t := by
  simp [expand]

private theorem zeros (n : Nat) :
    SingleRunLaurent.threes (List.replicate n false) = 1 ∧
    SingleRunLaurent.B (List.replicate n false) = 0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => simp [List.replicate_succ, SingleRunLaurent.threes, SingleRunLaurent.B, ih]

private theorem tileWalk {e x y : Nat} (he : 0 < e) :
    SingleRunLaurent.Walk (true :: List.replicate (e-1) false) x y ↔
      2 ^ e * y = 3 * x + 1 := by
  simp [SingleRunLaurent.Walk, SingleRunLaurent.twos, SingleRunLaurent.threes,
    SingleRunLaurent.B, zeros, Nat.sub_add_cancel he]

private theorem liftWalk {w : Word} {x y : Nat} (p : Positive w) (h : Walk 1 w x y) :
    SingleRunLaurent.Walk (expand w) x y := by
  induction w generalizing x with
  | nil => simp [Walk] at h; simp [SingleRunLaurent.Walk, expand, SingleRunLaurent.twos,
      SingleRunLaurent.threes, SingleRunLaurent.B, h]
  | cons e t ih =>
    obtain ⟨z,_,hz,ht⟩ := h
    rw [expandCons]
    apply SingleRunLaurent.walkJoin _ (ih (tailPos p) ht)
    apply (tileWalk (p e (by simp))).mpr
    rw [← Int.ofNat_inj, Int.natCast_mul, Int.natCast_pow, Int.natCast_add, Int.natCast_mul]
    exact hz.symm

private theorem lowerWalk {w : Word} {x y : Nat} (p : Positive w)
    (h : SingleRunLaurent.Walk (expand w) x y) :
    (w ≠ [] → OddPos x) ∧ (OddPos y → Walk 1 w x y) := by
  induction w generalizing x with
  | nil =>
    simp [SingleRunLaurent.Walk, expand, SingleRunLaurent.twos, SingleRunLaurent.threes,
      SingleRunLaurent.B] at h
    simp [Walk,h]
  | cons e t ih =>
    rw [expandCons] at h
    obtain ⟨z,hz,ht⟩ := SingleRunLaurent.walkSplit _ _ _ _ h
    have he := p e (by simp)
    have eq := (tileWalk he).mp hz
    have even : 2 ∣ 3*x+1 := by
      rw [← eq, ← Nat.sub_add_cancel he, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
      exact Nat.dvd_mul_right _ _
    refine ⟨fun _ => by unfold OddPos; omega, fun hy => ?_⟩
    obtain ⟨ho,hw⟩ := ih (tailPos p) ht
    have hw' := hw hy
    refine ⟨z,?_,?_,hw'⟩
    · by_cases hn : t = []
      · subst t; simp [Walk] at hw'; exact hw' ▸ hy
      · exact ho hn
    · have eq' := congrArg (fun n : Nat => (n : Int)) eq
      simp only [Int.natCast_mul,Int.natCast_pow,Int.natCast_add] at eq'
      exact eq'.symm

theorem cuts_iff_no_cycle :
  ∀ w : Word, Valid w → (SingleRunLaurent.Cuts (expand w) ↔ ¬ Cycle 1 w)
 := by
  intro w h
  constructor
  · rintro c ⟨_,x,_,hw⟩
    have ha := liftWalk h.2 hw
    unfold SingleRunLaurent.Walk at ha
    apply c [] (expand w) rfl
    rw [List.append_nil]
    exact ⟨x, by rw [Nat.sub_mul,ha]; omega⟩
  · intro hn
    apply SingleRunLaurent.cutsOfNoWalk
    · obtain ⟨hne,_⟩ := h
      cases w with
      | nil => contradiction
      | cons e t => simp [expandCons, SingleRunLaurent.ones]; omega
    · intro x hx
      obtain ⟨ho,hw⟩ := lowerWalk h.2 hx
      exact hn ⟨h,x,ho h.1,hw (ho h.1)⟩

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

theorem factor_collision_divisibility :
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

private def residue (L O t i : Nat) := (t + i * L) % O

private theorem resInj {L O : Nat} (p : Params L O) (t i j : Nat)
    (hi : i < O) (hj : j < O) (eq : residue L O t i = residue L O t j) : i = j := by
  have co : Nat.Coprime O L := Nat.Coprime.symm p.2.2
  have aux : ∀ a b, a < O → residue L O t a = residue L O t b → a ≤ b := by
    intro a b ha h
    obtain ⟨u,v,hu⟩ := Nat.mod_eq_mod_iff.mp h
    have hd : O ∣ (a-b)*L := by
      rw [Nat.sub_mul, show a*L - b*L = v*O - u*O by omega]
      exact Nat.dvd_sub (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
    have hz := Nat.mod_eq_zero_of_dvd (co.dvd_of_dvd_mul_right hd)
    rw [Nat.mod_eq_of_lt (by omega)] at hz
    omega
  exact Nat.le_antisymm (aux i j hi eq) (aux j i hj eq.symm)

private theorem hit {L O : Nat} (p : Params L O) (t s : Nat) (hs : s < O) :
    ∃ i, i < O ∧ residue L O t i = s := by
  apply Classical.byContradiction
  intro hn
  have hm := List.mem_range.mpr hs
  have h := countCover (residue L O t) O ((List.range O).erase s)
    (fun i hi => (List.mem_erase_of_ne (show residue L O t i ≠ s from
      fun eq => hn ⟨i,hi,eq⟩)).mpr (List.mem_range.mpr (Nat.mod_lt _ (by omega))))
    (resInj p t)
  rw [List.length_erase_of_mem hm,List.length_range] at h
  omega

-- The intercept t records the remainder at the beginning of a circular block.
private def Phase (w : Word) (L O t : Nat) : Prop :=
  w.length = O ∧ t < O ∧ ∀ r, r ≤ O → E (w.take r) = (t + r * L) / O

private theorem mechPhase {L O : Nat} (p : Params L O) : Phase (mech L O) L O 0 := by
  have ho := p.1
  refine ⟨by simp [mech],by omega,?_⟩
  intro r hr
  rw [mech,← List.map_take,List.take_range,Nat.min_eq_left hr,Nat.zero_add]
  clear hr
  induction r with
  | zero => simp [E]
  | succ r ih =>
    rw [List.range_succ,List.map_append,eCat,ih]
    simp only [List.map_cons,List.map_nil,E,List.sum_cons,List.sum_nil,Nat.add_zero]
    exact Nat.add_sub_of_le (Nat.div_le_div_right (Nat.mul_le_mul_right L (Nat.le_succ r)))

private theorem phaseTotal {L O t : Nat} {w : Word} (h : Phase w L O t) : E w = L := by
  have e := h.2.2 O (by omega)
  rw [List.take_of_length_le (Nat.le_of_eq h.1),Nat.add_mul_div_left _ _ (by have := h.2.1; omega),
    Nat.div_eq_of_lt h.2.1,Nat.zero_add] at e
  exact e

private theorem phaseRot {L O t : Nat} {w : Word} (h : Phase w L O t) (i : Nat)
    (hi : i < O) : Phase (rot w i) L O (residue L O t i) := by
  have hl := h.1
  have ho : 0 < O := by omega
  refine ⟨by simpa using hl,Nat.mod_lt _ ho,?_⟩
  intro r hr
  have sum : E (w.take i) + E ((rot w i).take r) = (t + (i+r)*L)/O := by
    rw [rot,List.take_append,List.length_drop]
    by_cases hs : i+r ≤ O
    · rw [show r - (w.length - i) = 0 by omega,List.take_zero,List.append_nil,
        List.take_drop,show w.take i = (w.take (i+r)).take i by
          rw [List.take_take,Nat.min_eq_left (by omega)],← eCat,List.take_append_drop]
      exact h.2.2 _ hs
    · let a := r - (w.length-i)
      rw [List.take_of_length_le (l := w.drop i) (i := r) (by rw [List.length_drop]; omega),List.take_take,
        Nat.min_eq_left (by omega),eCat,← Nat.add_assoc,← eCat,List.take_append_drop,
        phaseTotal h,h.2.2 _ (by omega)]
      rw [show t + (i+r)*L = t + a*L + O*L by
        rw [Nat.add_assoc,← Nat.add_mul,show a+O=i+r by unfold a; omega],
        Nat.add_mul_div_left _ _ ho,Nat.add_comm L]
  rw [h.2.2 i (by omega)] at sum
  have eq : t + (i+r)*L = (residue L O t i + r*L) + O*((t+i*L)/O) := by
    unfold residue
    rw [Nat.add_mul]
    have := Nat.mod_add_div (t+i*L) O
    omega
  rw [eq,Nat.add_mul_div_left _ _ ho] at sum
  omega

private theorem phaseEq {L O t : Nat} {w : Word} (h : Phase w L O t)
    (r : Nat) (hr : r ≤ O) :
    O * E (w.take r) + residue L O t r = t + r * L := by
  rw [h.2.2 r hr]; exact Nat.div_add_mod _ _

private theorem phaseLe {L O t s : Nat} {w : Word} (p : Params L O)
    (h : Phase w L O t) (g : Phase w L O s) : t ≤ s := by
  obtain ⟨i,hi,he⟩ := hit p t 0 (by have := p.1; omega)
  have := phaseEq h i (by omega)
  have := phaseEq g i (by omega)
  omega

private theorem phasePrim {L O t : Nat} {w : Word} (p : Params L O)
    (h : Phase w L O t) : Primitive w := by
  intro i j hi hj eq
  rw [h.1] at hi hj
  have a := phaseRot h i hi
  have b := phaseRot h j hj
  rw [eq] at a
  exact resInj p t i j hi hj (Nat.le_antisymm (phaseLe p a b) (phaseLe p b a))

private theorem mechValid {L O : Nat} (p : Params L O) : Valid (mech L O) := by
  have ho := p.1
  have hl := p.2.1
  constructor
  · simp [mech]; omega
  · intro e he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    have h := Nat.div_le_div_right (c := O)
      (show j*L + O*1 ≤ (j+1)*L by rw [Nat.add_mul,Nat.one_mul,Nat.mul_one]; omega)
    rw [Nat.add_mul_div_left _ _ (by omega)] at h
    omega

private theorem samePrefix (x y : Word) (m : Nat) (hx : m ≤ x.length) (hy : m ≤ y.length)
    (h : ∀ r, r ≤ m → E (x.take r) = E (y.take r)) : x.take m = y.take m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have a := ih (by omega) (by omega) (fun r hr => h r (by omega))
    have b := h (m+1) (by omega)
    rw [List.take_succ_eq_append_getElem hx,List.take_succ_eq_append_getElem hy,a,
      eCat,eCat] at b
    have eq := Nat.add_left_cancel b
    simp [E] at eq
    rw [List.take_succ_eq_append_getElem hx,List.take_succ_eq_append_getElem hy,a,eq]

private theorem splitTwo {x : Word} {m a b : Nat} (hl : x.length = m+2)
    (h₁ : E (x.take (m+1)) = E (x.take m) + a)
    (h₂ : E x = E (x.take (m+1)) + b) :
    x = x.take m ++ [a,b] := by
  have f := List.take_succ_eq_append_getElem (l := x) (i := m) (by omega)
  have g := List.take_succ_eq_append_getElem (l := x) (i := m+1) (by omega)
  rw [List.take_of_length_le (by omega)] at g
  rw [f,eCat] at h₁
  have ha := Nat.add_left_cancel h₁
  have hb : E [x[m+1]'(by omega)] = b := by
    apply Nat.add_left_cancel (n := E (x.take (m+1)))
    rw [← eCat,← g,h₂]
  simp [E] at ha hb
  exact g.trans (by rw [f,ha,hb,List.append_assoc]; rfl)

private theorem remPos {L O : Nat} (p : Params L O) : 0 < L%O := by
  have ho := p.1
  have h : residue L O 0 1 ≠ residue L O 0 0 :=
    fun eq => absurd (resInj p 0 1 0 (by omega) (by omega) eq) (by decide)
  simp [residue] at h
  omega

-- Intercepts L%O-1 and L%O first disagree at prefix length O-1.
-- The second intercept reaches residue zero there, and nowhere earlier.
private theorem twoPhases {L O : Nat} {x y : Word} (p : Params L O)
    (hx : Phase x L O (L%O-1)) (hy : Phase y L O (L%O)) :
    ∃ v : Word, v.length = O-2 ∧ x = v ++ [L/O,L/O+1] ∧ y = v ++ [L/O+1,L/O] := by
  have ho := p.1
  have hr := Nat.mod_lt L (show 0 < O by omega)
  have hrp := remPos p
  let m := O-2
  have hmo : (m+1).succ = O := by unfold m; omega
  have last : residue L O (L%O) (m+1) = 0 := by
    rw [residue,Nat.mod_add_mod,Nat.add_comm L,← Nat.succ_mul, hmo,Nat.mul_mod_right]
  have cmp (r : Nat) (rr : r ≤ m+1) :
      O * E (x.take r) + residue L O (L%O-1) r + 1 =
        O * E (y.take r) + residue L O (L%O) r := by
    rw [phaseEq hx r (by omega),phaseEq hy r (by omega)]; omega
  have bounds (s r : Nat) : residue L O s r < O := Nat.mod_lt _ (by omega)
  have common (r : Nat) (rr : r ≤ m) : E (x.take r) = E (y.take r) := by
    have nz : residue L O (L%O) r ≠ 0 := by
      intro he
      have := resInj p (L%O) r (m+1) (by omega) (by omega) (he.trans last.symm)
      omega
    have eq := cmp r (by omega)
    have := bounds (L%O-1) r
    have := bounds (L%O) r
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      apply Nat.lt_of_mul_lt_mul_left (a := O)
      rw [Nat.mul_succ]; omega
    · apply Nat.le_of_lt_succ
      apply Nat.lt_of_mul_lt_mul_left (a := O)
      rw [Nat.mul_succ]; omega
  have ylast : E (y.take (m+1)) + L/O = L := by
    have h := phaseEq hy (m+1) (by omega)
    rw [last] at h
    have h' : (m+1)*L + L = O*L := by rw [← Nat.succ_mul,hmo]
    have := Nat.mod_add_div L O
    apply Nat.eq_of_mul_eq_mul_left (show 0 < O by omega)
    rw [Nat.mul_add]; omega
  have xlast : E (x.take (m+1)) + 1 = E (y.take (m+1)) := by
    have h := cmp (m+1) (by omega)
    rw [last] at h
    have := bounds (L%O-1) (m+1)
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      apply Nat.lt_of_mul_lt_mul_left (a := O)
      rw [Nat.mul_succ,Nat.mul_succ]; omega
    · apply Nat.le_of_mul_le_mul_left _ (show 0 < O by omega)
      rw [Nat.mul_succ]; omega
  have pen : E (y.take m) + (L/O+1) = E (y.take (m+1)) := by
    have h := phaseEq hy m (by omega)
    have g := phaseEq hy (m+1) (by omega)
    rw [last,Nat.succ_mul] at g
    have := bounds (L%O) m
    have := Nat.mod_add_div L O
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      apply Nat.lt_of_mul_lt_mul_left (a := O)
      rw [Nat.mul_add,Nat.mul_succ,Nat.mul_succ]; omega
    · apply Nat.le_of_lt_succ
      apply Nat.lt_of_mul_lt_mul_left (a := O)
      rw [Nat.mul_succ,Nat.mul_add,Nat.mul_succ]; omega
  have lx := hx.1
  have ly := hy.1
  have eq := samePrefix x y m (by omega) (by omega) common
  refine ⟨y.take m,by rw [List.length_take]; omega,?_,?_⟩
  · rw [← eq]
    have := common m (by omega)
    exact splitTwo (by omega) (by omega) (by rw [phaseTotal hx]; omega)
  · exact splitTwo (by omega) pen.symm (by rw [phaseTotal hy]; omega)

private theorem swapDiff (v : Word) (a : Nat) :
    (B (v ++ [a+1,a]) : Int) - B (v ++ [a,a+1]) = (2:Int)^(E v+a) := by
  have eq : B (v ++ [a+1,a]) = B (v ++ [a,a+1]) + 2^(E v+a) := by
    rw [bCat,bCat,Nat.pow_add]
    simp [B,Nat.pow_succ]
    grind
  rw [eq,Int.natCast_add,Int.natCast_pow]
  exact (show ∀ u z : Int, u + z - u = z from by intros; omega) _ _

theorem sturmian_factor_collision :
  ∀ (w : Word) (L O : Nat), Sturmian w L O →
    Valid w ∧ w.length = O ∧ E w = L ∧ Primitive w ∧
    ∃ (i j : Nat) (v : Word), i < O ∧ j < O ∧ i ≠ j ∧ v.length = O - 2 ∧
      rot w i = v ++ [L / O, L / O + 1] ∧
      rot w j = v ++ [L / O + 1, L / O] ∧
      (B (rot w j) : Int) - (B (rot w i) : Int) = (2 : Int) ^ (E v + L / O)
 := by
  rintro w L O ⟨p,k,hk,rfl⟩
  have h := phaseRot (mechPhase p) k hk
  have hO := p.1
  have hl := h.1
  have hr := Nat.mod_lt L (show 0 < O by omega)
  have hp := remPos p
  refine ⟨⟨fun e => by rw [e,List.length_nil] at hl; omega,
    posRot (mechValid p).2 k⟩,hl,phaseTotal h,phasePrim p h,?_⟩
  obtain ⟨i,hi,ei⟩ := hit p (residue L O 0 k) (L%O-1) (by omega)
  obtain ⟨j,hj,ej⟩ := hit p (residue L O 0 k) (L%O) hr
  have a := phaseRot h i hi
  have b := phaseRot h j hj
  rw [ei] at a
  rw [ej] at b
  obtain ⟨v,hv,ex,ey⟩ := twoPhases p a b
  exact ⟨i,j,v,hi,hj,fun e => by subst j; omega,hv,ex,ey,by rw [ex,ey]; exact swapDiff _ _⟩

theorem sturmian_gap_dvd :
  ∀ (d : Int) (w : Word) (L O : Nat), Sturmian w L O → Cycle d w → D w ∣ d
 := by
  intro d w L O st cy
  obtain ⟨_,hl,_,_,i,j,v,hi,hj,_,_,ex,ey,_⟩ := sturmian_factor_collision w L O st
  have h := factor_collision_divisibility d w v _ _ j i cy (by omega) (by omega) ey ex
  have diff := swapDiff [] (L/O)
  simp only [List.nil_append, E,List.sum_nil,Nat.zero_add] at diff
  rw [diff,Int.mul_comm] at h
  exact stripTwo cy.1 _ h

-- Elementary gap classification. Reduce exponents only after certifying the period.
private theorem period (a m k n : Nat) (h : a^k % m = 1) :
    a^n % m = a^(n%k) % m := by
  calc
    _ = a^(n%k + k*(n/k)) % m := by rw [Nat.mod_add_div]
    _ = _ := by
      rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod (a^k),h,Nat.one_pow]
      simp

private theorem highPow {n k : Nat} (h : k ≤ n) :
    2^n % 2^k = 0 := by
  rw [← Nat.sub_add_cancel h,Nat.pow_add,Nat.mul_mod_left]

private theorem gapFive {L O : Nat} (p : Params L O) (eq : 2^L = 3^O + 5) :
    O = 3 ∧ L = 5 := by
  obtain ⟨ho,hl,_⟩ := p
  by_cases h : 6 ≤ L
  · have h64 : 2^L % 64 = 0 := highPow (k := 6) h
    have a := period 3 64 16 O (by decide)
    have table : ∀ i : Fin 16, 3^i.val % 64 = 59 → i.val = 11 := by decide
    have r : O%16 = 11 := table ⟨O%16,by omega⟩ (by change 3^(O%16)%64 = 59; omega)
    have b := period 3 17 16 O (by decide)
    rw [r,show 3^11%17 = 7 by decide] at b
    have c := period 2 17 8 L (by decide)
    have miss : ∀ i : Fin 8, 2^i.val % 17 ≠ 12 := by decide
    exact False.elim (miss ⟨L%8,by omega⟩ (by change 2^(L%8)%17 = 12; omega))
  · have small : ∀ l : Fin 6, ∀ o : Fin 5, 2 ≤ o.val → o.val < l.val →
        2^l.val = 3^o.val + 5 → o.val = 3 ∧ l.val = 5 := by decide
    exact small ⟨L,by omega⟩ ⟨O,by omega⟩ ho hl eq

private theorem gapMinus {L O : Nat} (p : Params L O) (ev : O%2 = 0)
    (eq : 3^O = 2^L + 1) : O = 2 ∧ L = 3 := by
  let n := 3^(O/2)
  have odd : n%2 = 1 := oddThree _
  have sq : n*n = 2^L+1 := by
    unfold n
    rw [← Nat.pow_add,show O/2+O/2 = O by omega,eq]
  have fac : (n-1)*(n+1) = 2^L := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,sq,Nat.add_assoc,
      Nat.add_comm 1 n,Nat.add_sub_cancel]
  have two (a : Nat) (ha : a%4 = 2) (hd : a ∣ 2^L) : a = 2 := by
    have h := copTwo (n := a/2) (by omega)
    have dv : a/2 ∣ a := ⟨2,by omega⟩
    have := (h.pow_right L).eq_one_of_dvd (Nat.dvd_trans dv hd)
    omega
  have hn : n = 3 := by
    by_cases h : (n-1)%4 = 2
    · have := two _ h ⟨n+1,fac.symm⟩
      omega
    · have alt : ∀ z : Nat, z%2 = 1 → (z-1)%4 ≠ 2 → (z+1)%4 = 2 := by
        intro z hz hne
        have hm := Nat.mod_mod_of_dvd z (show 2 ∣ 4 by decide)
        have hz' : z%4 = 1 ∨ z%4 = 3 := by omega
        rcases hz' with h1|h3
        · rw [Nat.add_mod,h1]
        · have e : z-1 = 2 + 4*(z/4) := by have := Nat.mod_add_div z 4; omega
          rw [e,Nat.add_mul_mod_self_left] at hne
          exact False.elim (hne rfl)
      have := two (n+1) (alt n odd h) ⟨n-1,by rw [Nat.mul_comm,fac]⟩
      have hmin : 3^1 ≤ n := Nat.pow_le_pow_right (by decide) (by have := p.1; omega)
      omega
  rw [hn] at sq
  have l := (Nat.pow_right_inj (a := 2) (by decide)).mp
    (show 2^L = 2^3 by omega)
  have o := (Nat.pow_right_inj (a := 3) (by decide)).mp
    (show 3^O = 3^2 by omega)
  exact ⟨o,l⟩

private theorem smallGap {L O : Nat} (p : Params L O)
    (lo : 3^O ≤ 2^L + 7) (hi : 2^L ≤ 3^O + 7) :
    (O = 2 ∧ L = 3) ∨ (O = 3 ∧ L = 5) := by
  obtain ⟨ho,hl,hg⟩ := p
  have h8 : 2^L % 8 = 0 := highPow (k := 3) (by omega)
  have a := period 3 8 2 O (by decide)
  have b := period 2 3 2 L (by decide)
  have c : 3^O%3 = 0 := by
    rw [← Nat.sub_add_cancel (show 1 ≤ O by omega),Nat.pow_add,Nat.pow_one,Nat.mul_mod_left]
  have r : 2^L%3 = 1 ∧ L%2 = 0 ∨ 2^L%3 = 2 ∧ L%2 = 1 := by
    rcases (show L%2 = 0 ∨ L%2 = 1 by omega) with h|h <;> rw [h] at b <;> omega
  rcases (show O%2 = 0 ∨ O%2 = 1 by omega) with h|h
  · rw [h] at a
    have : L%2 ≠ 0 := by
      intro he
      have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero he) (Nat.dvd_of_mod_eq_zero h)
      rw [hg] at hd; omega
    exact .inl (gapMinus ⟨ho,hl,hg⟩ h (by omega))
  · rw [h] at a
    exact .inr (gapFive ⟨ho,hl,hg⟩ (by omega))

private theorem smallCycle {w : Word} {d : Int} {L O : Nat}
    (st : Sturmian w L O) (cy : Cycle d w) (hd : d.natAbs ≤ 7) (hn : d ≠ 0) :
    (d = 5 ∧ O = 3 ∧ L = 5) ∨ (d < 0 ∧ O = 2 ∧ L = 3 ∧ D w = -1) := by
  have dv := sturmian_gap_dvd d w L O st cy
  have le := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr dv)
  obtain ⟨_,hl,he,_⟩ := sturmian_factor_collision w L O st
  have e : D w = ((2^L : Nat) : Int) - ((3^O : Nat) : Int) := by
    rw [D,hl,he,Int.natCast_pow,Int.natCast_pow]; rfl
  obtain ⟨hv,x,hx,hw⟩ := cy
  have h := cycleEq hw
  have hp : (0:Int) < B w := by have := bPos hv.1; omega
  have xx := hx.1
  rcases smallGap st.1 (by omega) (by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have ed : D w = -1 := e
    rw [ed] at h
    refine .inr ⟨?_,rfl,rfl,ed⟩
    apply Int.lt_of_not_ge
    intro hge
    have := Int.mul_nonneg hge (Int.le_of_lt hp)
    omega
  · have ed : D w = 5 := e
    rw [ed] at h dv
    have pos : 0 < d := by
      apply Int.lt_of_not_ge
      intro hle
      have := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt hp)
      omega
    exact .inl ⟨by omega,rfl,rfl⟩

private theorem reducedGap {w : Word} {d : Int} (cy : ReducedCycle d w) :
    d.natAbs ∣ (D w).natAbs := by
  obtain ⟨_,x,_,hg,hw⟩ := cy
  have eq := congrArg Int.natAbs (cycleEq hw)
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast] at eq
  have co : Nat.Coprime d.natAbs x := Nat.Coprime.symm hg
  apply co.dvd_of_dvd_mul_right
  exact ⟨_,eq⟩

private theorem forgetReduced {w : Word} {d : Int} (cy : ReducedCycle d w) :
    Cycle d w := by
  obtain ⟨v,x,h,_,hw⟩ := cy
  exact ⟨v,x,h,hw⟩

private theorem fiveWitness {w : Word} (h : Sturmian w 5 3) : ReducedCycle 5 w := by
  have hv := (sturmian_factor_collision _ _ _ h).1
  obtain ⟨_,j,hj,rfl⟩ := h
  refine ⟨hv,?_⟩
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
  · exact ⟨23,by unfold OddPos; decide,by decide,37,by unfold OddPos; decide,rfl,29,by unfold OddPos; decide,rfl,23,by unfold OddPos; decide,rfl,rfl⟩
  · exact ⟨37,by unfold OddPos; decide,by decide,29,by unfold OddPos; decide,rfl,23,by unfold OddPos; decide,rfl,37,by unfold OddPos; decide,rfl,rfl⟩
  · exact ⟨29,by unfold OddPos; decide,by decide,23,by unfold OddPos; decide,rfl,37,by unfold OddPos; decide,rfl,29,by unfold OddPos; decide,rfl,rfl⟩

private theorem negWitness {w : Word} {d : Int} (h : Sturmian w 3 2)
    (hd : d = -1 ∨ d = -5 ∨ d = -7) : Cycle d w := by
  have hv := (sturmian_factor_collision _ _ _ h).1
  obtain ⟨_,j,hj,rfl⟩ := h
  refine ⟨hv,?_⟩
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · rcases hd with rfl|rfl|rfl
    · exact ⟨5,by unfold OddPos; decide,7,by unfold OddPos; decide,rfl,5,by unfold OddPos; decide,rfl,rfl⟩
    · exact ⟨25,by unfold OddPos; decide,35,by unfold OddPos; decide,rfl,25,by unfold OddPos; decide,rfl,rfl⟩
    · exact ⟨35,by unfold OddPos; decide,49,by unfold OddPos; decide,rfl,35,by unfold OddPos; decide,rfl,rfl⟩
  · rcases hd with rfl|rfl|rfl
    · exact ⟨7,by unfold OddPos; decide,5,by unfold OddPos; decide,rfl,7,by unfold OddPos; decide,rfl,rfl⟩
    · exact ⟨35,by unfold OddPos; decide,25,by unfold OddPos; decide,rfl,35,by unfold OddPos; decide,rfl,rfl⟩
    · exact ⟨49,by unfold OddPos; decide,35,by unfold OddPos; decide,rfl,49,by unfold OddPos; decide,rfl,rfl⟩

theorem no_sturmian_collatz_cycle :
  ∀ (w : Word) (L O : Nat), Sturmian w L O → ¬ Cycle 1 w
 := by
  intro w L O h cy
  have := smallCycle h cy (by decide) (by decide)
  omega

theorem sturmian_3n_minus_1_unique :
  ∀ (w : Word) (L O : Nat), Sturmian w L O →
    (Cycle (-1) w ↔ O = 2 ∧ L = 3)
 := by
  intro w L O h
  constructor
  · intro cy
    have := smallCycle h cy (by decide) (by decide)
    omega
  · rintro ⟨rfl,rfl⟩
    exact negWitness h (.inl rfl)

theorem signed_classification :
  ∀ (d : Int) (w : Word) (L O : Nat), (d.natAbs = 5 ∨ d.natAbs = 7) →
    Sturmian w L O → (Cycle d w ↔
      (d = 5 ∧ O = 3 ∧ L = 5) ∨ (d < 0 ∧ O = 2 ∧ L = 3))
 := by
  intro d w L O hd h
  constructor
  · intro cy
    have := smallCycle h cy (by omega) (by omega)
    omega
  · rintro (⟨rfl,rfl,rfl⟩|⟨hn,rfl,rfl⟩)
    · exact forgetReduced (fiveWitness h)
    · exact negWitness h (by omega)

private theorem reducedCase {w : Word} {d : Int} {L O : Nat}
    (hd : d.natAbs = 5 ∨ d.natAbs = 7) (h : Sturmian w L O) (cy : ReducedCycle d w) :
    d = 5 ∧ O = 3 ∧ L = 5 := by
  rcases smallCycle h (forgetReduced cy) (by omega) (by omega) with a|⟨_,_,_,e⟩
  · exact a
  · have dv := reducedGap cy
    rw [e] at dv
    have := Nat.eq_one_of_dvd_one dv
    omega

theorem sturmian_3n_pm_5_unique :
  ∀ (d : Int) (w : Word) (L O : Nat), d.natAbs = 5 → Sturmian w L O →
    (ReducedCycle d w ↔ d = 5 ∧ O = 3 ∧ L = 5)
 := by
  intro d w L O hd h
  constructor
  · exact reducedCase (.inl hd) h
  · rintro ⟨rfl,rfl,rfl⟩
    exact fiveWitness h

theorem no_sturmian_3n_pm_7 :
  ∀ (d : Int) (w : Word) (L O : Nat), d.natAbs = 7 → Sturmian w L O →
    ¬ ReducedCycle d w
 := by
  intro d w L O hd h cy
  have := reducedCase (.inr hd) h cy
  omega

-- Raise a single weighted summand to the full period to clear the balance denominator.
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

theorem balanced_factor_collision_bound :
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

theorem complexity_gap_bridge :
  ∀ (d : Int) (w : Word) (C degree b k K : Nat),
    Cycle d w → Primitive w → Balanced w b → Poly w C degree →
    1 ≤ k → k < w.length → M w ≤ 2 ^ K * (D w).natAbs →
    d.natAbs * w.length * 2 ^ (b + K) ≤ 3 ^ (k + 1) →
    w.length ≤ C * k ^ degree
 := by
  intro d w C degree b k K cy prim bal poly hk hlt gap cut
  obtain ⟨vs,hle,mem⟩ := poly k hk hlt
  apply Nat.le_trans _ hle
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

end SturmianCollision

