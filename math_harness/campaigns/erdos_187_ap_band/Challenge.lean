import Init

namespace Erdos187APBand

def twoRun (a : Nat) (x : Int) : Bool := decide (x % (4 * (a : Int)) < 2 * (a : Int))

def Mono3 (C : Int → Bool) (x : Int) (d : Nat) : Prop :=
  C x = C (x + d) ∧ C (x + d) = C (x + d + d)

def Steps (a d : Nat) : Prop :=
  d = a ∨ d = 2*a ∨ d = 3*a ∨ d = a+1 ∨ d = 3*a+1

def AP (C : Int → Bool) (c : Bool) (x : Int) (d k : Nat) : Prop :=
  ∀ i : Nat, i < k → C (x + (i : Int) * d) = c

def IsAdmissible (f : Nat → Nat) : Prop :=
  ∀ C : Int → Bool, ∃ c : Bool, ∀ D : Nat, 1 ≤ D → ∃ d ≥ D, ∃ x, AP C c x d (f d)

def BandForces (f : Nat → Nat) (D B : Nat) : Prop :=
  ∀ C : Int → Bool, ∃ d ≥ D, d ≤ B ∧ ∃ c x, AP C c x d (f d)

private theorem wrap (x p d : Int) (hp : 0 < p) (hd : 0 ≤ d) (hlt : d < p) :
    (x+d) % p = x % p + d ∨ (x+d) % p = x % p + d - p := by
  have := Int.emod_nonneg x (by omega : p ≠ 0)
  have := Int.emod_lt_of_pos x hp
  rw [← Int.emod_add_emod]
  by_cases h : x % p + d < p
  · exact Or.inl (Int.emod_eq_of_lt (by omega) h)
  · right
    rw [← Int.sub_emod_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)

theorem two_run_avoids_3ap_up_to_3a (a : Nat) (ha : 1 ≤ a) (x : Int) (d : Nat)
    (lo : a ≤ d) (hi : d ≤ 3*a) : ¬ Mono3 (twoRun a) x d := by
  let p : Int := 4 * (a : Int)
  have hp : 0 < p := by unfold p; omega
  have h1 := wrap x p d hp (by omega) (by unfold p; omega)
  have h2 := wrap (x+d) p d hp (by omega) (by unfold p; omega)
  have h3 := Int.emod_nonneg x (by omega : p ≠ 0)
  have h4 := Int.emod_lt_of_pos x hp
  have h7 := Int.emod_nonneg (x+d) (by omega : p ≠ 0)
  have h8 := Int.emod_lt_of_pos (x+d) hp
  have h5 := Int.emod_nonneg (x+d+d) (by omega : p ≠ 0)
  have h6 := Int.emod_lt_of_pos (x+d+d) hp
  simp only [Mono3, twoRun, decide_eq_decide]
  unfold p at *
  omega

theorem two_run_avoids_8a_window (a : Nat) (ha : 1 ≤ a) (x : Int) (d : Nat)
    (hs : Steps a d) (hx : 0 ≤ x) (he : x + d + d < 8 * (a : Int)) :
    ¬ Mono3 (twoRun a) x d := by
  by_cases h : d ≤ 3*a
  · exact two_run_avoids_3ap_up_to_3a a ha x d (by unfold Steps at hs; omega) h
  unfold Steps at hs
  rintro ⟨h1,h2⟩
  have eq := h1.trans h2
  unfold twoRun at eq
  rw [Int.emod_eq_of_lt hx (by omega), ← Int.sub_emod_right,
      Int.emod_eq_of_lt (by omega) (by omega)] at eq
  simp only [decide_eq_decide] at eq
  omega

private abbrev Word := List Bool
private def bit (w : Word) (j : Nat) := w[j]?.getD false
private def bad (x y z : Bool) := (x == y && y == z)

private def words : Nat → List Word
  | 0 => [[]]
  | n+1 => (words n).flatMap fun w => [false :: w, true :: w]

private def readWord (f : Nat → Bool) : Nat → Word
  | 0 => []
  | n+1 => f 0 :: readWord (fun j => f (j+1)) n

private theorem read_mem (f : Nat → Bool) (n : Nat) : readWord f n ∈ words n := by
  induction n generalizing f with
  | zero => exact .head _
  | succ n ih =>
    refine List.mem_flatMap.mpr ⟨_, ih (fun j => f (j+1)), ?_⟩
    rw [readWord]
    cases f 0 <;> simp

private theorem read_bit (f : Nat → Bool) (n j : Nat) (h : j < n) :
    bit (readWord f n) j = f j := by
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih (fun i => f (i+1)) j (by omega)

private def test (u v w : Word) (b c n : Nat) :=
  (List.range (n-c)).all fun j => !bad (bit u j) (bit v (j+b)) (bit w (j+c))

private def valid (n : Nat) (w : Word) :=
  test w w w 1 2 n && test w w w 2 4 n && test w w w 3 6 n

private def short := (words 8).filter (valid 8)
private def long := (words 9).filter (valid 9)
private def edge (u v w : Word) := test u v w 1 2 8 && test u v w 3 6 8
private def finish (u v s t : Word) :=
  (test u v s 1 3 9 && test u v s 3 7 9) &&
  (test v s t 2 3 8 && test v s t 4 7 8)

private def col (C : Int → Bool) (a r n : Nat) :=
  readWord (fun j => C (↑(r + a*j))) n

private def Avoid (C : Int → Bool) (a : Nat) :=
  ∀ x d : Nat, Steps a d → x+d+d ≤ 8*a →
    bad (C x) (C (↑(x+d))) (C (↑(x+d+d))) = false

private theorem col_test {C a} (h : Avoid C a)
    (r s t l m n b c d : Nat) (hs : Steps a d)
    (hr : n ≤ l+c) (hm : n+b ≤ m+c) (ht : t+a*(n-1) ≤ 8*a)
    (e : s + a*b = r+d) (e' : t + a*c = r+d+d) :
    test (col C a r l) (col C a s m) (col C a t n) b c n = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  have hb := Nat.mul_le_mul_left a (show j+c ≤ n-1 by omega)
  rw [Nat.mul_add] at hb
  have e1 : s+a*(j+b) = r+a*j+d := by rw [Nat.mul_add]; omega
  have e2 : t+a*(j+c) = r+a*j+d+d := by rw [Nat.mul_add]; omega
  unfold col
  rw [read_bit _ _ _ (by omega), read_bit _ _ _ (by omega), read_bit _ _ _ (by omega)]
  simp only [e1, e2, h (r+a*j) d hs (by omega), Bool.not_false]

private theorem col_mem {C a} (h : Avoid C a) (r n : Nat) (ht : r+a*(n-1) ≤ 8*a) :
    col C a r n ∈ (words n).filter (valid n) := by
  refine List.mem_filter.mpr ⟨read_mem _ _, ?_⟩
  unfold valid
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · exact col_test h r r r n n n 1 2 a (Or.inl rfl) (by omega) (by omega) ht (by omega) (by omega)
  · exact col_test h r r r n n n 2 4 (2*a) (.inr (.inl rfl)) (by omega) (by omega) ht (by omega) (by omega)
  · exact col_test h r r r n n n 3 6 (3*a) (.inr (.inr (.inl rfl))) (by omega) (by omega) ht (by omega) (by omega)

private theorem col_edge {C a} (h : Avoid C a) (r l : Nat) (hl : 8 ≤ l) (hr : r+2 < a) :
    edge (col C a r l) (col C a (r+1) 8) (col C a (r+2) 8) = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply col_test h _ _ _ _ _ _ _ _ (a+1) (.inr (.inr (.inr (.inl rfl)))) <;> omega
  · apply col_test h _ _ _ _ _ _ _ _ (3*a+1) (.inr (.inr (.inr (.inr rfl)))) <;> omega

private theorem col_finish {C a} (h : Avoid C a) (ha : 2 ≤ a) (l : Nat) (hl : 8 ≤ l) :
    finish (col C a (a-2) l) (col C a (a-1) 8) (col C a 0 9) (col C a 1 8) = true := by
  unfold finish
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
  · apply col_test h _ _ _ _ _ _ _ _ (a+1) (.inr (.inr (.inr (.inl rfl)))) <;> omega
  · apply col_test h _ _ _ _ _ _ _ _ (3*a+1) (.inr (.inr (.inr (.inr rfl)))) <;> omega
  · apply col_test h _ _ _ _ _ _ _ _ (a+1) (.inr (.inr (.inr (.inl rfl)))) <;> omega
  · apply col_test h _ _ _ _ _ _ _ _ (3*a+1) (.inr (.inr (.inr (.inr rfl)))) <;> omega

private def extend (xs : List (Word × Word)) :=
  xs.foldl (fun acc p =>
    short.foldl (fun ys z => if edge p.1 p.2 z then ys.insert (p.2,z) else ys) acc) xs

private def reach (s t : Word) :=
  let seed := (short.filter (edge s t)).map (fun z => (t,z))
  extend (extend (extend (extend seed)))

private def closed (s t : Word) :=
  let R := reach s t
  (short.all fun z => !edge s t z || R.contains (t,z)) &&
  R.all fun p => !finish p.1 p.2 s t &&
    short.all fun z => !edge p.1 p.2 z || R.contains (p.2,z)

set_option maxHeartbeats 4000000 in
private theorem certificate : long.all (fun s => short.all (closed s)) = true := by decide +kernel

private theorem smallOne : long.all (fun s => !test s s s 4 8 9) = true := by decide +kernel
private theorem smallTwo : long.all (fun s => short.all (fun t => !finish s t s t)) = true := by decide +kernel

private theorem impossible {C a} (h : Avoid C a) (ha : 1 ≤ a) : False := by
  have hs : col C a 0 9 ∈ long := col_mem h _ _ (by omega)
  by_cases h1 : a = 1
  · subst a
    have hn := List.all_eq_true.mp smallOne _ hs
    have hy := col_test h 0 0 0 9 9 9 4 8 4 (.inr (.inr (.inr (.inr rfl))))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp [hy] at hn
  have mem : ∀ r, r < a → col C a r 8 ∈ short := fun r hr => col_mem h _ _ (by omega)
  have ht := mem 1 (by omega)
  by_cases h2 : a = 2
  · subst a
    have hn := List.all_eq_true.mp (List.all_eq_true.mp smallTwo _ hs) _ ht
    have hy : finish (col C 2 0 9) (col C 2 1 8) (col C 2 0 9) (col C 2 1 8) = true :=
      col_finish h (by decide) 9 (by decide)
    simp [hy] at hn
  have cert := List.all_eq_true.mp (List.all_eq_true.mp certificate _ hs) _ ht
  have rules := Bool.and_eq_true_iff.mp cert
  have path : ∀ j, j+2 < a →
      (col C a (j+1) 8, col C a (j+2) 8) ∈ reach (col C a 0 9) (col C a 1 8) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hi := List.all_eq_true.mp rules.1 _ (mem 2 hj)
      simpa only [col_edge h 0 9 (by decide) hj, Bool.not_true, Bool.false_or,
        List.contains_iff_mem] using hi
    | succ j ih =>
      intro hj
      have step := List.all_eq_true.mp rules.2 _ (ih (by omega))
      have hi := List.all_eq_true.mp (Bool.and_eq_true_iff.mp step).2 _ (mem (j+3) hj)
      simpa only [col_edge h (j+1) 8 (by decide) hj, Bool.not_true, Bool.false_or,
        List.contains_iff_mem] using hi
  have last := path (a-3) (by omega)
  rw [show a-3+1 = a-2 by omega, show a-3+2 = a-1 by omega] at last
  have stop := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp rules.2 _ last)).1
  simp [col_finish h (by omega) 8 (by decide)] at stop

theorem forced_3ap_window_8a_plus_1 (a : Nat) (ha : 1 ≤ a) (C : Int → Bool) :
    ∃ x : Int, ∃ d : Nat, Steps a d ∧ 0 ≤ x ∧ x+d+d ≤ 8*(a : Int) ∧ Mono3 C x d := by
  apply Classical.byContradiction
  intro hn
  apply impossible (C := C) _ ha
  intro x d hd hx
  cases hb : bad (C x) (C (↑(x+d))) (C (↑(x+d+d))) with
  | false => rfl
  | true =>
    simp only [bad, Bool.and_eq_true, beq_iff_eq, Int.natCast_add] at hb
    exact False.elim (hn ⟨x, d, hd, by omega, by omega, hb⟩)

theorem forced_3ap_step_le_3a_plus_1 (a : Nat) (ha : 1 ≤ a) (C : Int → Bool) :
    ∃ x : Int, ∃ d : Nat, Steps a d ∧ Mono3 C x d := by
  obtain ⟨x,d,hs,_,_,hm⟩ := forced_3ap_window_8a_plus_1 a ha C
  exact ⟨x,d,hs,hm⟩

/- Each stage keeps a family containing avoiders for arbitrarily large bands.
   Its successor fixes one more integer coordinate. -/
private abbrev Coloring := Int → Bool
private def coord (n : Nat) : Int := if n % 2 = 0 then (n/2 : Nat) else -((n/2 : Nat) : Int) - 1

private def index : Int → Nat
  | .ofNat n => 2*n
  | .negSucc n => 2*n+1

private theorem coord_index (x : Int) : coord (index x) = x := by
  cases x with
  | ofNat n =>
    change coord (2*n) = (n : Int)
    unfold coord
    split <;> omega
  | negSucc n =>
    change coord (2*n+1) = Int.negSucc n
    rw [Int.negSucc_eq]
    unfold coord
    split <;> omega

private def Big (P : Coloring → Prop) (f : Nat → Nat) (D : Nat) : Prop :=
  ∀ B : Nat, ∃ C, P C ∧ ∀ d ≥ D, d ≤ B → ∀ c x, ¬ AP C c x d (f d)

private theorem thin {P f D} (h : Big P f D) (x : Int) :
    ∃ c, Big (fun C => P C ∧ C x = c) f D := by
  by_cases hf : Big (fun C => P C ∧ C x = false) f D
  · exact ⟨false,hf⟩
  refine ⟨true, ?_⟩
  intro B
  apply Classical.byContradiction
  intro hn
  apply hf
  intro A
  obtain ⟨C,hC,ha⟩ := h (A+B)
  cases he : C x with
  | false => exact ⟨C,⟨hC,he⟩,fun d hd hb => ha d hd (by omega)⟩
  | true => exact False.elim (hn ⟨C,⟨hC,he⟩,fun d hd hb => ha d hd (by omega)⟩)

private theorem compact {f D} (h : Big (fun _ => True) f D) :
    ∃ C, ∀ d ≥ D, ∀ c x, ¬ AP C c x d (f d) := by
  let State := { P : Coloring → Prop // Big P f D }
  let pick := fun (n : Nat) (s : State) => Classical.choose (thin s.property (coord n))
  let next := fun (n : Nat) (s : State) =>
    (⟨fun C => s.val C ∧ C (coord n) = pick n s,
      Classical.choose_spec (thin s.property (coord n))⟩ : State)
  let seq : Nat → State := Nat.rec ⟨_,h⟩ next
  let F := fun x => pick (index x) (seq (index x))
  have stable : ∀ n C, (seq n).val C → ∀ x, index x < n → C x = F x := by
    intro n
    induction n with
    | zero => intro C _ x hx; omega
    | succ n ih =>
      intro C hC x hx
      change (seq n).val C ∧ C (coord n) = pick n (seq n) at hC
      by_cases he : index x = n
      · have hh := hC.2
        rw [← he, coord_index] at hh
        exact hh
      · exact ih C hC.1 x (by omega)
  refine ⟨F, ?_⟩
  intro d hd c x hap
  have finite : ∀ k : Nat, ∃ n : Nat, ∀ i : Nat, i < k → index (x + (i : Int)*d) < n := by
    intro k
    induction k with
    | zero => exact ⟨0,fun i hi => by omega⟩
    | succ k ih =>
      obtain ⟨n,hn⟩ := ih
      refine ⟨n + index (x + (k : Int)*d) + 1, ?_⟩
      intro i hi
      by_cases he : i = k
      · subst i; omega
      · have := hn i (by omega); omega
  obtain ⟨n,hn⟩ := finite (f d)
  obtain ⟨C,hC,havoid⟩ := (seq n).property d
  apply havoid d hd (Nat.le_refl _) c x
  exact fun i hi => (stable n C hC _ (hn i hi)).trans (hap i hi)

theorem isAdmissible_iff_every_tail_band_forces (f : Nat → Nat) :
    IsAdmissible f ↔ ∀ D : Nat, 1 ≤ D → ∃ B ≥ D, BandForces f D B := by
  constructor
  · intro h D hD
    apply Classical.byContradiction
    intro hn
    have big : Big (fun _ => True) f D := by
      intro B
      apply Classical.byContradiction
      intro hb
      refine hn ⟨D+B,by omega,?_⟩
      intro C
      apply Classical.byContradiction
      intro hc
      exact hb ⟨C,trivial,fun d hd he c x hp => hc ⟨d,hd,by omega,c,x,hp⟩⟩
    obtain ⟨C,hC⟩ := compact big
    obtain ⟨c,hh⟩ := h C
    obtain ⟨d,hd,x,hx⟩ := hh D hD
    exact hC d hd c x hx
  · intro h C
    by_cases hf : ∀ D : Nat, 1 ≤ D → ∃ d ≥ D, ∃ x, AP C false x d (f d)
    · exact ⟨false,hf⟩
    refine ⟨true,?_⟩
    intro B hB
    apply Classical.byContradiction
    intro hn
    apply hf
    intro A hA
    obtain ⟨_,_,hforce⟩ := h (A+B) (by omega)
    obtain ⟨d,hd,_,c,x,hx⟩ := hforce C
    cases c with
    | false => exact ⟨d,by omega,x,hx⟩
    | true => exact False.elim (hn ⟨d,by omega,x,hx⟩)

/- A bounded-step form of the two-colour van der Waerden hypothesis. -/
def VdW : Prop :=
  ∀ k : Nat, ∃ W : Nat, ∀ C : Coloring, ∃ d ≥ 1, d ≤ W ∧ ∃ c x, AP C c x d k

private def running (h : Nat → Nat) : Nat → Nat
  | 0 => h 0
  | n+1 => max (running h n) (h (n+1))

private theorem running_le (h : Nat → Nat) (n b : Nat) (hb : ∀ j ≤ n, h j ≤ b) :
    running h n ≤ b := by
  induction n with
  | zero => exact hb 0 (by omega)
  | succ n ih =>
    rw [running]
    exact Nat.max_le.mpr ⟨ih (fun j hj => hb j (by omega)), hb _ (by omega)⟩

private theorem le_running (h : Nat → Nat) (i n : Nat) (hi : i ≤ n) :
    h i ≤ running h n := by
  induction n with
  | zero => rw [show i = 0 by omega]; exact Nat.le_refl _
  | succ n ih =>
    rw [running]
    by_cases he : i = n+1
    · rw [he]; exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

private theorem dilate (C : Coloring) (m k W : Nat)
    (hw : ∀ F : Coloring, ∃ d ≥ 1, d ≤ W ∧ ∃ c x, AP F c x d k) :
    ∃ d ≥ 1, d ≤ W ∧ ∃ c x, AP C c x (m*d) k := by
  obtain ⟨d,hd,hle,c,x,hx⟩ := hw (fun y => C (↑m * y))
  refine ⟨d,hd,hle,c,↑m * x,?_⟩
  intro i hi
  rw [Int.natCast_mul, ← Int.mul_assoc, Int.mul_comm (i : Int) (m : Int),
      Int.mul_assoc, ← Int.mul_add]
  exact hx i hi

open Classical in
theorem no_universal_upper_envelope (vdw : VdW) (h : Nat → Nat) :
    ∃ g : Nat → Nat, (∀ i j, i ≤ j → g i ≤ g j) ∧ IsAdmissible g ∧
      ¬ ∃ C : Nat, ∀ d, g d ≤ C * (h d + 1) := by
  let W := fun k => Classical.choose (vdw k)
  let K := fun n => (n+1) * (running h n + 1)
  let u : Nat → Nat := Nat.rec 1 (fun _ v => v + v * W (K v) + 1)
  have step : ∀ j, u (j+1) = u j + u j * W (K (u j)) + 1 := fun _ => rfl
  have inc : ∀ i j, i ≤ j → u i ≤ u j := by
    intro i j hij
    induction j with
    | zero => rw [show i = 0 by omega]; exact Nat.le_refl _
    | succ j ih =>
      by_cases he : i = j+1
      · rw [he]; exact Nat.le_refl _
      · have := ih (by omega); rw [step]; omega
  have large : ∀ i, i+1 ≤ u i := by
    intro i
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih => rw [step]; omega
  let v := fun n => if ∃ j, u j = n then K n else 0
  have spike (i : Nat) : v (u i) = K (u i) := ite_eq_left ⟨i,rfl⟩
  refine ⟨running v, fun i j hij => running_le _ _ _ (fun k hk => le_running v k j (by omega)), ?_, ?_⟩
  · apply (isAdmissible_iff_every_tail_band_forces _).mpr
    intro D hD
    have hu := large D
    refine ⟨u (D+1), by have := large (D+1); omega, ?_⟩
    intro C
    obtain ⟨d,hd,hw,c,x,hx⟩ :=
      dilate C (u D) (K (u D)) (W (K (u D))) (Classical.choose_spec (vdw (K (u D))))
    have low := Nat.mul_le_mul_left (u D) hd
    have high : u D * d ≤ u D * W (K (u D)) := Nat.mul_le_mul_left _ hw
    have hh := step D
    have bound : running v (u D*d) ≤ K (u D) := by
      apply running_le
      intro j hj
      unfold v
      split
      · rename_i he
        obtain ⟨i,rfl⟩ := he
        have hi : i ≤ D := by
          by_cases hle : i ≤ D
          · exact hle
          · have := inc (D+1) i (by omega); omega
        have hm := inc i D hi
        exact Nat.mul_le_mul (by omega : u i+1 ≤ u D+1)
          (Nat.add_le_add_right (running_le _ _ _ (fun k hk => le_running h k (u D) (by omega))) 1)
      · exact Nat.zero_le _
    exact ⟨u D*d,by omega,by omega,c,x,fun i hi => hx i (Nat.lt_of_lt_of_le hi bound)⟩
  · rintro ⟨C,hC⟩
    have h1 := le_running v (u C) (u C) (Nat.le_refl _)
    rw [spike] at h1
    have h2 := Nat.le_trans h1 (hC (u C))
    have hu := large C
    have h3 := Nat.mul_le_mul (show C+1 ≤ u C+1 by omega)
      (Nat.add_le_add_right (le_running h (u C) (u C) (Nat.le_refl _)) 1)
    have h4 := Nat.le_trans h3 h2
    rw [Nat.succ_mul] at h4
    omega

end Erdos187APBand
