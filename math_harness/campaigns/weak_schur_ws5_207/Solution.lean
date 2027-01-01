import Init

namespace WeakSchurWS5

def IsWeakSchurValid (k N : Nat) (c : Nat → Nat) : Prop :=
  (∀ x, 1 ≤ x → x ≤ N → c x < k) ∧
  ∀ x y, 1 ≤ x → x < y → x + y ≤ N → ¬ (c x = c y ∧ c y = c (x + y))

def colorCount (c : Nat → Nat) (N col : Nat) : Nat :=
  ((List.range N).filter (fun i => c (i + 1) == col)).length

def basinATable : List Nat := [
  0, 1, 0, 3, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 3, 3, 1, 0, 4,
  0, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 1, 3, 0, 2, 1,
  1, 0, 3, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 1,
  1, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 3, 3, 0, 2, 4,
  4, 0, 2, 4, 4, 0, 2, 4, 4, 0, 2, 2, 2, 0, 2, 3, 3, 0, 2, 2,
  2, 0, 2, 2, 2, 0, 2, 2, 2, 0, 2, 2, 2, 0, 2, 2, 2, 0, 2, 2,
  2, 0, 2, 2, 2, 0, 2, 2, 2, 0, 3, 3, 2, 0, 2, 2, 2, 0, 4, 4,
  2, 0, 4, 4, 2, 0, 4, 4, 2, 0, 3, 3, 2, 0, 1, 1, 2, 0, 1, 1,
  2, 0, 1, 1, 2, 0, 1, 1, 2, 0, 1, 1, 2, 0, 1, 1, 2, 0, 1, 1,
  2, 0, 1, 1, 3, 3, 1, 1, 2, 0, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 3, 3, 3, 0
]

def basinBTable : List Nat := [
  0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 4, 0, 2, 0, 1, 1, 2, 0, 4,
  0, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 1, 4, 4, 4, 2, 1, 0, 3, 2,
  2, 0, 1, 2, 2, 0, 3, 2, 2, 0, 3, 2, 2, 0, 3, 2, 2, 0, 3, 2,
  2, 1, 3, 2, 2, 0, 3, 2, 2, 0, 3, 2, 2, 0, 3, 1, 1, 0, 3, 4,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 0, 3, 1, 1, 0, 3, 3,
  3, 0, 3, 3, 3, 0, 3, 3, 3, 0, 3, 3, 3, 0, 3, 3, 1, 0, 3, 3,
  3, 0, 3, 3, 3, 0, 3, 3, 3, 0, 1, 1, 3, 0, 3, 3, 3, 0, 4, 4,
  4, 4, 4, 4, 4, 0, 4, 4, 3, 0, 1, 1, 3, 0, 2, 2, 3, 0, 2, 2,
  3, 0, 2, 2, 3, 1, 2, 2, 3, 0, 2, 2, 3, 0, 2, 2, 3, 0, 2, 2,
  3, 0, 2, 2, 1, 1, 2, 2, 3, 0, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 1, 1, 0
]

def basinA (x : Nat) : Nat := basinATable.getD (x - 1) 0

def basinB (x : Nat) : Nat := basinBTable.getD (x - 1) 0

/-! ### Auxiliary Witness Tables and Precomputed Bitmasks -/

private def ws3Table : List Nat := [
  1, 1, 0, 1, 0, 0, 0, 1, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 0, 2,
  0, 1, 0
]

private def ws4Table : List Nat := [
  1, 1, 2, 1, 2, 2, 2, 1, 3, 3, 1, 3, 3, 3, 3, 3, 3, 3, 2, 3,
  2, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 1, 3, 3, 1, 3, 3, 3, 3,
  3, 3, 2, 2, 2, 1
]

private def ws3Masks : List Nat :=
  [11010280, 4196630, 1570304]

private def ws4Masks : List Nat :=
  [1125831137034240, 73868041088168626454, 64571485626061816040, 9133300044308936192]

private def basinAMasks : List Nat := [
  205689645479232242967354569095971930880765192233012168588044970,
  627710173529533691150260799081993626517331520605235987524,
  787907040743849122923518836034075633507541707208523776000,
  179980346627446535889906397650802048302929567952099401372205328,
  25704731606408458298667255112928530992729181350055582117138432
]

private def basinBMasks : List Nat := [
  205689645479138706856990205009574237945940420920731021322267306,
  154275615021131614266788017915685189631398753244939060687077652,
  627710173529533691150260799081993626517331520605235987520,
  787907040743801733839805804957786461632061003440230236160,
  51409463212816916079539082647474158888256642850200838361583616
]

/-! ### Bitmask Weak-Schur Verification Kernel -/

private def allLtAcc (k : Nat) : Bool → List Nat → Bool
  | false, _ => false
  | true, [] => true
  | true, a :: as => allLtAcc k (decide (a < k)) as

private theorem allLtAcc_getD (k : Nat) : ∀ (l : List Nat) (i : Nat),
    allLtAcc k true l = true → i < l.length → l.getD i 0 < k
  | [], _, _, hi => by contradiction
  | a :: as, 0, h, _ => by
      simp [allLtAcc] at h
      cases hlt : decide (a < k)
      · rw [hlt] at h; simp [allLtAcc] at h
      · exact of_decide_eq_true hlt
  | a :: as, i + 1, h, hi => by
      simp [allLtAcc] at h
      cases hlt : decide (a < k)
      · rw [hlt] at h; simp [allLtAcc] at h
      · rw [hlt] at h
        exact allLtAcc_getD k as i h (Nat.lt_of_succ_lt_succ hi)

private def maskOfColorAcc (col : Nat) : Nat → Nat → List Nat → Nat
  | _, acc, [] => acc
  | idx, acc, a :: as =>
      maskOfColorAcc col (idx + 1) (if a == col then acc ||| (1 <<< idx) else acc) as

private theorem testBit_maskOfColorAcc_mono (col : Nat) (k : Nat) :
    ∀ (start acc : Nat) (l : List Nat),
      acc.testBit k = true → (maskOfColorAcc col start acc l).testBit k = true
  | _, _, [], h => h
  | start, acc, a :: as, h => by
      apply testBit_maskOfColorAcc_mono col k (start + 1) _ as
      split
      · simp [Nat.testBit_or, h]
      · exact h

private theorem testBit_maskOfColorAcc (col : Nat) : ∀ (start acc : Nat) (l : List Nat) (i : Nat),
    i < l.length → l.getD i 0 = col →
    (maskOfColorAcc col start acc l).testBit (start + i) = true
  | _, _, [], _, hi, _ => by contradiction
  | start, acc, a :: as, 0, _, hc => by
      simp [List.getD] at hc
      subst hc
      simp only [Nat.add_zero, maskOfColorAcc, beq_self_eq_true, ↓reduceIte]
      apply testBit_maskOfColorAcc_mono
      simp [Nat.testBit_or, Nat.testBit_shiftLeft]
  | start, acc, a :: as, i + 1, hi, hc => by
      simp [List.getD] at hc
      have hidx : start + (i + 1) = (start + 1) + i := by omega
      rw [hidx]
      exact testBit_maskOfColorAcc col (start + 1) _ as i (Nat.lt_of_succ_lt_succ hi) hc

private def noMonoMask (m : Nat) : Nat → Bool
  | 0 => true
  | x + 1 =>
      (if m.testBit (x + 1) then
        ((m &&& (m >>> (x + 1))) >>> (x + 2)) == 0
      else true) && noMonoMask m x

private theorem noMonoMask_sound (m : Nat) : ∀ (bound : Nat),
    noMonoMask m bound = true →
    ∀ x y, 1 ≤ x → x ≤ bound → x < y →
      m.testBit x = true → m.testBit y = true → m.testBit (x + y) = true → False
  | 0, _, x, _, hx1, hx0, _, _, _, _ => by omega
  | b + 1, h, x, y, hx1, hxLe, hxy, hbx, hby, hbxy => by
      simp [noMonoMask] at h
      rcases Nat.lt_or_eq_of_le hxLe with hxLt | hxEq
      · exact noMonoMask_sound m b h.2 x y hx1 (Nat.le_of_lt_succ hxLt) hxy hbx hby hbxy
      · subst hxEq
        have hstep := h.1
        rw [hbx] at hstep
        simp at hstep
        have hd : (b + 2) + (y - (b + 2)) = y := by omega
        have hbit : (((m &&& (m >>> (b + 1))) >>> (b + 2)).testBit (y - (b + 2))) = false := by
          rw [hstep]
          exact Nat.zero_testBit (y - (b + 2))
        rw [Nat.testBit_shiftRight, hd, Nat.testBit_and, Nat.testBit_shiftRight] at hbit
        rw [hby, hbxy] at hbit
        simp at hbit

private def checkMasks (tbl : List Nat) (bound : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | c, m :: ms =>
      (maskOfColorAcc c 1 0 tbl == m) && noMonoMask m bound && checkMasks tbl bound (c + 1) ms

private theorem checkMasks_sound (tbl : List Nat) (bound : Nat) :
    ∀ (start : Nat) (ms : List Nat),
      checkMasks tbl bound start ms = true →
      ∀ c, c < ms.length → noMonoMask (maskOfColorAcc (start + c) 1 0 tbl) bound = true
  | _, [], _, _, hc => by contradiction
  | start, m :: ms, h, 0, _ => by
      simp [checkMasks] at h
      rcases h with ⟨⟨heq, hnm⟩, _⟩
      rw [Nat.add_zero, heq]
      exact hnm
  | start, m :: ms, h, c + 1, hc => by
      simp [checkMasks] at h
      have hrec := checkMasks_sound tbl bound (start + 1) ms h.2 c (Nat.lt_of_succ_lt_succ hc)
      have hidx : start + (c + 1) = (start + 1) + c := by omega
      rw [hidx]
      exact hrec

private theorem table_valid_of_checks (k N : Nat) (tbl : List Nat) (ms : List Nat)
    (hLen : tbl.length = N)
    (hMsLen : ms.length = k)
    (hLt : allLtAcc k true tbl = true)
    (hMasks : checkMasks tbl (N / 2) 0 ms = true) :
    IsWeakSchurValid k N (fun x => tbl.getD (x - 1) 0) := by
  refine ⟨?_, ?_⟩
  · intro x hx1 hxN
    exact allLtAcc_getD k tbl (x - 1) hLt (by omega)
  · intro x y hx1 hxy hxyN ⟨h1, h2⟩
    have hxLt : x - 1 < tbl.length := by omega
    have hyLt : y - 1 < tbl.length := by omega
    have hxyLt : x + y - 1 < tbl.length := by omega
    let col := tbl.getD (x - 1) 0
    have hcolLt : col < k := allLtAcc_getD k tbl (x - 1) hLt hxLt
    have hnm : noMonoMask (maskOfColorAcc col 1 0 tbl) (N / 2) = true := by
      have := checkMasks_sound tbl (N / 2) 0 ms hMasks col (by omega)
      simpa using this
    have hbx : (maskOfColorAcc col 1 0 tbl).testBit x = true := by
      have h := testBit_maskOfColorAcc col 1 0 tbl (x - 1) hxLt rfl
      have hxEq : 1 + (x - 1) = x := by omega
      rwa [hxEq] at h
    have hby : (maskOfColorAcc col 1 0 tbl).testBit y = true := by
      have h := testBit_maskOfColorAcc col 1 0 tbl (y - 1) hyLt h1.symm
      have hyEq : 1 + (y - 1) = y := by omega
      rwa [hyEq] at h
    have hbxy : (maskOfColorAcc col 1 0 tbl).testBit (x + y) = true := by
      have h := testBit_maskOfColorAcc col 1 0 tbl (x + y - 1) hxyLt (h1.trans h2).symm
      have hxyEq : 1 + (x + y - 1) = x + y := by omega
      rwa [hxyEq] at h
    exact noMonoMask_sound (maskOfColorAcc col 1 0 tbl) (N / 2) hnm x y hx1 (by omega) hxy hbx hby hbxy

/-! ### Fast Exact Color-Count Reduction -/

private theorem filter_map_length {α β : Type} (f : α → β) (p : β → Bool) :
    ∀ (xs : List α), ((xs.map f).filter p).length = (xs.filter (fun x => p (f x))).length
  | [] => rfl
  | x :: xs => by
      simp [List.map, List.filter]
      cases p (f x) <;> simp [filter_map_length f p xs]

private theorem colorCount_table (tbl : List Nat) (col : Nat) :
    colorCount (fun x => tbl.getD (x - 1) 0) tbl.length col = (tbl.filter (· == col)).length := by
  induction tbl with
  | nil => rfl
  | cons a as ih =>
      unfold colorCount at ih ⊢
      rw [List.length_cons, List.range_succ_eq_map]
      change ((0 :: (List.range as.length).map Nat.succ).filter
        (fun i => (a :: as).getD i 0 == col)).length = _
      rw [List.filter_cons, List.filter_cons]
      have h0 : (a :: as).getD 0 0 = a := rfl
      rw [h0]
      have htail :
          (((List.range as.length).map Nat.succ).filter
            (fun i => (a :: as).getD i 0 == col)).length =
          ((List.range as.length).filter (fun i => as.getD i 0 == col)).length := by
        simpa [List.getD] using
          filter_map_length Nat.succ (fun i => (a :: as).getD i 0 == col) (List.range as.length)
      cases h : (a == col)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [htail]
        exact ih
      · simp only [↓reduceIte, List.length_cons]
        rw [htail]
        exact congrArg (· + 1) ih

/-! ### Five Verified Target Theorems -/

theorem weak_schur_3_ge_23 :
    ∃ c, IsWeakSchurValid 3 23 c :=
  ⟨fun x => ws3Table.getD (x - 1) 0,
    table_valid_of_checks 3 23 ws3Table ws3Masks rfl rfl rfl rfl⟩

theorem weak_schur_4_ge_66 :
    ∃ c, IsWeakSchurValid 4 66 c :=
  ⟨fun x => ws4Table.getD (x - 1) 0,
    table_valid_of_checks 4 66 ws4Table ws4Masks rfl rfl rfl rfl⟩

set_option maxRecDepth 2048 in
theorem weak_schur_5_ge_207_basinA :
    IsWeakSchurValid 5 207 basinA :=
  table_valid_of_checks 5 207 basinATable basinAMasks rfl rfl rfl rfl

set_option maxRecDepth 2048 in
theorem weak_schur_5_ge_207_basinB :
    IsWeakSchurValid 5 207 basinB :=
  table_valid_of_checks 5 207 basinBTable basinBMasks rfl rfl rfl rfl

theorem ws5_207_basins_non_isomorphic :
    colorCount basinA 207 3 = 23 ∧
    (∀ col, col < 5 → colorCount basinB 207 col ≠ 23) ∧
    ¬ ∃ σ : Nat → Nat, ∀ x, 1 ≤ x → x ≤ 207 → σ (basinA x) = basinB x := by
  have hA : colorCount basinA 207 3 = 23 := by
    change colorCount (fun x => basinATable.getD (x - 1) 0) basinATable.length 3 = 23
    rw [colorCount_table]
    rfl
  have hB : ∀ col, col < 5 → colorCount basinB 207 col ≠ 23 := by
    intro col hcol
    change colorCount (fun x => basinBTable.getD (x - 1) 0) basinBTable.length col ≠ 23
    rw [colorCount_table]
    match col with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | _ + 5 => omega
  have hNoIso : ¬ ∃ σ : Nat → Nat, ∀ x, 1 ≤ x → x ≤ 207 → σ (basinA x) = basinB x := by
    rintro ⟨σ, hσ⟩
    have h2 : σ (basinA 2) = basinB 2 := hσ 2 (by decide) (by decide)
    have h6 : σ (basinA 6) = basinB 6 := hσ 6 (by decide) (by decide)
    have hA2 : basinA 2 = 1 := rfl
    have hA6 : basinA 6 = 1 := rfl
    have hB2 : basinB 2 = 1 := rfl
    have hB6 : basinB 6 = 2 := rfl
    rw [hA2, hB2] at h2
    rw [hA6, hB6] at h6
    have h12 : (1 : Nat) = 2 := h2.symm.trans h6
    exact absurd h12 (by decide)
  exact ⟨hA, hB, hNoIso⟩

end WeakSchurWS5
