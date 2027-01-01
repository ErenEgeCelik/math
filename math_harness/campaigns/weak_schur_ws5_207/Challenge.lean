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

theorem weak_schur_3_ge_23 :
    ∃ c, IsWeakSchurValid 3 23 c := by
  sorry

theorem weak_schur_4_ge_66 :
    ∃ c, IsWeakSchurValid 4 66 c := by
  sorry

theorem weak_schur_5_ge_207_basinA :
    IsWeakSchurValid 5 207 basinA := by
  sorry

theorem weak_schur_5_ge_207_basinB :
    IsWeakSchurValid 5 207 basinB := by
  sorry

theorem ws5_207_basins_non_isomorphic :
    colorCount basinA 207 3 = 23 ∧
    (∀ col, col < 5 → colorCount basinB 207 col ≠ 23) ∧
    ¬ ∃ σ : Nat → Nat, ∀ x, 1 ≤ x → x ≤ 207 → σ (basinA x) = basinB x := by
  sorry

end WeakSchurWS5
