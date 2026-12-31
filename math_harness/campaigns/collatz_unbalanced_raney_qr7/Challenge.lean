-- Campaign #35 (collatz_unbalanced_raney_qr7).
import Init

namespace UnbalRaney

abbrev Word := List Nat

def E (w : Word) : Nat := w.sum

def B : Word → Nat
  | [] => 0
  | a :: w => 3 ^ w.length + 2 ^ a * B w

def D (w : Word) : Int := (2 : Int) ^ E w - (3 : Int) ^ w.length

def rot (w : Word) (j : Nat) : Word := w.drop j ++ w.take j

def arc (e : Nat → Nat) (j : Nat) : Nat → Word
  | 0 => []
  | r + 1 => e j :: arc e (j + 1) r

structure Orbit (d : Int) (O : Nat) where
  x : Nat → Nat
  e : Nat → Nat
  positive : ∀ j, 0 < x j
  odd : ∀ j, x j % 2 = 1
  exp_pos : ∀ j, 0 < e j
  x_period : ∀ j, x (j + O) = x j
  e_period : ∀ j, e (j + O) = e j
  step : ∀ j, (2 : Int) ^ e j * (x (j + 1) : Int) = 3 * (x j : Int) + d

def Orbit.word {d : Int} {O : Nat} (c : Orbit d O) : Word := arc c.e 0 O

def Orbit.Primitive {d : Int} {O : Nat} (c : Orbit d O) : Prop :=
  ∀ i j, i < O → j < O → c.x i = c.x j → i = j

def gap {O : Nat} (c : Orbit 1 O) : Nat := 2 ^ E c.word - 3 ^ O

def complexity (e : Nat → Nat) (O k : Nat) : Nat :=
  ((List.range O).map (fun j => arc e j k)).eraseDups.length

def base : Nat := 54911453939138

def toll (q : Nat) : Nat := 12 * (122 * q + 1)

def capacity (q : Nat) : Nat := base ^ q / toll q

def scale (q : Nat) : Nat := 2 ^ (582 * q + 16)

def PowerGap : Prop :=
  ∀ (w : Word) (q : Nat),
    (w ≠ [] ∧ ∀ e ∈ w, 0 < e) → w.length ≤ E w → D w ≠ 0 →
    1 ≤ q → w.length ≤ capacity q →
    max (2 ^ E w) (3 ^ w.length) ≤ scale q * (D w).natAbs

def EntropyBound (e : Nat → Nat) (O : Nat) : Prop :=
  ∀ k : Nat, 0 < k → k < O → complexity e O k * 1000 ^ k ≤ 36 * 1081 ^ k

theorem arc_rotation {O : Nat} {e : Nat → Nat} (he : ∀ j, e (j + O) = e j)
    {j r : Nat} (hj : j ≤ O) (hr : r ≤ O) :
    (rot (arc e 0 O) j).take r = arc e j r := by
  sorry

theorem raney_forward_contracting {O : Nat} (c : Orbit 1 O)
    (hmax : ∀ j, c.x j ≤ c.x 0) {r : Nat} (hr : 0 < r) :
    3 ^ r < 2 ^ E (arc c.e 0 r) := by
  sorry

theorem one_sided_rotation_summand {O b : Nat} (c : Orbit 1 O)
    (hmax : ∀ j, c.x j ≤ c.x 0)
    (upper : ∀ r ≤ O, 2 ^ E (c.word.take r) ≤ 2 ^ b * 3 ^ r)
    {j r : Nat} (hj : j < O) (hr : r ≤ O) :
    3 ^ (O - r) * 2 ^ E ((rot c.word j).take r) ≤ 2 ^ b * 2 ^ E c.word := by
  sorry

theorem one_sided_prefix_bound {O b : Nat} (c : Orbit 1 O) (hmax : ∀ j, c.x j ≤ c.x 0)
    (upper : ∀ r ≤ O, 2 ^ E (arc c.e 0 r) ≤ 2 ^ b * 3 ^ r)
    {j m : Nat} (hj : j < O) (hm : m ≤ O) :
    3 ^ (O - m + 1) * B ((rot c.word j).take m) ≤ m * (2 ^ b * 2 ^ E c.word) := by
  sorry

theorem amplitude_ratio {O : Nat} (c : Orbit 1 O) (j : Nat) {r : Nat} (hr : r < O) :
    3 ^ (O - r) * 2 ^ E (arc c.e j r) * c.x (j + r) < 2 ^ E c.word * c.x j := by
  sorry

theorem amplitude_ratio_minus {O : Nat} (c : Orbit (-1) O) (j : Nat) {r : Nat}
    (hp : 0 < r) (hr : r ≤ O) :
    3 ^ (O - r) * 2 ^ E (arc c.e j r) * c.x (j + r) < 3 ^ O * c.x j := by
  sorry

theorem subset_concentration_le_complexity {d : Int} {O : Nat} (c : Orbit d O)
    (hO : 0 < O) (hp : c.Primitive) (k : Nat) :
    ((List.range O).filter (fun t => decide (c.x t ≤ 3 ^ k))).length ≤ complexity c.e O k := by
  sorry

theorem global_min_raney {O : Nat} (c : Orbit 1 O) (hO : 0 < O)
    (hmin : ∀ j, c.x 0 ≤ c.x j) :
    3 * gap c * c.x 0 < O * 2 ^ E c.word := by
  sorry

theorem global_min_raney_minus {O : Nat} (c : Orbit (-1) O)
    (hmin : ∀ j, c.x 0 ≤ c.x j) :
    3 * (3 ^ O - 2 ^ E c.word) * c.x 0 ≤ O * 3 ^ O := by
  sorry

theorem linear_complexity_inequality {O : Nat} (c : Orbit 1 O)
    (hp : c.Primitive) (hmin : ∀ j, c.x 0 ≤ c.x j)
    {k m : Nat} (hm : m ≤ O) (hc : complexity c.e O k < m) :
    3 * 2 ^ (m - 1) * 3 ^ k * gap c <
      3 ^ (m - 1) * (O * 2 ^ E c.word + 3 * gap c) := by
  sorry

theorem one_sided_positive_entropy_cutoff {O : Nat} (cert : PowerGap) (c : Orbit 1 O)
    (hp : c.Primitive) (hmax : ∀ j, c.x j ≤ c.x 0)
    (upper : ∀ r ≤ O, 2 ^ E (arc c.e 0 r) ≤ 4 * 3 ^ r)
    (he : EntropyBound c.e O) :
    O * 1000 ^ 23375 ≤ 36 * 1081 ^ 23375 := by
  sorry

theorem amplitude_positive_entropy_cutoff {O : Nat} (cert : PowerGap) (c : Orbit 1 O)
    (hp : c.Primitive) (amp : ∀ i j, c.x i ≤ 4 * c.x j) (he : EntropyBound c.e O) :
    O * 1000 ^ 23375 ≤ 36 * 1081 ^ 23375 := by
  sorry

theorem linear_box_inequality {O : Nat} (cert : PowerGap) (c : Orbit 1 O)
    (hp : c.Primitive) (hmin : ∀ j, c.x 0 ≤ c.x j)
    {q k m : Nat} (hq : 1 ≤ q) (inside : O ≤ capacity q)
    (hm : m ≤ O) (hc : complexity c.e O k < m) :
    3 * 2 ^ (m - 1) * 3 ^ k < 3 ^ (m - 1) * (O * scale q + 3) := by
  sorry

theorem linked_power_gap : PowerGap := by
  sorry

theorem linked_one_sided (O : Nat) (c : Orbit 1 O) :
    c.Primitive → (∀ j, c.x j ≤ c.x 0) →
    (∀ r ≤ O, 2 ^ E (arc c.e 0 r) ≤ 4 * 3 ^ r) → EntropyBound c.e O →
    O * 1000 ^ 23375 ≤ 36 * 1081 ^ 23375 := by
  sorry

theorem linked_amplitude (O : Nat) (c : Orbit 1 O) :
    c.Primitive → (∀ i j, c.x i ≤ 4 * c.x j) → EntropyBound c.e O →
    O * 1000 ^ 23375 ≤ 36 * 1081 ^ 23375 := by
  sorry

theorem linked_linear_box (O : Nat) (c : Orbit 1 O) :
    c.Primitive → (∀ j, c.x 0 ≤ c.x j) →
    ∀ {q k m : Nat}, 1 ≤ q → O ≤ capacity q → m ≤ O → complexity c.e O k < m →
    3 * 2 ^ (m - 1) * 3 ^ k < 3 ^ (m - 1) * (O * scale q + 3) := by
  sorry

end UnbalRaney
