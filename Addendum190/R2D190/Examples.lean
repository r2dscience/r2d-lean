import R2D190.Placement

/-! # Two exact models for the common reference

The first row carries the exceptional contrast. The unit reference starts
in the first column and moves to the second column without moving any cell
counts. Every mean uses the full set of 90 comparison records.
-/

noncomputable section
namespace R2D190.Examples
open Pairs Placement Finset

def uniform : Table 3 := fun _ _ => 10

def unequal : Table 3 := fun i j =>
  if i = 0 then (if j = 0 then 6 else 12) else (if j = 0 then 12 else 9)

theorem uniform_balanced : Balanced uniform 30 := by
  constructor <;> decide

theorem unequal_balanced : Balanced unequal 30 := by
  constructor <;> decide

theorem positive_cells : ∀ i j, 0 < uniform i j ∧ 0 < unequal i j := by decide

theorem total_records :
    (∑ i, ∑ j, uniform i j) = 90 ∧ (∑ i, ∑ j, unequal i j) = 90 := by
  rw [records uniform_balanced, records unequal_balanced]
  decide

def four (t : ℝ) : ℝ := t^2

/-- Interpolate the five indicated scores linearly in the magnitude.
The calculations only evaluate this function on the five tested magnitudes. -/
def six (t : ℝ) : ℝ :=
  if |t| ≤ 1/2 then |t|/2
  else if |t| ≤ 1 then (3*|t| - 1)/2
  else if |t| ≤ 3/2 then 2*|t| - 1
  else 8*|t| - 10

theorem score_four : Score four := by
  constructor
  · norm_num [four]
  · intro t
    simp [four]

theorem score_six : Score six := by
  constructor
  · norm_num [six]
  · intro t
    simp only [six, abs_neg]

theorem score_ratios :
    four 1 = 1 ∧ six 1 = 1 ∧ four 2 / four 1 = 4 ∧ six 2 / six 1 = 6 := by
  norm_num [four, six]

/-- All steps on the tested grid have width one half. -/
def rising (h : ℝ → ℝ) : Prop :=
  0 < h (1/2) - h 0 ∧
  h (1/2) - h 0 < h 1 - h (1/2) ∧
  h 1 - h (1/2) < h (3/2) - h 1 ∧
  h (3/2) - h 1 < h 2 - h (3/2)

theorem increasing_steps : rising four ∧ rising six := by
  norm_num [rising, four, six, abs_div]

/-- With a fixed exceptional row, s gives the contrast sign.
Set t to zero for the starting score and to one for the reference test. -/
def average (M : Table 3) (h : ℝ → ℝ) (j : Fin 3) (s t : ℝ) : ℝ :=
  total M h 0 j 1 (1/2) s t / 90

theorem starting :
    average uniform four 0 1 0 = 1/2 ∧ average uniform four 0 (-1) 0 = 1/2 ∧
    average unequal six 0 1 0 = 1/2 ∧ average unequal six 0 (-1) 0 = 1/2 := by
  norm_num [average, total_blocks, block_count uniform_balanced, block_count unequal_balanced,
    uniform, unequal, four, six, abs_div]

theorem aligned :
    average uniform four 0 1 1 = 1 ∧ average uniform four 0 (-1) 1 = 1 ∧
    average unequal six 0 1 1 = 1 ∧ average unequal six 0 (-1) 1 = 1 := by
  norm_num [average, total_blocks, block_count uniform_balanced, block_count unequal_balanced,
    uniform, unequal, four, six, abs_div]

theorem shifted :
    average uniform four 1 1 1 = 1 ∧ average uniform four 1 (-1) 1 = 1 ∧
    average unequal six 1 1 1 = 5/4 ∧ average unequal six 1 (-1) 1 = 11/12 := by
  norm_num [average, total_blocks, block_count uniform_balanced, block_count unequal_balanced,
    uniform, unequal, four, six, abs_div]

theorem shifted_gap : delta unequal 30 six 0 1 = 1/3 := by
  rw [delta, triple_gap unequal_balanced score_six]
  norm_num [unequal, six]

theorem pooled :
    (∑ j, delta uniform 30 four 0 j) / 3 = 0 ∧
    (∑ j, delta unequal 30 six 0 j) / 3 = 2/9 := by
  rw [pooled_gap uniform_balanced (by decide) score_four,
    pooled_gap unequal_balanced (by decide) score_six]
  norm_num [four, six]

/-- Each score fails the aligned test when paired with the other table. -/
theorem exchanged :
    delta uniform 30 six 0 0 ≠ 0 ∧ delta unequal 30 four 0 0 ≠ 0 := by
  simp only [delta, triple_gap uniform_balanced score_six, triple_gap unequal_balanced score_four]
  norm_num [uniform, unequal, four, six]

end R2D190.Examples
