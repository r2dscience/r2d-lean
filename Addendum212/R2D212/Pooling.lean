import R2D212.Passages

/-! # Which finite lists witness the change of count?

The conditional statements need only the signs of two centers and bounds
on the pooled center. The last example constructs two independent single-row
passages with integer data. It is an exact witness, separate from the radio data.
-/

namespace R2D212.Passage
noncomputable section
set_option autoImplicit false
open scoped Classical

/-- Three profile labels at the benchmark parameters. -/
def three : Finset ℝ := {-1, 0, 1}

/-- Add one interior label at exactly 0.02. -/
def four : Finset ℝ := insert (1 / 50) three

variable {J : Type*}

/-- If zero lies between two centers, both lists have one survivor
when the identity of the passages is kept. -/
theorem benchmark_each (s : Finset J) (p : J → Scores)
    (low : ∃ j ∈ s, 0 < (p j).weight ∧ (p j).center ≤ 0)
    (high : ∃ j ∈ s, 0 < (p j).weight ∧ 0 ≤ (p j).center) :
    eachCount three id s p 0 = 1 ∧ eachCount four id s p 0 = 1 := by
  rw [bracket_count three id s p 0 low high, bracket_count four id s p 0 low high]
  norm_num [three, four, Finset.filter_insert, Finset.filter_singleton]

theorem zero_window (b x : ℝ) (hb : 0 ≤ b) :
    window b 0 x ↔ 0 ≤ x ∧ x ≤ 2 * b := by
  rw [window, sub_zero, abs_of_nonneg hb, sub_self, two_mul]

/-- The pooled score can admit the new label even when both endpoints fail. -/
theorem benchmark_pool (s : Finset J) (p : J → Scores)
    (hw : 0 < (pool s p).weight)
    (hl : 1 / 100 ≤ (pool s p).center) (hr : (pool s p).center < 1 / 2) :
    pooledCount three id s p 0 = 1 ∧ pooledCount four id s p 0 = 2 := by
  let b := (pool s p).center
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hm : ¬window b 0 (-1) := by rw [zero_window _ _ hb]; norm_num
  have hp : ¬window b 0 1 := by
    rw [zero_window _ _ hb]
    dsimp [b]
    intro h
    linarith
  have hz : window b 0 0 := by rw [zero_window _ _ hb]; constructor <;> linarith
  have hi : window b 0 (1 / 50) := by
    rw [zero_window _ _ hb]
    dsimp [b]
    constructor <;> linarith
  rw [pooled_count three id s p 0 hw, pooled_count four id s p 0 hw]
  change (three.filter fun x => window b 0 x).card = 1 ∧
         (four.filter fun x => window b 0 x).card = 2
  norm_num [three, four, Finset.filter_insert, Finset.filter_singleton, hm, hp, hz, hi]

/-- Responses of ten with residuals two and minus one give individual centers
1/5 and -1/10. The pooled center is 1/20. -/
def twoRows (j : ℕ) : Scores :=
  rows ({0} : Finset ℕ) (fun _ => if j = 0 then 2 else -1) (fun _ => 10)

theorem example_center : (pool {0, 1} twoRows).center = 1 / 20 := by
  norm_num [Scores.center, pool, twoRows, rows]

theorem example_counts :
    eachCount three id {0, 1} twoRows 0 = 1 ∧
    pooledCount three id {0, 1} twoRows 0 = 1 ∧
    eachCount four id {0, 1} twoRows 0 = 1 ∧
    pooledCount four id {0, 1} twoRows 0 = 2 := by
  have he := benchmark_each {0, 1} twoRows
    ⟨1, by simp, by norm_num [twoRows, rows], by norm_num [Scores.center, twoRows, rows]⟩
    ⟨0, by simp, by norm_num [twoRows, rows], by norm_num [Scores.center, twoRows, rows]⟩
  have hp := benchmark_pool {0, 1} twoRows (by norm_num [pool, twoRows, rows])
    (by rw [example_center]; norm_num) (by rw [example_center]; norm_num)
  exact ⟨he.1, hp.1, he.2, hp.2⟩

end
end R2D212.Passage
