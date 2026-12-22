import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# From agreement on calibrated points to a uniform finite comparison

Work in binary logarithms. On the compact spectrum, finitely many integer
affine functions can strictly dominate a target while charging arbitrarily
little extra at the prescribed calibration. The two signs of each discrepancy
will be implemented by ordinary products on opposite sides of a comparison.
-/

namespace R2DSpectral.Penalty

noncomputable section
open Set

variable {ι X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- A positive margin on the calibrated fiber extends to a finite penalty.
No rate of convergence towards the fiber is required. -/
theorem uniform_bound [Nonempty ι] (t : X → ℝ) (ht : Continuous t)
    (z : X → ι → ℝ) (hz : ∀ i, Continuous fun x => z x i) (a : ι → ℝ)
    (r : ℝ) (hr : ∀ x, z x = a → t x < r) :
    ∃ L : ℕ, ∀ x, ∃ i, t x < r + (L:ℝ) * |z x i - a i| := by
  let U (n : ℕ) : Set X := {x | ∃ i, t x < r + n * |z x i - a i|}
  have ho (n : ℕ) : IsOpen (U n) := by
    simp only [U, setOf_exists]
    exact isOpen_iUnion fun i => isOpen_lt ht
      (continuous_const.add (continuous_const.mul ((hz i).sub continuous_const).abs))
  have hm : Monotone U := by
    intro m n h x hx
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, hi.trans_le (add_le_add_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (abs_nonneg _)) _)⟩
  have hc : univ ⊆ ⋃ n, U n := by
    intro x _
    apply mem_iUnion.mpr
    by_cases e : z x = a
    · obtain ⟨i⟩ := ‹Nonempty ι›
      exact ⟨0, i, by simpa using hr x e⟩
    obtain ⟨i, hi⟩ : ∃ i, z x i ≠ a i := not_forall.mp (fun h => e (funext h))
    have hp := abs_pos.mpr (sub_ne_zero.mpr hi)
    obtain ⟨n, hn⟩ := exists_nat_gt ((t x - r) / |z x i - a i|)
    exact ⟨n, i, by linarith [(div_lt_iff₀ hp).mp hn]⟩
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover U ho hc hm.directed_le
  exact ⟨n, fun x => hn (mem_univ x)⟩

/-- Change orientation without adding negative multiplicities. -/
def orient (b : Bool) (v : ℝ) : ℝ := if b then v else -v

/-- The constant is rounded *up* so strict domination survives discretization. -/
def offset (n L : ℕ) (r : ℝ) (a : ι → ℝ) (j : ι × Bool) : ℤ :=
  ⌈(n:ℝ) * r - (n*L : ℕ) * orient j.2 (a j.1)⌉

def branch (n L : ℕ) (r : ℝ) (a v : ι → ℝ) (j : ι × Bool) : ℝ :=
  (offset n L r a j : ℝ) + (n*L : ℕ) * orient j.2 (v j.1)

/-- Every branch loses less than one bit at calibration, regardless of n. -/
theorem at_anchor (n L : ℕ) (r : ℝ) (a : ι → ℝ) (j : ι × Bool) :
    branch n L r a a j < (n:ℝ) * r + 1 := by
  unfold branch offset
  linarith [Int.ceil_lt_add_one ((n:ℝ) * r - (n*L : ℕ) * orient j.2 (a j.1))]

/-- The same list of branches dominates at every spectral point, although
the branch witnessing domination is allowed to depend on that point. -/
theorem dominates {n L : ℕ} (hn : 0 < n) (r t : ℝ) (a v : ι → ℝ)
    (h : ∃ i, t < r + (L:ℝ) * |v i - a i|) :
    ∃ j, (n:ℝ) * t < branch n L r a v j := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨b, hb⟩ : ∃ b, |v i - a i| = orient b (v i) - orient b (a i) := by
    rcases le_total (a i) (v i) with hl | hl
    · exact ⟨true, by simp [abs_of_nonneg (sub_nonneg.mpr hl), orient]⟩
    · exact ⟨false, by rw [abs_of_nonpos (sub_nonpos.mpr hl)]; simp [orient]; ring⟩
  rw [hb] at hi
  refine ⟨(i,b), (mul_lt_mul_of_pos_left hi (Nat.cast_pos.mpr hn)).trans_le ?_⟩
  have hc := Int.le_ceil ((n:ℝ) * r - (n*L : ℕ) * orient b (a i))
  simp only [branch, offset, Nat.cast_mul] at hc ⊢
  linarith

/-- Choose a positive denominator large enough to absorb a fixed overhead. -/
theorem absorb (c gap : ℝ) (hg : 0 < gap) :
    ∃ n : ℕ, 0 < n ∧ c < (n:ℝ) * gap := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (0:ℝ) (c / gap))
  exact ⟨n, Nat.cast_pos.mp ((le_max_left _ _).trans_lt hn),
    (div_lt_iff₀ hg).mp ((le_max_right _ _).trans_lt hn)⟩

end
end R2DSpectral.Penalty
