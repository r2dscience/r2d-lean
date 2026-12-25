import R2D206.Bounds
import R2D206.Counts
import R2D206.Disk
import R2D206.Exchange
import R2D206.Reversal

/-! # The two comparisons and their common coefficient -/
namespace R2D206.Identification
set_option autoImplicit false
open Filter
open scoped Real Topology

/-- The unnormalized route. A lattice count is tested only against the two
unit directions, with all first marks, and calibrated on three parity classes. -/
theorem tested_contrasts (q : Reversal.Lattice → ℤ)
    (h0 : q 0 = 0) (he : ∀ x, q (-x) = q x) (hp : ∀ x, 0 ≤ q x)
    (ht : 0 < q (1,0) + q (0,1))
    (hx : ∀ u, Reversal.D (fun x => (q x : ℝ)) u (1,0) = 0)
    (hy : ∀ u, Reversal.D (fun x => (q x : ℝ)) u (0,1) = 0)
    (h1 : q (2,0) = 4*q (1,0)) (h2 : q (0,2) = 4*q (0,1))
    (h3 : q (2,2) = 4*q (1,1)) :
    let a := q (1,0)
    let b := q (0,1)
    let d := q (1,1) - a - b
    (∀ r s, q (r,s) = Counts.score a d b r s) ∧
    (((a:ℝ) - b) / (a + b))^2 + ((d:ℝ) / (a + b))^2 ≤ 1 := by
  let F : Reversal.Lattice → ℝ := fun x => q x
  have hF : F 0 = 0 := by simp [F,h0]
  have es : ∀ x, F (-x) = F x := fun x => by simp [F,he]
  have pass := (Reversal.unit_tests_iff hF es).mpr ⟨hx,hy⟩
  have law := (Reversal.three_calibrations hF es pass).mpr
    ⟨by dsimp [F]; exact_mod_cast h1, by dsimp [F]; exact_mod_cast h2,
     by dsimp [F]; exact_mod_cast h3⟩
  have H (r s : ℤ) : q (r,s) = Counts.score (q (1,0)) (q (1,1) - q (1,0) - q (0,1))
      (q (0,1)) r s := by
    have f := Reversal.quadratic_lattice hF law r s
    dsimp [F] at f
    unfold Counts.score
    exact_mod_cast f
  dsimp only
  refine ⟨H,(Counts.contrast_iff _ _ _ ht).mp ?_⟩
  intro r s
  rw [← H]
  exact hp _

/-- The normalized route. No response polynomial or norm preservation
is among the hypotheses. The count limit equals the measure of C. -/
theorem pi_before_geometry (C : Set ℂ) (T : ℂ → ℂ)
    (hc : IsClosed C) (hv : Convex ℝ C)
    (hb : ∀ z ∈ C, |z.re| ≤ 1 ∧ |z.im| ≤ 1)
    (h1 : (1 : ℂ) ∈ C) (hJ : ∀ z ∈ C, Complex.I * z ∈ C)
    (hs : ∀ z ∈ C, star z ∈ C)
    (h0 : T 0 = 0) (hp : Exchange.PreservesPools C T)
    (hin : ∀ z ∈ C, T z ∈ C) (hout : ∀ z ∈ C, ∃ x ∈ C, T x = z)
    (hfix : T ((2 + Complex.I) / 3) = (2 + Complex.I) / 3)
    (hne : ∃ z ∈ C, T z ≠ z) :
    (∀ z ∈ C, T z = Disk.step * star z) ∧
    C = {z : ℂ | ‖z‖ ≤ 1} ∧
    (MeasureTheory.volume C).toReal = π ∧
    Tendsto Multiplicity.coefficient atTop (𝓝 (MeasureTheory.volume C).toReal) ∧
    ∀ m : ℕ, 0 < m → Bounds.lower Multiplicity.coefficient m ≤
        (MeasureTheory.volume C).toReal ∧ (MeasureTheory.volume C).toReal ≤
        Multiplicity.coefficient m := by
  have he := Exchange.pooled_exchange T hc hv hb h1 hJ h0 hp hin hout hfix hne
  have hx : ∀ z ∈ C, (3 + 4 * Complex.I) / 5 * star z ∈ C := by
    intro z hz
    rw [← he z hz]
    exact hin z hz
  have hr : ∀ z ∈ C, z.re ≤ 1 := fun z hz => (le_abs_self _).trans (hb z hz).1
  have area := Disk.selected_area C hc hv h1 hr hs hx
  refine ⟨he,Disk.selected_disk C hc hv h1 hr hs hx,area,?_,?_⟩
  · rw [area]
    exact Multiplicity.coefficient_limit
  · rw [area]
    exact Bounds.pi_bounds

end R2D206.Identification
