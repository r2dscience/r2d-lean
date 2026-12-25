import R2D204.Orientation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Addendum 204. The dimension of one contribution

For the square identity in (204.27), a nonzero reading occurs exactly off
the line of a nonzero first vector. In dimension at least three the line
complements are path connected. The transverse argument of (204.28) then
forces a continuous reading to have a single sign wherever it is nonzero.
-/

namespace R2D204.High

open Module Submodule
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Nonvanishing of the Gram determinant in (204.27). -/
def Independent (a b : V) : Prop :=
  ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 ≠ 0

theorem independent_iff (a b : V) :
    Independent a b ↔ a ≠ 0 ∧ b ∉ (ℝ ∙ a) := by
  have h : ‖⟪a, b⟫‖ = ‖a‖ * ‖b‖ ↔ a = 0 ∨ b ∈ (ℝ ∙ a) :=
    (@norm_inner_eq_norm_tfae ℝ V _ _ _ a b).out 0 3
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    Real.norm_eq_abs, sq_abs, mul_pow] at h
  unfold Independent
  rw [ne_eq, sub_eq_zero, eq_comm, h, not_or]

theorem independent_comm (a b : V) : Independent a b ↔ Independent b a := by
  unfold Independent
  rw [real_inner_comm a b, mul_comm (‖a‖ ^ 2) (‖b‖ ^ 2)]

/-- If neither of the two available transverse vectors works for both
lines, their sum works for both. -/
theorem common_transverse (a b c d : V) (hab : Independent a b) (hcd : Independent c d) :
    ∃ t, Independent a t ∧ Independent c t := by
  obtain ⟨ha, hb⟩ := (independent_iff a b).mp hab
  obtain ⟨hc, hd⟩ := (independent_iff c d).mp hcd
  by_cases hbc : b ∈ (ℝ ∙ c)
  · by_cases hda : d ∈ (ℝ ∙ a)
    · refine ⟨b + d, (independent_iff _ _).mpr ⟨ha, ?_⟩, (independent_iff _ _).mpr ⟨hc, ?_⟩⟩
      · exact fun h => hb (((ℝ ∙ a).add_mem_iff_left hda).mp h)
      · exact fun h => hd (((ℝ ∙ c).add_mem_iff_right hbc).mp h)
    · exact ⟨d, (independent_iff _ _).mpr ⟨ha, hda⟩, hcd⟩
  · exact ⟨b, hab, (independent_iff _ _).mpr ⟨hc, hbc⟩⟩

variable [FiniteDimensional ℝ V]

/-- A nonempty slice of independent pairs is a line complement. -/
theorem row_preconnected (hd : 3 ≤ finrank ℝ V) (a : V) (h : ∃ b, Independent a b) :
    IsPreconnected {b | Independent a b} := by
  obtain ⟨b, hab⟩ := h
  have ha := ((independent_iff _ _).mp hab).1
  have he : {b | Independent a b} = ((ℝ ∙ a : Submodule ℝ V) : Set V)ᶜ := by
    ext x
    exact (independent_iff a x).trans (and_iff_right ha)
  rw [he]
  apply IsConnected.isPreconnected
  apply isConnected_compl_of_one_lt_codim
  apply one_lt_rank_of_one_lt_finrank
  have hr := (ℝ ∙ a).finrank_quotient_add_finrank
  rw [finrank_span_singleton ha] at hr
  omega

/-- The space of ordered independent pairs is preconnected in dimension at least three. -/
theorem independent_pairs_preconnected (hd : 3 ≤ finrank ℝ V) :
    IsPreconnected {p : V × V | Independent p.1 p.2} := by
  refine Orientation.preconnected_of_transverse (I := Independent)
    (row_preconnected hd) ?_ common_transverse
  rintro b ⟨a, hab⟩
  have h : {x | Independent x b} = {x | Independent b x} :=
    Set.ext fun x => independent_comm x b
  rw [h]
  exact row_preconnected hd b ⟨a, (independent_comm a b).mp hab⟩

/-- Both signs in (204.27) force the common dimension to be exactly two. -/
theorem dimension_two {Y : V × V → ℝ} (hc : Continuous Y)
    (hsq : ∀ a b : V, Y (a, b) ^ 2 = 4 * (‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2))
    (hp : ∃ p, 0 < Y p) (hn : ∃ p, Y p < 0) : finrank ℝ V = 2 := by
  have hnz : ∀ a b, Y (a, b) ≠ 0 ↔ Independent a b := by
    intro a b
    unfold Independent
    rw [ne_eq, ← sq_eq_zero_iff, hsq, mul_eq_zero, or_iff_right (by norm_num : (4:ℝ) ≠ 0)]
  have upper : ¬ 3 ≤ finrank ℝ V := fun hd =>
    Orientation.independent_pairs_not_preconnected hc hnz hp hn (independent_pairs_preconnected hd)
  obtain ⟨⟨a, b⟩, hab⟩ := hp
  obtain ⟨ha, hb⟩ := (independent_iff a b).mp ((hnz a b).mp hab.ne')
  have lower := (ℝ ∙ a).finrank_le
  rw [finrank_span_singleton ha] at lower
  have not_one : finrank ℝ V ≠ 1 := by
    intro h
    exact hb (mem_span_singleton.mpr (exists_smul_eq_of_finrank_eq_one h ha b))
  omega

end R2D204.High
