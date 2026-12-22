import R2DSpectral.RankExample
import R2DSpectral.Extrema

/-!
# A concrete test of both operational formulae

At two sites at unit separation, an arbitrary positive diagonal size gives
the same upper and lower reading. The comparison in this model is actual
linear factorization of an identity through another finite coordinate space.
-/

namespace R2DSpectral.RankExample
open Extrema
noncomputable section

variable (K : Type*) [Field K] {T : Type*} [Fintype T]
    (r : T → ℕ) (hr : ∀ t, 0 < r t)

theorem scalar_values (t : T) :
    (scalar (tower K r hr) t).values = {Real.logb 2 (r t)} := by
  ext x
  rw [Extension.System.mem_values_iff]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h ()
    rw [← ha]
    change (stage K r hr).price a t = _
    simp [Whole.Stage.price, stage, ranks]
  · intro h i
    refine ⟨⟨(), calibrated K r hr⟩, ?_⟩
    change x = Real.logb 2 (r t) at h
    change (stage K r hr).price _ t = x
    simp [h, Whole.Stage.price, stage, ranks]

/-- Both optima follow from the general bounds, with the hypotheses
discharged by the rank model over K. -/
theorem both_costs (t : T) :
    sInf (production (fun _ : Unit => stage K r hr) t) = Real.logb 2 (r t) ∧
    sSup (recovery (fun _ : Unit => stage K r hr) t) = Real.logb 2 (r t) := by
  letI : Nonempty (stage K r hr).fiber :=
    ⟨⟨(), calibrated K r hr⟩⟩
  have hu := upper_formula (tower K r hr) t
  have hl := lower_formula (tower K r hr) t
  rw [scalar_values, csSup_singleton] at hu
  rw [scalar_values, csInf_singleton] at hl
  exact ⟨hu.symm, hl.symm⟩

end
end R2DSpectral.RankExample
