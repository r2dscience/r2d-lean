import Mathlib.Topology.Instances.AddCircle
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Lifting a continuous total phase

The quotient by integral turns is a covering. On the complement of a cut,
use the representative in a half-open unit interval and record the integral
difference from it as a separate discrete coordinate.
-/

namespace R2D195

open Set Bundle

/-- The quotient of the real line by integral turns is a covering map. -/
theorem turns_cover : IsCoveringMap ((↑) : ℝ → AddCircle (1:ℝ)) := by
  let T := AddCircle (1:ℝ)
  let Z := AddSubgroup.zmultiples (1:ℝ)
  let q : ℝ → T := (↑)
  have cq : Continuous q := AddCircle.continuous_mk' (1:ℝ)
  intro y
  obtain ⟨a, ha⟩ : ∃ a : ℝ, y ≠ q a := by
    by_cases h : y = 0
    · refine ⟨1/2, fun he => ?_⟩
      have hm : (1/2:ℝ) ∈ Ico 0 1 := by constructor <;> norm_num
      have hz := (AddCircle.coe_eq_zero_iff_of_mem_Ico hm).mp (he.symm.trans h)
      norm_num at hz
    · exact ⟨0, h⟩
  let U : Set T := {q a}ᶜ
  have op : IsOpen U := isOpen_compl_singleton
  let j : T → ℝ := fun u => (AddCircle.equivIco (1:ℝ) a u).val
  have qj (u : T) : q (j u) = u := (AddCircle.equivIco (1:ℝ) a).symm_apply_apply u
  have cj : ContinuousOn j U := continuousOn_of_forall_continuousAt fun u hu =>
    continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIco (1:ℝ) a hu)
  have mem (x : ℝ) : x - j (q x) ∈ Z := by
    rw [← QuotientAddGroup.eq_zero_iff]
    exact sub_eq_zero.mpr (qj (q x)).symm
  let n : ℝ → Z := fun x => ⟨x - j (q x), mem x⟩
  have cn : ContinuousOn n (q ⁻¹' U) := by
    rw [continuousOn_iff_continuous_restrict]
    have cj' := (cj.comp cq.continuousOn (mapsTo_preimage q U))
    rw [continuousOn_iff_continuous_restrict] at cj'
    exact (continuous_subtype_val.sub cj').subtype_mk (fun x => mem x.val)
  have inverse (u : T) (z : Z) : q (j u + z.val) = u := by
    change q (j u) + q z.val = u
    have hz : q z.val = 0 := (QuotientAddGroup.eq_zero_iff _).mpr z.property
    rw [qj, hz, add_zero]
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Z)
  refine ⟨inferInstance, {
    toFun := fun x => (q x, n x)
    invFun := fun w => j w.1 + w.2.val
    source := q ⁻¹' U
    target := U ×ˢ univ
    map_source' := fun _ hx => ⟨hx, mem_univ _⟩
    map_target' := ?_
    left_inv' := ?_
    right_inv' := ?_
    open_source := op.preimage cq
    open_target := op.prod isOpen_univ
    continuousOn_toFun := cq.continuousOn.prodMk cn
    continuousOn_invFun := ?_
    baseSet := U
    open_baseSet := op
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun _ _ => rfl
  }, ha⟩
  · intro w hw
    change q (j w.1 + w.2.val) ∈ U
    rw [inverse]
    exact hw.1
  · intro x _
    exact add_sub_cancel _ _
  · intro w _
    refine Prod.ext (inverse w.1 w.2) (Subtype.ext ?_)
    change j w.1 + w.2.val - j (q (j w.1 + w.2.val)) = w.2.val
    rw [inverse, add_sub_cancel_left]
  · exact (cj.comp continuousOn_fst (fun _ hw => hw.1)).add
      (continuous_subtype_val.comp continuous_snd).continuousOn

/-- A continuous total phase in unwrapped chart coordinates has a real lift. -/
theorem lift_total (F : ℝ × ℝ × ℝ → AddCircle (1:ℝ)) (c : Continuous F) :
    ∃ f : ℝ × ℝ × ℝ → ℝ, Continuous f ∧ ∀ p, (f p : AddCircle (1:ℝ)) = F p := by
  obtain ⟨x, _, hx⟩ := AddCircle.eq_coe_Ico (F 0)
  obtain ⟨f, ⟨_, hf⟩, _⟩ := turns_cover.existsUnique_continuousMap_lifts ⟨F, c⟩ 0 x hx
  exact ⟨f, f.continuous, congrFun hf⟩

end R2D195
