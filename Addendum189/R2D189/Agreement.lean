import R2D189.Geometry
import R2D189.Vectors

/-! Both constructions compute the same distances on nested comparisons.
This is not an isometry assertion for arbitrary pairs. -/
noncomputable section
open scoped Classical
namespace R2D189
variable {Ω α β P : Type} [Fintype Ω] [Nonempty Ω] [PseudoMetricSpace P]

theorem constant_entropy : entropy (fun _ : Ω => ()) = 0 := by
  have e : ∀ a : Ω, size (fun _ : Ω => ()) a = Fintype.card Ω := by
    intro a
    simp [size, Fintype.card_subtype]
  simp only [entropy, e, Average.avg_const, sub_self]

theorem Geometry.origin_distance (G : Geometry P) (X : Ω → α) :
    dist (G.point X) (G.point (fun _ : Ω => ())) ^ 2 = entropy X := by
  rw [G.nested_distance X _ (fun _ _ _ => rfl), constant_entropy, sub_zero]

theorem Geometry.agree_on_nested (G : Geometry P) (X : Ω → α) (Y : Ω → β) (h : Nested X Y) :
    dist (G.point X) (G.point Y) =
      dist (Probes.point X 2 (by norm_num)) (Probes.point Y 2 (by norm_num)) := by
  have hp : Probes.Refines X Y := fun a b => h b a
  have eq := (G.nested_distance X Y h).trans (Probes.squared_gap hp).symm
  simpa only [Real.sqrt_sq dist_nonneg] using congrArg Real.sqrt eq

end R2D189
