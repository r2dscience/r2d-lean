import Resolution

/-! An unbounded schedule with initial denominators 2, 5, 6, 7, ... . -/
namespace Resolution.Tests

open R2D187 R2D187.Model Resolution.Planar Resolution.Strips Cardinal
noncomputable section

abbrev R := residual schedule_valid
abbrev S := resolving schedule_valid

example : ∀ m, ∃ i, m < schedule i := schedule_unbounded

-- Identical finite observations and area at an arbitrary depth.
example : data R = data S := same_data schedule_valid
example (a : Address schedule) (n : ℕ) :
    area (R.cell a n) = area (S.cell a n) := equal_area schedule_valid a n
example (a : Address schedule) : Metric.diam (R.cell a 100) = 1 :=
  residual_diameter schedule_valid a 100
example : S.Shrinks ∧ ¬ R.Shrinks := ⟨thin_shrinks _, residual_fails _⟩

-- Even a strictly decreasing sequence of diameters can leave a segment.
example : StrictAnti (fun n => Metric.diam ((family schedule_valid thick).cell reference n)) ∧
    ¬ (family schedule_valid thick).Shrinks :=
  ⟨thick_diameter_strict _ _, thick_not_shrinking _⟩

-- Keep the same compatible set and only change the unit of counting.
example : units R (whole R) reference ∅ = {fiber R reference} := one_whole _ _
example : Nat.card (units R (reading R (band 3)) reference ∅) = 4 :=
  band_count schedule_valid _ 3
example : Nat.card (units R (reading R (band 999)) reference ∅) = 1000 :=
  band_count schedule_valid _ 999
example : #(units R Joint.parameter reference ∅) = #ℝ := residual_continuum _ _
example : Resolves R Prod.fst ∧ ¬ Resolves R Prod.snd :=
  ⟨horizontal_resolves _, vertical_unresolved _⟩

-- Hold only the periods or keep every turn except one.
example : units R (periods R) reference {1} = {period schedule} := period_units _ _ _
example : Nat.card (units R Joint.record reference {0}) = 1 := by
  rw [one_omission_records]; decide
example : Nat.card (units R (whole R) reference {1}) = 4 := by
  rw [one_omission_wholes]; decide
example : Nat.card (units R (componentUnit R) reference {1}) = 4 := by
  rw [component_count R (fun a n => ((residual_rectangles schedule_valid).2 a n).1)]
  decide
example : Nat.card (units S Joint.parameter reference {1}) = 4 := by
  rw [parameter_units]
  exact omit_five _ _ (thin_shrinks schedule_valid) rfl

-- The stricter reading in terms of points cannot be inferred from the
-- count of components, even though every finite replacement preserves ratios.
example : ¬ ∀ a, #(units R Joint.parameter a {1}) = 4 := by
  intro h
  apply residual_fails schedule_valid
  apply (point_count_iff R (fun a n => ((residual_rectangles schedule_valid).2 a n).1) 1).mp
  simpa only [show (schedule 1).totient = 4 by decide, Nat.cast_ofNat] using h

example (T : Type) (read : Counts.Word schedule 2 → T) :
    R2D.PartI.Inherited.Preserves (Counts.restrict schedule (by decide : 2 ≤ 6)) read :=
  Counts.preserves_every schedule _ _ _

end
end Resolution.Tests
