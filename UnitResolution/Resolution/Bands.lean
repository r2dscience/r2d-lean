import Resolution.Comparison

/-!
# Hold the compatible set fixed and change only the unit

Count a whole vertical extent together, count occupied height bands, or
count individual points. No change of the address or its geometry is needed.
-/

noncomputable section
namespace Resolution.Planar

open R2D187 Set Cardinal

variable {q : ℕ → ℕ} (hv : ∀ i, 2 ≤ q i)

/-- Partition the unit height into k+1 equal bands, counting the upper
endpoint in the last band. -/
def band (k : ℕ) (z : Plane) : Fin (k+1) :=
  ⟨min k ⌊((k+1 : ℕ) : ℝ) * z.2⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

/-- Every band has a representative on each complete vertical segment. -/
theorem all_bands (a : Address q) (k : ℕ) :
    units (residual hv) (reading (residual hv) (band k)) a ∅ = Set.univ := by
  obtain ⟨x,hx⟩ := residual_segment hv a
  rw [complete_parameters] at hx
  rw [reading_eq, hx]
  apply Set.eq_univ_of_forall
  intro i
  have pos : (0:ℝ) < ((k+1 : ℕ) : ℝ) := by positivity
  have bound : (i.val : ℝ) ≤ ((k+1 : ℕ) : ℝ) := by exact_mod_cast i.isLt.le
  refine ⟨(x, (i.val : ℝ) / ((k+1 : ℕ) : ℝ)),
    ⟨rfl, div_nonneg (Nat.cast_nonneg _) pos.le, (div_le_one pos).mpr bound⟩, ?_⟩
  apply Fin.ext
  change min k ⌊((k+1 : ℕ) : ℝ) * ((i.val : ℝ) / ((k+1 : ℕ) : ℝ))⌋₊ = i.val
  rw [mul_div_cancel₀ _ pos.ne', Nat.floor_natCast, min_eq_right (Nat.le_of_lt_succ i.isLt)]

/-- One and the same complete record supports any positive finite count
when the declared units are the occupied height bands. -/
theorem band_count (a : Address q) (k : ℕ) :
    Nat.card (units (residual hv) (reading (residual hv) (band k)) a ∅) = k+1 := by
  rw [all_bands, Nat.card_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- One intersection, any chosen positive number of occupied bands, and
continuum many points. All three statements concern the same realization set. -/
theorem change_only_unit (a : Address q) :
    units (residual hv) (whole (residual hv)) a ∅ = {fiber (residual hv) a} ∧
    (∀ k : ℕ, Nat.card (units (residual hv) (reading (residual hv) (band k)) a ∅) = k+1) ∧
    #(units (residual hv) Joint.parameter a ∅) = #ℝ :=
  ⟨one_whole _ _, band_count hv a, residual_continuum hv a⟩

end Resolution.Planar
