import R2D187

/-! Application checks, independent of the library import graph. -/

namespace R2D187.Tests

open Cardinal

-- The four rows of §187.2 in signed order 1, 2, −1, −2.
example : (List.range 6).map (fun k => (advance (⟨1, by decide⟩ : Rotation 5))^[k] 0) =
    [0, 1, 2, 3, 4, 0] := by decide
example : (List.range 6).map (fun k => (advance (⟨2, by decide⟩ : Rotation 5))^[k] 0) =
    [0, 2, 4, 1, 3, 0] := by decide
example : (List.range 6).map (fun k => (advance (⟨4, by decide⟩ : Rotation 5))^[k] 0) =
    [0, 4, 3, 2, 1, 0] := by decide
example : (List.range 6).map (fun k => (advance (⟨3, by decide⟩ : Rotation 5))^[k] 0) =
    [0, 3, 1, 4, 2, 0] := by decide

example : (List.range 3).map (period (fun _ => 5)) = [1, 5, 25] := by decide
example : Fintype.card ((i : Fin 2) → Rotation ((fun _ : ℕ => 5) i.val)) = 16 := by
  rw [card_rotation_prefix (fun _ => 5) 2]
  decide

-- A composite denominator counts reduced turns only.
example : Fintype.card (Rotation 12) = 4 := by rw [card_rotation]; decide

-- The actual quadratic orbit and locus.
example : Mandelbrot.orbit (-1) 2 = 0 := by norm_num [Mandelbrot.orbit]
example : (3 : ℂ) ∉ Mandelbrot.locus := by
  intro h
  have e := Mandelbrot.norm_le_two h
  norm_num at e

section Models
open Model
attribute [local instance] PiNat.metricSpace

-- Denominators 2, 5, 6, 7, ... and a fixed complete tail.
example : (cylinders schedule).point reference = reference := cylinders_point _ _
example : ∃! x, x ∈ Candidates (cylinders schedule) reference {0} :=
  omit_two _ _ (cylinders_shrink schedule) rfl
example : Nat.card (Candidates (cylinders schedule) reference {1}) = 4 :=
  omit_five _ _ (cylinders_shrink schedule) rfl
example : Nat.card (Candidates (cylinders schedule) reference {2}) = 2 := by
  rw [corollary187_3 _ _ (cylinders_shrink schedule)]
  decide
example : Nat.card (Candidates (cylinders schedule) reference {0,1,2}) = 8 := by
  have h := finite_omissions (cylinders schedule) reference (cylinders_shrink schedule) {0,1,2}
  simpa using h.trans (by decide : (∏ i ∈ ({0,1,2} : Finset ℕ), (schedule i).totient) = 8)

example : #(AtPrefix (cylinders schedule) reference 1000) = #ℝ :=
  prefix_continuum _ _ (cylinders_shrink schedule) schedule_unbounded _
example : Perfect (Set.range (cylinders schedule).point) :=
  locus_perfect _ (cylinders_shrink schedule) schedule_unbounded
example : ¬ ∃ f : (ℕ → ℕ) → Address schedule,
    ∀ a, f (period schedule) = (cylinders schedule).point a :=
  no_period_decoder _ schedule_unbounded reference

-- With the same schedule, separation still yields a lower bound even
-- when the unresolved real tag prevents uniqueness along each branch.
example : (⋂ n, (doubled schedule).cell reference n).ncard = 2 := doubled_count _ _
example : ¬ (doubled schedule).Shrinks := doubled_not_shrinking _ reference
example : 4 ≤ #(Candidates (doubled schedule) reference {1}) := omit_five_lower _ _ rfl

-- Infinitely many harmless omissions and one consequential omission.
private def sparse (i : ℕ) := if i = 0 then 5 else 2
private theorem valid (i : ℕ) : 2 ≤ sparse i := by unfold sparse; split <;> decide
private def base : Address sparse := fun i => unitRotation (valid i)
example : ∃! x, x ∈ Candidates (cylinders sparse) base (Set.Ici 1) := by
  apply (omissions_unique_iff _ _ (cylinders_shrink sparse) valid _).mpr
  intro i hi
  simp [sparse, Nat.ne_of_gt (show 0 < i from hi)]
example : Nat.card (Candidates (cylinders sparse) base Set.univ) = 4 := by
  have e : effectiveOmissions sparse Set.univ = {0} := by
    ext i
    by_cases hi : i = 0 <;> simp [effectiveOmissions, sparse, hi]
  rw [candidates_effective _ _ valid, e]
  exact omit_five _ _ (cylinders_shrink sparse) rfl

end Models

-- Complete addresses may share an endpoint in the Koch construction.
example : ∃ a b, a 0 = 1 ∧ b 0 = 2 ∧ a ≠ b ∧ Coastline.point a = Coastline.point b :=
  Coastline.shared_endpoint 1
example : ∃ a b, Coastline.readings 7 a = Coastline.readings 7 b ∧
    Coastline.point a ≠ Coastline.point b ∧ 7 * dist (Coastline.point a) (Coastline.point b) = 7 :=
  Coastline.same_readings_opposite_endpoints 7

end R2D187.Tests
