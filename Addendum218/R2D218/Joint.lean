import Std

/-!
# Which return accompanied the perigee mark?

Order the four integer weights as (u,v,w,z) = (M₂,N₂,O₁,Q₁). Each
entry contributes its phase coefficients in the order (L, ℓ, θ).

* M₂  (2, 0, −2)       N₂  (2, 1, −2)
* O₁  (2, 0, −1)       Q₁  (2, 1, −1)

The first row contains the semidiurnal terms and the second the diurnal
terms. The second column carries the additional radial mark. The counts
below concern only the three specified projections. A physical application
of the diurnal terms requires a three-dimensional tidal comparison.
-/

namespace R2D218.Joint

abbrev Table := Int × Int × Int × Int

def fourTotals (u v w z : Int) : Int × Int × Int :=
  (2*(u+v+w+z), v+z, -2*(u+v)-w-z)

def margins (u v w z : Int) : Table :=
  (u+v, w+z, u+w, v+z)

def Nonnegative (u v w z : Int) : Prop :=
  0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ z

/-- The three projected totals retain exactly the row and column totals. -/
theorem fourTotals_iff_margins (u v w z u' v' w' z' : Int) :
    fourTotals u v w z = fourTotals u' v' w' z' ↔
      margins u v w z = margins u' v' w' z' := by
  simp only [fourTotals, margins, Prod.mk.injEq]
  omega

/-- Equality of all three totals is equivalent to a single diagonal exchange. -/
theorem fourTotals_eq_iff (u v w z u' v' w' z' : Int) :
    fourTotals u v w z = fourTotals u' v' w' z' ↔
      ∃ k : Int, u' = u+k ∧ v' = v-k ∧ w' = w-k ∧ z' = z+k := by
  constructor
  · intro h
    simp [fourTotals] at h
    exact ⟨u'-u, by omega⟩
  · rintro ⟨k, hu, hv, hw, hz⟩
    simp [fourTotals]
    omega

/-- Independently fixing any one of the four weights eliminates the shift. -/
theorem one_weight_suffices (u v w z u' v' w' z' : Int)
    (h : fourTotals u v w z = fourTotals u' v' w' z')
    (h₁ : u' = u ∨ v' = v ∨ w' = w ∨ z' = z) :
    u' = u ∧ v' = v ∧ w' = w ∧ z' = z := by
  obtain ⟨k, hu, hv, hw, hz⟩ := (fourTotals_eq_iff _ _ _ _ _ _ _ _).mp h
  omega

/-- M₂ + Q₁ and N₂ + O₁ each have totals (4, 1, −3). -/
theorem four_distinct_mixtures :
    ((1, 0, 0, 1) : Table) ≠ (0, 1, 1, 0) ∧
    fourTotals 1 0 0 1 = fourTotals 0 1 1 0 ∧
    fourTotals 1 0 0 1 = (4, 1, -3) := by decide

/-- Even the first cell cannot be recovered in general from the three totals. -/
theorem no_universal_decoder :
    ¬ ∃ f : Int × Int × Int → Int, ∀ u v w z : Int,
      Nonnegative u v w z → f (fourTotals u v w z) = u := by
  rintro ⟨f, hf⟩
  have a := hf 1 0 0 1 (by unfold Nonnegative; omega)
  have b := hf 0 1 1 0 (by unfold Nonnegative; omega)
  rw [four_distinct_mixtures.2.1] at a
  exact (by decide : (1 : Int) ≠ 0) (a.symm.trans b)

/-- The endpoints follow from nonnegativity of the two diagonal pairs. -/
theorem shift_nonnegative_iff (u v w z k : Int) :
    Nonnegative (u+k) (v-k) (w-k) (z+k) ↔
      -min u z ≤ k ∧ k ≤ min v w := by
  unfold Nonnegative
  omega

/-- Enumerate the closed interval of admissible exchanges in increasing order. -/
def assignments (u v w z : Int) : List Table :=
  (List.range (min u z + min v w + 1).toNat).map fun (i : Nat) =>
    let k := (i : Int) - min u z
    (u+k, v-k, w-k, z+k)

/-- Each entry is a nonnegative realization, and every such realization occurs. -/
theorem mem_assignments_iff (u v w z u' v' w' z' : Int) :
    (u',v',w',z') ∈ assignments u v w z ↔
      Nonnegative u' v' w' z' ∧ fourTotals u v w z = fourTotals u' v' w' z' := by
  simp only [assignments, List.mem_map, List.mem_range, Prod.mk.injEq, fourTotals_eq_iff]
  constructor
  · rintro ⟨i, hi, hu, hv, hw, hz⟩
    exact ⟨by unfold Nonnegative; omega, (i : Int) - min u z, by omega⟩
  · rintro ⟨hn, k, hu, hv, hw, hz⟩
    unfold Nonnegative at hn
    exact ⟨(k + min u z).toNat, by omega⟩

/-- Distinct positions always have distinct first cells. -/
theorem assignments_nodup (u v w z : Int) : (assignments u v w z).Nodup := by
  unfold assignments List.Nodup
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ List.nodup_range
  intro i j hne h
  have hfirst := congrArg Prod.fst h
  simp only at hfirst
  omega

/-- A nonnegative starting table gives exactly 1 + min(u,z) + min(v,w) tables. -/
theorem assignments_count (u v w z : Int) (h : Nonnegative u v w z) :
    ((assignments u v w z).length : Int) = 1 + min u z + min v w := by
  unfold Nonnegative at h
  simp only [assignments, List.length_map, List.length_range]
  omega

/-- All row and column totals equal four. Only the correspondence changes. -/
theorem four_per_margin :
    margins 0 4 4 0 = (4,4,4,4) ∧ fourTotals 0 4 4 0 = (16,4,-12) ∧
    assignments 0 4 4 0 =
      [(0,4,4,0), (1,3,3,1), (2,2,2,2), (3,1,1,3), (4,0,0,4)] := by
  decide

end R2D218.Joint
