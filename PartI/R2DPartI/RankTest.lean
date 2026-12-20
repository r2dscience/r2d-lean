import R2DPartI.Realization

/-!
# A lower bound on linear tests for uniform exposure

A fixed integer row is a homogeneous linear comparison. A zero row sum
says that every constant exposure profile passes that test. Fewer than
`card X - 1` such rows always accept some strictly positive nonconstant
integer profile as well. This bound concerns a fixed family of exact
linear tests and makes no claim about nonlinear tests or restricted
families of profiles.
-/

set_option autoImplicit false

namespace R2D.PartI.RankTest

variable {X T : Type*} [Fintype X]

/-- Integer elimination on active rows and columns. Each nontrivial pivot
consumes one column. The compensating term clears that row without division. -/
private theorem kernel (rows : Finset T) (cols : Finset X) (c : T → X → ℤ)
    (many : rows.card < cols.card) :
    ∃ v : X → ℤ, (∀ x, x ∉ cols → v x = 0) ∧ (∃ x, v x ≠ 0) ∧
      ∀ t ∈ rows, ∑ x, c t x * v x = 0 := by
  classical
  induction rows using Finset.induction_on generalizing cols c with
  | empty =>
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < cols.card by simpa using many)
    refine ⟨fun x => if x = z then 1 else 0, ?_, ⟨z, by simp⟩, by simp⟩
    intro x hx
    exact if_neg (fun he : x = z => hx (he.symm ▸ hz))
  | @insert t rows ht ih =>
    rw [Finset.card_insert_of_not_mem ht] at many
    by_cases pivot : ∃ z ∈ cols, c t z ≠ 0
    · obtain ⟨z, hz, hp⟩ := pivot
      let d : T → X → ℤ := fun j x => c t z * c j x - c j z * c t x
      obtain ⟨u, hu, ⟨y, hy⟩, hrow⟩ := ih (cols.erase z) d (by
        rw [Finset.card_erase_of_mem hz]
        omega)
      let v : X → ℤ := fun x =>
        c t z * u x - (if x = z then ∑ a, c t a * u a else 0)
      refine ⟨v, ?_, ⟨y, ?_⟩, ?_⟩
      · intro x hx
        have hne : x ≠ z := fun he => hx (he.symm ▸ hz)
        have hzero := hu x (fun h => hx (Finset.mem_of_mem_erase h))
        simp [v, hne, hzero]
      · have hne : y ≠ z := by
          rintro rfl
          exact hy (hu y (Finset.not_mem_erase _ _))
        simpa [v, hne] using mul_ne_zero hp hy
      · intro j hj
        have hstep : (∑ x, c j x * v x) =
            c t z * (∑ x, c j x * u x) - c j z * (∑ x, c t x * u x) := by
          simp only [v, mul_sub, Finset.sum_sub_distrib]
          congr 1
          · rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by ring
          · simp [mul_ite]
        rw [hstep]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · ring
        · refine Eq.trans ?_ (hrow j hj)
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun x _ => by dsimp [d]; ring
    · obtain ⟨u, hu, hn, hrow⟩ := ih cols c (by omega)
      refine ⟨u, hu, hn, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · apply Finset.sum_eq_zero
        intro x _
        by_cases hx : x ∈ cols
        · have hzero : c j x = 0 := by
            by_contra h
            exact pivot ⟨x, hx, h⟩
          rw [hzero, zero_mul]
        · rw [hu x hx, mul_zero]
      · exact hrow j hj

/-- With fewer than `card X - 1` balanced rows, a positive nonconstant
profile passes every comparison. Pin one coordinate to zero to rule out
constant nonzero solutions, then shift every coordinate by the same amount. -/
theorem insufficient_tests [Fintype T] (c : T → X → ℤ)
    (balanced : ∀ t, ∑ x, c t x = 0)
    (few : Fintype.card T + 1 < Fintype.card X) :
    ∃ w : X → ℕ, (∀ x, 0 < w x) ∧ (∃ x y, w x ≠ w y) ∧
      ∀ t, ∑ x, c t x * (w x : ℤ) = 0 := by
  classical
  obtain ⟨z⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  obtain ⟨v, hv, ⟨y, hy⟩, hrow⟩ := kernel Finset.univ (Finset.univ.erase z) c (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Finset.card_univ]
    omega)
  have hz := hv z (Finset.not_mem_erase _ _)
  let total : ℤ := ∑ x, |v x|
  let w : X → ℕ := fun x => (v x + (total + 1)).toNat
  have pos (x : X) : 0 < v x + (total + 1) := by
    have bound : |v x| ≤ total := Finset.single_le_sum
      (f := fun a => |v a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
    have := (abs_le.mp bound).1
    omega
  have lift (x : X) : (w x : ℤ) = v x + (total + 1) :=
    Int.toNat_of_nonneg (pos x).le
  refine ⟨w, ?_, ⟨y, z, ?_⟩, ?_⟩
  · intro x
    have := lift x
    have := pos x
    omega
  · intro he
    have h := congrArg (fun n : ℕ => (n : ℤ)) he
    dsimp only at h
    rw [lift, lift, hz] at h
    omega
  · intro t
    simp only [lift, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      hrow t (Finset.mem_univ t), balanced t, zero_mul, add_zero]

end R2D.PartI.RankTest
