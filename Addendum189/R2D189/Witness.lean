import R2D189.Geometry

/-!
# A consistency witness for the finite metric hypotheses

Here only the scalar entropy is retained. This construction proves that the
metric hypotheses have a model. It deliberately forgets distinctions between
different partitions of equal entropy. It supplies no instance of the external
entropy cone.
-/

noncomputable section
open scoped Classical
open Real

namespace R2D189.Scalar
open Average

structure Score where
  value : ℝ

instance : PseudoMetricSpace Score where
  dist a b := √|a.value - b.value|
  dist_self a := by simp
  dist_comm a b := by rw [abs_sub_comm]
  dist_triangle a b c := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _)]
    exact (abs_sub_le a.value b.value c.value).trans (by
      exact add_le_add_right (le_add_of_nonneg_right (by positivity)) _)

theorem score_dist (a b : ℝ) : dist (Score.mk a) (Score.mk b) ^ 2 = |a - b| :=
  Real.sq_sqrt (abs_nonneg _)

variable {Ω α β : Type} [Fintype Ω]

/-- Reading the original variable on an enlarged product keeps the entropy unchanged. -/
theorem lift_entropy (X : Ω → α) (M : ℕ) [NeZero M] [Nonempty Ω] :
    entropy (fun z : Ω × Fin M => X z.1) = entropy X := by
  have sz (z : Ω × Fin M) : size (fun w : Ω × Fin M => X w.1) z = size X z.1 * M := by
    let e : {w : Ω × Fin M // X w.1 = X z.1} ≃ {b : Ω // X b = X z.1} × Fin M :=
      { toFun := fun w => (⟨w.val.1,w.property⟩,w.val.2)
        invFun := fun b => ⟨(b.1.val,b.2),b.1.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    unfold size
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h (a : Ω) : (size X a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (size_pos X a).ne'
  simp only [entropy, Fintype.card_prod, Fintype.card_fin, sz, Nat.cast_mul,
    Real.log_mul hN hM, Real.log_mul (h _) hM, avg_add, avg_const,
    avg_over_label (fun a => Real.log (size X a)) M]
  ring

/-- A balanced extra label multiplies the original count by M and preserves
each joint fibre size, increasing entropy by precisely log M. -/
theorem extend_entropy (X : Ω → α) (M : ℕ) [NeZero M] [Nonempty Ω]
    (R : Ω × Fin M → Fin M)
    (h : ∀ a : Ω, ∀ r : Fin M,
      Fintype.card {z : Ω × Fin M // X z.1 = X a ∧ R z = r} = size X a) :
    entropy (fun z : Ω × Fin M => (X z.1, R z)) = entropy X + log M := by
  have sz (z : Ω × Fin M) :
      size (fun w : Ω × Fin M => (X w.1,R w)) z = size X z.1 := by
    simpa only [size, Prod.mk.injEq] using h z.1 (R z)
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [entropy, Fintype.card_prod, Fintype.card_fin, sz, Nat.cast_mul,
    Real.log_mul hN hM, avg_over_label (fun a => Real.log (size X a)) M]
  ring

theorem entropy_mono {X : Ω → α} {Y : Ω → β} (h : Nested X Y) : entropy Y ≤ entropy X := by
  apply sub_le_sub_left
  apply avg_mono
  intro a
  exact Real.log_le_log (Nat.cast_pos.mpr (size_pos X a))
    (Nat.cast_le.mpr (size_refinement_le h a))

theorem id_entropy : entropy (fun a : Ω => a) = log (Fintype.card Ω) := by
  simp [entropy, size, Fintype.card_subtype, avg]

/-- A concrete witness. The independent-product law for the squared distance
follows by pulling a common factor n through the absolute value. -/
def witness : Geometry Score where
  point X := ⟨entropy X⟩
  projection X Y h := by rw [score_dist, abs_of_nonneg (sub_nonneg.mpr (entropy_mono h))]
  uniform Y M hM := by
    letI : NeZero M := ⟨hM.ne'⟩
    rw [score_dist, lift_entropy (fun a => a) M, id_entropy, lift_entropy Y M,
      abs_of_nonneg (sub_nonneg.mpr (entropy_le_total Y))]
  replicate X Y n _ := by
    rw [score_dist, score_dist, copies_entropy, copies_entropy, ← mul_sub, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg n)]
  adjoin X Y M R hM h e := by
    letI : NeZero M := ⟨hM.ne'⟩
    have hn := sub_nonneg.mpr (entropy_mono h)
    rw [score_dist, score_dist, lift_entropy Y M, extend_entropy X M R e, add_sub_right_comm,
      abs_of_nonneg hn,
      abs_of_nonneg (add_nonneg hn (Real.log_nonneg (by exact_mod_cast hM)))]

end R2D189.Scalar
