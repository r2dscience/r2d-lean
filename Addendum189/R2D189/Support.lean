import R2D189.Counts

/-!
# A support bound for conditional entropy

For each class of X, count how many Y labels can occur. The comparison k may bound
that number differently in different classes of X. Only the original realizations
are assigned equal weights.
-/

noncomputable section
open scoped Classical
open Finset
namespace R2D189

variable {Ω α β : Type} [Fintype Ω]

/-- A useful form of the class count. -/
theorem size_filter (X : Ω → α) (a : Ω) :
    size X a = (univ.filter fun b => X b = X a).card :=
  Fintype.card_subtype _

/-- Summing the reciprocal size over each joint class counts its label exactly once. -/
theorem support_sum_inv (X : Ω → α) (Y : Ω → β) (a : Ω) :
    (∑ b ∈ univ.filter (fun b => X b = X a), (size (fun c => (X c, Y c)) b : ℝ)⁻¹) =
      ((univ.filter (fun b => X b = X a)).image Y).card := by
  let s := univ.filter (fun b => X b = X a)
  let Z := fun b => (X b, Y b)
  have e : (∑ _y ∈ s.image Y, (1 : ℝ)) = ∑ b ∈ s, (size Z b : ℝ)⁻¹ := by
    apply Finset.sum_image'
    intro b hb
    have hxb := (mem_filter.mp hb).2
    have hcard : (s.filter fun c => Y c = Y b).card = size Z b := by
      rw [size_filter]
      congr 1
      ext c
      simp [s, Z, hxb]
    have hsame : (∑ c ∈ s.filter (fun c => Y c = Y b), (size Z c : ℝ)⁻¹) =
        ∑ _c ∈ s.filter (fun c => Y c = Y b), (size Z b : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro c hc
      obtain ⟨hx, hy⟩ := mem_filter.mp hc
      have hz : Z c = Z b := Prod.ext ((mem_filter.mp hx).2.trans hxb.symm) hy
      have eq : size Z c = size Z b := by
        rw [size_filter, size_filter]
        congr 1
        ext d
        simp [hz]
      rw [eq]
    have hp : (0 : ℝ) < size Z b := Nat.cast_pos.mpr (size_pos Z b)
    rw [hsame, Finset.sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀ hp.ne']
  simpa [s, Z] using e.symm

/-- Within one class of X, the sum of log excesses over a support bound is nonpositive. -/
theorem support_class (X : Ω → α) (Y : Ω → β) (k : Ω → ℝ)
    (hk : ∀ a b, X a = X b → k a = k b) (a : Ω)
    (hc : ↑((univ.filter (fun b => X b = X a)).image Y).card ≤ k a) :
    (∑ b ∈ univ.filter (fun b => X b = X a),
      (Real.log (size X b) - Real.log (size (fun c => (X c, Y c)) b) - Real.log (k b))) ≤ 0 := by
  let s := univ.filter (fun b => X b = X a)
  let Z := fun b => (X b, Y b)
  have hp : 0 < k a := lt_of_lt_of_le (Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨Y a, Finset.mem_image_of_mem Y (by simp)⟩)) hc
  have hn : (0 : ℝ) < size X a := Nat.cast_pos.mpr (size_pos X a)
  calc
    _ ≤ ∑ b ∈ s, ((size X a : ℝ) / k a * (size Z b : ℝ)⁻¹ - 1) := by
      apply Finset.sum_le_sum
      intro b hb
      have hba := (mem_filter.mp hb).2
      have hsize : size X b = size X a := by simp only [size_filter, hba]
      have hz : (0 : ℝ) < size Z b := Nat.cast_pos.mpr (size_pos Z b)
      rw [hsize, hk b a hba, ← div_eq_mul_inv]
      refine le_trans (le_of_eq ?_) (Real.log_le_sub_one_of_pos (div_pos (div_pos hn hp) hz))
      rw [Real.log_div (div_pos hn hp).ne' hz.ne', Real.log_div hn.ne' hp.ne']
      exact sub_right_comm _ _ _
    _ ≤ 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, support_sum_inv X Y a, Finset.sum_const,
        nsmul_eq_mul, mul_one, ← size_filter X a, sub_nonpos]
      exact (mul_le_mul_of_nonneg_left hc (div_pos hn hp).le).trans_eq
        (div_mul_cancel₀ _ hp.ne')

/-- Conditional entropy cannot exceed the mean log number of available labels. -/
theorem support_bound [Nonempty Ω] (X : Ω → α) (Y : Ω → β) (k : Ω → ℝ)
    (hk : ∀ a b, X a = X b → k a = k b)
    (hc : ∀ a, ↑(Finset.card (Finset.image Y (Finset.univ.filter fun b => X b = X a))) ≤ k a) :
    entropy (fun a => (X a, Y a)) - entropy X ≤ Average.avg (fun a => Real.log (k a)) := by
  unfold entropy Average.avg
  rw [sub_sub_sub_cancel_left, ← sub_div, ← sub_nonpos, ← sub_div, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
  apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
  rw [← Finset.sum_fiberwise_of_maps_to (g := X) (t := univ.image X)
    (fun _ => Finset.mem_image_of_mem X)]
  apply Finset.sum_nonpos
  intro x hx
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
  exact support_class X Y k hk a (hc a)

end R2D189
