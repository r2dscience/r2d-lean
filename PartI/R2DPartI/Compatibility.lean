import R2DPartI.Boundary
import R2DPartI.Readings

/-!
# Part I • Compatibility fibers, extension and reconstruction

U is the enclosing domain of formal realizations, for example the microstates
of an enclosing boundary or the fiber of a fixed enclosing state. A general
relation E is allowed. Reconstruction requires a partition hypothesis.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset

namespace R2D.PartI.Compatibility

variable {X M U : Type} (E : M → U → Prop)

/-- Definition 18. No local representative is chosen. -/
def conditional [Fintype U] (i : M) : ℕ := Fintype.card {u : U // E i u}

/-- Each enclosing possibility belongs to just one of the local classes. -/
def Partitions : Prop := ∀ u, ∃! i, E i u

theorem classified_partition (π : U → M) :
    Partitions (fun i u => π u = i) :=
  fun u => ⟨π u, rfl, fun _ h => h.symm⟩

theorem conditional_pos [Fintype U] (i : M) :
    0 < conditional E i ↔ ∃ u, E i u := by
  unfold conditional
  rw [Fintype.card_pos_iff]
  exact ⟨fun ⟨u⟩ => ⟨u.val, u.property⟩, fun ⟨u, h⟩ => ⟨⟨u, h⟩⟩⟩

/-- Double counting makes explicit what goes wrong if a whole is counted twice. -/
theorem incidence_sum [Fintype U] [Fintype M] :
    (∑ i, conditional E i) = ∑ u, Fintype.card {i : M // E i u} := by
  simp only [conditional, Fintype.card_subtype, card_filter]
  exact sum_comm

/-- T9, the finite count before logarithms. -/
theorem reconstruction [Fintype U] [Fintype M] (h : Partitions E) :
    Fintype.card U = ∑ i, conditional E i := by
  rw [incidence_sum]
  have one (u : U) : Fintype.card {i : M // E i u} = 1 := by
    obtain ⟨i, hi, hu⟩ := h u
    letI : Unique {j : M // E j u} :=
      ⟨⟨⟨i, hi⟩⟩, fun j => Subtype.ext (hu j.val j.property)⟩
    exact Fintype.card_unique
  simp [one]

/-- A check on the partition hypothesis. The same enclosing realization
is compatible with two local labels. Summing gives two rather than one. -/
theorem overlap :
    (∑ i : Bool, conditional (fun (_ : Bool) (_ : Unit) => True) i) = 2 ∧
    Fintype.card Unit = 1 := by
  simp [conditional, Fintype.card_subtype_true]

variable [Fintype X] [Fintype U]

/-- Def. 19. The mean is interpreted only where the local W is positive. -/
def extension (B : Boundary X M) (i : M) : ℝ :=
  Readings.K (B.W i) (conditional E i)

/-- Def. 20. Applications require a positive numerator and denominator. -/
def possibility (B : Boundary X M) (i : M) : ℝ :=
  Readings.possibility (B.W i) (conditional E i)

/-- If a compatible whole selects one local representative, its fiber splits
by representative. This is an extra structure, not implicit in E. -/
theorem extension_mean (B : Boundary X M) (i : M)
    (pick : {u : U // E i u} → B.Fiber i) :
    extension E B i = (∑ μ, (fiberCount pick μ : ℝ)) / B.W i := by
  unfold extension Readings.K conditional
  rw [partition_count pick, Nat.cast_sum]

theorem uniform_per_representative (B : Boundary X M) (i : M)
    (hi : 0 < B.W i) (pick : {u : U // E i u} → B.Fiber i)
    (r : ℕ) (uniform : ∀ μ, fiberCount pick μ = r) :
    extension E B i = (r : ℝ) := by
  rw [extension_mean E B i pick]
  simp only [uniform, sum_const, card_univ, nsmul_eq_mul]
  change (B.W i : ℝ) * (r : ℝ) / B.W i = _
  rw [mul_comm, mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hi).ne']

/-- A.3 T9 with a restricted sum. Inactive classes contribute zero counts,
and no logarithm of zero is interpreted as a physical reading. -/
theorem reconstruction_support [Fintype M] (B : Boundary X M)
    (h : Partitions E) (valid : ∀ i, 0 < conditional E i → 0 < B.W i) :
    (Fintype.card U : ℝ) =
      ∑ i ∈ univ.filter (fun i => 0 < conditional E i),
        (B.W i : ℝ) * Real.exp (possibility E B i) := by
  let s := univ.filter (fun i => 0 < conditional E i)
  have part : Fintype.card U = ∑ i ∈ s, conditional E i := by
    rw [reconstruction E h]
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    exact Nat.eq_zero_of_not_pos fun hp => hn (mem_filter.mpr ⟨hi, hp⟩)
  have pos (i : M) (hi : i ∈ s) : 0 < conditional E i := (mem_filter.mp hi).2
  apply Readings.reconstruct s (fun i => (B.W i : ℝ)) (fun i => (conditional E i : ℝ))
  · exact_mod_cast part
  · exact fun i hi => Nat.cast_pos.mpr (valid i (pos i hi))
  · exact fun i hi => Nat.cast_pos.mpr (pos i hi)

/-- In the full-support case, this is literally the unrestricted sum in A.3. -/
theorem reconstruction_all [Fintype M] (B : Boundary X M)
    (h : Partitions E) (native : ∀ i, 0 < B.W i)
    (full : ∀ i, 0 < conditional E i) :
    (Fintype.card U : ℝ) = ∑ i, (B.W i : ℝ) * Real.exp (possibility E B i) := by
  rw [reconstruction_support E B h (fun i _ => native i)]
  rw [filter_true_of_mem (fun i _ => full i)]

/-- T7 as an identity about actual fiber cardinalities. -/
theorem direction (B : Boundary X M) (i k : M)
    (hi : 0 < B.W i) (hk : 0 < B.W k)
    (ei : 0 < conditional E i) (ek : 0 < conditional E k) :
    (Real.log (B.W k) - Real.log (B.W i)) +
      (possibility E B k - possibility E B i) =
        Real.log ((conditional E k : ℝ) / conditional E i) :=
  Readings.directional_identity (Nat.cast_pos.mpr hi) (Nat.cast_pos.mpr hk)
    (Nat.cast_pos.mpr ei) (Nat.cast_pos.mpr ek)

end R2D.PartI.Compatibility
