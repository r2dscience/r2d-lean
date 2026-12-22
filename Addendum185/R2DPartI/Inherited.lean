import R2DPartI.Boundary

/-!
# Counting through a replacement

Addenda 120 §§3–4, 8 and 172 §§2–4. A map p assigns old units to
labels. A reading r of the labels survives on the original domain as
r ∘ p. The diagram records a comparison supplied by the enclosure.
It imposes no sampling or time order.

Aggregating the old weights preserves every such reading exactly.
Counting each new label as one unit is a separate comparison.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset

namespace R2D.PartI.Inherited

variable {X Y M : Type} [Fintype X]

/-- Aggregate a specified count profile, retaining the original units. -/
def push (p : X → Y) (w : X → ℕ) (y : Y) : ℕ :=
  ∑ x, if p x = y then w x else 0

theorem push_one (p : X → Y) (y : Y) :
    push p (fun _ => 1) y = fiberCount p y := by
  simp [push, fiberCount, Fintype.card_subtype, sum_boole]

variable [Fintype Y] (p : X → Y) (r : Y → M)

/-- Aggregation in two steps counts each source entry once. -/
theorem push_comp (w : X → ℕ) (m : M) :
    push r (push p w) m = push (r ∘ p) w m := by
  change (∑ y, if r y = m then push p w y else 0) =
    ∑ x, if r (p x) = m then w x else 0
  rw [← sum_fiberwise univ p (fun x => if r (p x) = m then w x else 0)]
  apply sum_congr rfl
  intro y _
  unfold push
  rw [← sum_filter]
  by_cases h : r y = m
  · rw [if_pos h]
    apply sum_congr rfl
    intro x hx
    rw [(mem_filter.mp hx).2, if_pos h]
  · rw [if_neg h]
    symm
    apply sum_eq_zero
    intro x hx
    rw [(mem_filter.mp hx).2, if_neg h]

/-- Every surviving distinction has exactly the original count when
each intermediate label carries the size of its original fiber. -/
theorem inherited_count (m : M) :
    push r (fiberCount p) m = fiberCount (r ∘ p) m := by
  have eq : fiberCount p = push p (fun _ => 1) := funext fun y => (push_one p y).symm
  rw [eq, push_comp, push_one]

/-- Cross products avoid division by zero. They compare ordinary ratios
where the corresponding counts on both sides are positive. -/
def Preserves : Prop :=
  ∀ i j, fiberCount (r ∘ p) i * fiberCount r j =
    fiberCount (r ∘ p) j * fiberCount r i

/-- For a fixed readable partition the exact criterion is equality
of each nonempty class mean with the overall mean. -/
theorem fixed_iff [Fintype M] [Nonempty Y] :
    Preserves p r ↔ ∀ i, push r (fiberCount p) i * Fintype.card Y =
      Fintype.card X * fiberCount r i := by
  simp only [inherited_count]
  constructor
  · intro h i
    rw [partition_count r, partition_count (r ∘ p), mul_sum, sum_mul]
    exact sum_congr rfl fun j _ => h i j
  · intro h i j
    apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := Y))
    rw [mul_right_comm _ (fiberCount r j), h i, mul_right_comm (fiberCount (r ∘ p) j) (fiberCount r i), h j]
    exact mul_right_comm _ _ _

/-- A common conversion factor is sufficient for every readable partition. -/
theorem common_count {a : ℕ} (hp : ∀ y, fiberCount p y = a) (m : M) :
    fiberCount (r ∘ p) m = a * fiberCount r m := by
  rw [← inherited_count, ← push_one r]
  simp [push, hp, ← sum_filter, mul_comm]

theorem common_preserves {a : ℕ} (hp : ∀ y, fiberCount p y = a) :
    Preserves p r := by
  intro i j
  rw [common_count p r hp i, common_count p r hp j, mul_right_comm]

theorem singleton_count (y : Y) : fiberCount id y = 1 := by
  simp [fiberCount, Fintype.card_subtype]

/-- Reading each individual label suffices to test universal preservation. -/
theorem singleton_iff :
    Preserves p id ↔ ∃ a : ℕ, ∀ y, fiberCount p y = a := by
  constructor
  · intro h
    cases isEmpty_or_nonempty Y with
    | inl _ => exact ⟨0, fun y => isEmptyElim y⟩
    | inr hy =>
      obtain ⟨y⟩ := hy
      exact ⟨fiberCount p y, fun z => by simpa [singleton_count] using h z y⟩
  · rintro ⟨a, ha⟩
    exact common_preserves p id ha

/-- Quantifying over every reading is stronger than fixing a partition.
One-per-label counting preserves every ratio exactly when all label
fibers have equal size. For a surjection onto a nonempty domain that
size is positive. -/
theorem every_iff :
    (∀ (T : Type) (read : Y → T), Preserves p read) ↔
      ∃ a : ℕ, ∀ y, fiberCount p y = a := by
  constructor
  · exact fun h => (singleton_iff p).mp (h Y id)
  · rintro ⟨a, ha⟩ T read
    exact common_preserves p read ha

/-- With a complete cover of a nonempty label domain the common
conversion is positive. This excludes a vacuous all-zero comparison. -/
theorem covered_iff [Nonempty Y] (cover : Function.Surjective p) :
    (∀ (T : Type) (read : Y → T), Preserves p read) ↔
      ∃ a : ℕ, 0 < a ∧ ∀ y, fiberCount p y = a := by
  rw [every_iff]
  constructor
  · rintro ⟨a, h⟩
    obtain ⟨y⟩ := ‹Nonempty Y›
    obtain ⟨x, hx⟩ := cover y
    refine ⟨a, ?_, h⟩
    rw [← h y]
    exact Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
  · exact fun ⟨a, _, h⟩ => ⟨a, h⟩

omit [Fintype Y] in
/-- A symmetry of labels that lifts reversibly to source units
preserves the corresponding fiber sizes. -/
theorem lift_equal (σ : Equiv.Perm X) (ρ : Equiv.Perm Y)
    (lift : ∀ x, p (σ x) = ρ (p x)) (y : Y) :
    fiberCount p y = fiberCount p (ρ y) := by
  apply Fintype.card_congr
  refine Equiv.subtypeEquiv σ (fun x => ?_)
  rw [lift, ρ.injective.eq_iff]

/-- If every label can be carried to every other by a lifted symmetry,
ordinary one-per-label counting preserves every readable ratio. The
symmetries must concern the actual count domain used in the comparison. -/
theorem transitive_suffices
    (symm : ∀ y z, ∃ (σ : Equiv.Perm X) (ρ : Equiv.Perm Y),
      ρ y = z ∧ ∀ x, p (σ x) = ρ (p x)) :
    ∀ (T : Type) (read : Y → T), Preserves p read := by
  apply (every_iff p).mpr
  apply (singleton_iff p).mp
  intro y z
  obtain ⟨σ, ρ, hz, lift⟩ := symm y z
  simpa [singleton_count, hz] using (lift_equal p σ ρ lift y)

end R2D.PartI.Inherited
