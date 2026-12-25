import R2D204.Marks
import R2D204.Product

/-!
# The two planar counts pass the replacement tests

The multiplicative wrapper lets the general group test use addition of marks.
The diagonal and antidiagonal substitutes work for all continuations.
-/
noncomputable section
namespace R2D204.Example

open Complex R2D204.Replacement

abbrev G := Multiplicative (ℂ × ℂ)

def first (x : G) : ℝ := normSq x.toAdd.1
def second (x : G) : ℝ := normSq x.toAdd.2
def plus (x : G) : ℝ := (Marks.split x.toAdd.1 x.toAdd.2).1
def minus (x : G) : ℝ := (Marks.split x.toAdd.1 x.toAdd.2).2

theorem shared_total (x : G) : plus x + minus x = first x + second x :=
  Marks.conserved _ _

theorem axes_zero : JointZero first second := by
  intro x
  change _ ↔ x.toAdd = (0,0)
  rw [Prod.ext_iff]
  simp [first, second]

theorem diagonals_zero : JointZero plus minus := by
  intro x
  constructor
  · rintro ⟨h, k⟩
    have H := shared_total x
    rw [h,k] at H
    have h₁ : 0 ≤ first x := normSq_nonneg _
    have h₂ : 0 ≤ second x := normSq_nonneg _
    apply (axes_zero x).mp
    constructor <;> linarith
  · rintro rfl
    simp [plus, minus, Marks.split]

theorem axes_pass : Pass first second := by
  constructor
  · intro x
    exact ⟨Multiplicative.ofAdd (x.toAdd.1,0), by simp [second], rfl,
      fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  · intro x
    exact ⟨Multiplicative.ofAdd (0,x.toAdd.2), by simp [first], rfl,
      fun _ => Iff.rfl, fun _ => Iff.rfl⟩

theorem profile_of_right {p : G → ℝ} {x y : G}
    (h : ∀ z, p (x * z) = p (y * z)) : Profile p x y := by
  refine ⟨by simpa using h 1, fun z => by rw [h z], ?_⟩
  intro z
  rw [mul_comm z x, mul_comm z y, h z]

theorem diagonals_pass : Pass plus minus := by
  constructor
  · intro x
    let c := (x.toAdd.1 + x.toAdd.2) / 2
    refine ⟨Multiplicative.ofAdd (c,c), by simp [minus, Marks.split], profile_of_right ?_⟩
    intro h
    simp only [plus, Marks.split]
    congr 2
    change (x.toAdd.1 + h.toAdd.1) + (x.toAdd.2 + h.toAdd.2) =
      (c + h.toAdd.1) + (c + h.toAdd.2)
    unfold c
    ring
  · intro x
    let d := (x.toAdd.1 - x.toAdd.2) / 2
    refine ⟨Multiplicative.ofAdd (d,-d), by simp [plus, Marks.split], profile_of_right ?_⟩
    intro h
    simp only [minus, Marks.split]
    congr 2
    change (x.toAdd.1 + h.toAdd.1) - (x.toAdd.2 + h.toAdd.2) =
      (d + h.toAdd.1) - (-d + h.toAdd.2)
    unfold d
    ring

theorem transverse : Transverse first second plus minus := by
  intro x h k
  apply (axes_zero x).mp
  simp [first, second, plus, minus, Marks.split] at h k ⊢
  rcases h with h | h <;> simp [h] at k ⊢ <;> exact k

end R2D204.Example
