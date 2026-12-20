import R2DPartI.RankTest
import R2DPartI.ExtensionTests

/-!
# Sharp size of an exact extension test

For two positive native classes admit all positive integer repetition
profiles. Compare fixed candidate extensions using the ratio of their
occupied counts. Each such test becomes a homogeneous integer row.
No test is permitted to change the underlying repetition profile.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace R2D.PartI.ExtensionTests
open Finset

variable {X Y T : Type} [Fintype X] [Fintype Y] [Fintype T]

def row (a : X → ℕ) (b : Y → ℕ) : X ⊕ Y → ℤ :=
  Sum.elim (fun x => (a x : ℤ) * (∑ y, (b y : ℤ)))
           (fun y => -((b y : ℤ) * (∑ x, (a x : ℤ))))

theorem sum_zero (a : X → ℕ) (b : Y → ℕ) : ∑ z, row a b z = 0 := by
  rw [Fintype.sum_sum_type]
  simp only [row, Sum.elim_inl, Sum.elim_inr, sum_neg_distrib, ← sum_mul]
  ring

theorem row_iff (a : X → ℕ) (b : Y → ℕ) (r : X ⊕ Y → ℕ) :
    (∑ z, row a b z * (r z : ℤ)) = 0 ↔
      Agrees (fun x => r (.inl x)) (fun y => r (.inr y)) a b := by
  rw [Fintype.sum_sum_type]
  simp only [row, Sum.elim_inl, Sum.elim_inr, neg_mul, sum_neg_distrib]
  have rearrange {U : Type} [Fintype U] (f g : U → ℕ) (m : ℤ) :
      (∑ x, (f x : ℤ) * m * (g x : ℤ)) = (slots g f : ℤ) * m := by
    simp only [slots, Nat.cast_sum, Nat.cast_mul, sum_mul]
    apply sum_congr rfl
    intros
    ring
  rw [rearrange a (fun x => r (.inl x)), rearrange b (fun y => r (.inr y)),
    ← sub_eq_add_neg, sub_eq_zero, Agrees]
  norm_cast

/-- For every proposed smaller family, a positive nonconstant record
passes all the proposed comparisons. This even allows zero extensions. -/
theorem too_few (a : T → X → ℕ) (b : T → Y → ℕ)
    (few : Fintype.card T + 1 < Fintype.card X + Fintype.card Y) :
    ∃ (w : X → ℕ) (v : Y → ℕ), (∀ x, 0 < w x) ∧ (∀ y, 0 < v y) ∧
      ¬ Common w v ∧ ∀ t, Agrees w v (a t) (b t) := by
  obtain ⟨r,hr,⟨x,y,hxy⟩,he⟩ :=
    RankTest.insufficient_tests (fun t => row (a t) (b t))
      (fun t => sum_zero _ _) (by rw [Fintype.card_sum]; exact few)
  refine ⟨fun u => r (.inl u), fun u => r (.inr u), fun _ => hr _, fun _ => hr _,
    ?_, fun t => (row_iff _ _ r).mp (he t)⟩
  rintro ⟨n,hi,hk⟩
  have allEq : ∀ z, r z = n := Sum.rec hi hk
  exact hxy ((allEq x).trans (allEq y).symm)

/-- An optimal list includes the all-single comparison and varies all
except one reference in each class. -/
abbrev Test (x₀ : X) (y₀ : Y) :=
  Unit ⊕ (↥(Finset.univ.erase x₀)) ⊕ (↥(Finset.univ.erase y₀))

theorem optimal (x₀ : X) (y₀ : Y) :
    Fintype.card (Test x₀ y₀) + 1 = Fintype.card X + Fintype.card Y ∧
    ∃ (a : Test x₀ y₀ → X → ℕ) (b : Test x₀ y₀ → Y → ℕ),
      (∀ t x, 0 < a t x) ∧ (∀ t y, 0 < b t y) ∧
      ∀ (w : X → ℕ) (v : Y → ℕ), (∀ t, Agrees w v (a t) (b t)) ↔ Common w v := by
  constructor
  · simp only [Test, Fintype.card_sum, Fintype.card_unit, Fintype.card_coe, ← add_assoc]
    exact count_tests x₀ y₀
  let a : Test x₀ y₀ → X → ℕ :=
    Sum.elim (fun _ => one) (Sum.elim (fun x => extra x.val) (fun _ => one))
  let b : Test x₀ y₀ → Y → ℕ :=
    Sum.elim (fun _ => one) (Sum.elim (fun _ => one) (fun y => extra y.val))
  refine ⟨a,b,?_,?_,?_⟩
  · rintro (_|x|y) z <;> simp [a, one, extra]
  · rintro (_|x|y) z <;> simp [b, one, extra]
  intro w v
  rw [← checks_iff w v x₀ y₀]
  constructor
  · intro h
    exact ⟨h (.inl ()), fun x hx => h (.inr (.inl ⟨x, mem_erase.mpr ⟨hx,mem_univ _⟩⟩)),
      fun y hy => h (.inr (.inr ⟨y, mem_erase.mpr ⟨hy,mem_univ _⟩⟩))⟩
  · rintro ⟨h,s,t⟩ (_|x|y)
    · exact h
    · exact s _ (mem_erase.mp x.property).1
    · exact t _ (mem_erase.mp y.property).1

end R2D.PartI.ExtensionTests
