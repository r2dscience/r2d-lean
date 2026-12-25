import R2D206.Multiplicity
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod

/-!
# Which assignments can replace one another?

A binary assignment is the subset of places carrying the first mark.
The two joint enclosures admit all pairs or only equal pairs.
-/
namespace R2D206.Assignments
open Finset Multiplicity
set_option autoImplicit false

abbrev Assignment (m : ℕ) := Finset (Fin (2*m))

def reading {m : ℕ} (x : Assignment m) := x.card

def fiber (m j : ℕ) : Finset (Assignment m) :=
  univ.filter (fun x => reading x = j)

theorem fiber_eq (m j : ℕ) :
    fiber m j = powersetCard j (univ : Finset (Fin (2*m))) := by
  ext x
  simp [fiber,reading]

theorem fiber_count (m j : ℕ) : (fiber m j).card = (2*m).choose j := by
  rw [fiber_eq,card_powersetCard]
  simp

theorem all_count (m : ℕ) : (univ : Finset (Assignment m)).card = 4^m := by
  change (univ : Finset (Fin (2*m))).powerset.card = 4^m
  rw [card_powerset,card_univ,Fintype.card_fin,pow_mul]
  norm_num

def separate {m : ℕ} (S : Finset (Assignment m)) := S ×ˢ S

def together {m : ℕ} (S : Finset (Assignment m)) := S.image (fun x => (x,x))

theorem joint_counts {m : ℕ} (S : Finset (Assignment m)) :
    (separate S).card = S.card^2 ∧ (together S).card = S.card := by
  constructor
  · exact (card_product S S).trans (sq _).symm
  · exact card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

theorem four_places :
    let U : Finset (Assignment 2) := univ
    let B := fiber 2 2
    U.card = 16 ∧ B.card = 6 ∧
    (separate U).card = 256 ∧ (separate B).card = 36 ∧
    (together U).card = 16 ∧ (together B).card = 6 := by
  dsimp only
  simp only [(joint_counts _).1,(joint_counts _).2,all_count,fiber_count]
  decide

/-- The joint count divided by the joint middle count and the spacing
denominator, without summing or estimating any individual probabilities. -/
theorem count_ratio (m : ℕ) :
    ((separate (univ : Finset (Assignment m))).card : ℝ) /
      (m * ((separate (fiber m m)).card : ℝ)) = coefficient m := by
  simp only [(joint_counts _).1,all_count,fiber_count,coefficient,peak]
  push_cast
  rw [← pow_mul, mul_comm m 2, pow_mul]
  norm_num

end R2D206.Assignments
