import R2DPartI.Inherited
import R2DPartI.Carry
import R2DPartI.Compatibility

/-!
# What a replacement must preserve

A fixed count and a comparison of counts at distinct boundaries have
different criteria. The first result handles arbitrary nonnegative integer
weights. The last uses the independently specified compatible domain in
Part I. Neither proof assumes an occurrence or occupancy law.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace R2D.PartI.Survival
open Inherited

variable {X Y M : Type} [Fintype X] [Fintype Y]

/-- An exact reading of *all* retained counts has a unique weight on
each carried label. It is the sum of the original weights in its fiber. -/
theorem unique_weight (p : X → Y) (w : X → ℕ) (v : Y → ℕ) :
    (∀ (A : Type) (r : Y → A) (i : A), push r v i = push (r ∘ p) w i) ↔
    v = push p w := by
  constructor
  · intro h
    funext y
    simpa [push] using h Y id y
  · rintro rfl A r i
    exact push_comp p r w i

/-- On a covered domain, any distinction that the carried label can
recover has the same count when the carried label keeps its weight.
The descent hypothesis is exactly the earlier definition of survival. -/
theorem readable (p : X → Y) (f : X → M) (cover : Function.Surjective p)
    (survives : Carry.Determines p f) :
    ∃ r : Y → M, f = r ∘ p ∧
      ∀ w : X → ℕ, ∀ i : M, push r (push p w) i = push f w i := by
  obtain ⟨d,h⟩ := survives
  let r : Y → M := fun y => d ⟨y, cover y⟩
  have hf : f = r ∘ p := funext fun x => (h x).symm
  refine ⟨r,hf,fun w i => ?_⟩
  rw [hf, push_comp]

/-- For a specified pair of local classes, preserving their native ratio
under a further enclosing restriction is equivalent to zero directional
possibility. All four counts are positive. -/
theorem extension_ratio_iff {U : Type} [Fintype U]
    (B : Boundary X M) (D : M → U → Prop) (i k : M)
    (hi : 0 < B.W i) (hk : 0 < B.W k)
    (ei : 0 < Compatibility.conditional D i)
    (ek : 0 < Compatibility.conditional D k) :
    (Compatibility.conditional D k : ℝ) / Compatibility.conditional D i =
        (B.W k : ℝ) / B.W i ↔
        Compatibility.possibility D B k - Compatibility.possibility D B i = 0 := by
  have a : (0 : ℝ) < B.W i := Nat.cast_pos.mpr hi
  have b : (0 : ℝ) < B.W k := Nat.cast_pos.mpr hk
  have c : (0 : ℝ) < Compatibility.conditional D i := Nat.cast_pos.mpr ei
  have d : (0 : ℝ) < Compatibility.conditional D k := Nat.cast_pos.mpr ek
  have e := Compatibility.direction D B i k hi hk ei ek
  rw [← Real.log_div b.ne' a.ne'] at e
  constructor
  · intro q
    rw [q] at e
    exact add_eq_left.mp e
  · intro q
    rw [q, add_zero] at e
    exact Real.log_injOn_pos (div_pos d c) (div_pos b a) e.symm

/-! ## The four binary positions in Addendum 120 §120.8 -/

abbrev Pair := Bool × Bool
def active (x : Pair) : Fin 3 :=
  ⟨x.1.toNat + x.2.toNat, by rcases x with ⟨a,b⟩; cases a <;> cases b <;> decide⟩
def group (x : Pair × Pair) := (active x.1, active x.2)
def total (x : Fin 3 × Fin 3) := x.1.val + x.2.val

private theorem count_by_filter {S : Type} [Fintype S] (f : S → ℕ) (i : ℕ) :
    fiberCount f i = (Finset.univ.filter (fun x => f x = i)).card := by
  unfold fiberCount
  refine Eq.trans ?_ (Fintype.card_subtype (fun x => f x = i))
  congr 1
  exact Subsingleton.elim _ _

/-- Total activity is readable at both boundaries. Every pair of group
counts occurs. The original and inherited readings give 6 versus 1,
and the unit reading of the nine distinct labels gives 3 versus 1. -/
theorem four_positions :
    (∀ y : Fin 3 × Fin 3, ∃ x : Pair × Pair, group x = y) ∧
    fiberCount (total ∘ group) 2 = 6 ∧ fiberCount (total ∘ group) 0 = 1 ∧
    push total (fiberCount group) 2 = 6 ∧ push total (fiberCount group) 0 = 1 ∧
    fiberCount total 2 = 3 ∧ fiberCount total 0 = 1 := by
  simp only [inherited_count, count_by_filter]
  decide

end R2D.PartI.Survival
