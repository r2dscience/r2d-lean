import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-! # Counting one class, then making a second comparison
The admitted finite domain is given first.  The four places below are
comparison labels, with no proposed identification as a sarcomere.
-/
namespace R2D213.Scale
open Finset

variable {E A B : Type*} [DecidableEq A] [DecidableEq B]

def fiber (s : Finset E) (f : E → A) (a : A) := s.filter (fun e => f e = a)

/-- The carried count is summed over the labels that the new reading replaces. -/
theorem carry [Fintype A] (s : Finset E) (f : E → A) (g : A → B) (b : B) :
    #(fiber s (g ∘ f) b) = ∑ a ∈ fiber univ g b, #(fiber s f a) := by
  unfold fiber
  rw [sum_card_fiberwise_eq_card_filter]
  simp [Function.comp_def]

def agrees (s : Finset E) (f : E → A) : Finset (E × E) :=
  (s ×ˢ s).filter fun xy => f xy.1 = f xy.2

theorem mem_agrees {s : Finset E} {f : E → A} {x y : E} :
    (x,y) ∈ agrees s f ↔ x ∈ s ∧ y ∈ s ∧ f x = f y := by
  simp [agrees, and_assoc]

/-- Partition agreeing pairs by the common reported label. -/
theorem agreement_squares [Fintype A] (s : Finset E) (f : E → A) :
    #(agrees s f) = ∑ a : A, #(fiber s f a) ^ 2 := by
  have hf (a : A) : {z ∈ agrees s f | f z.1 = a} = fiber s f a ×ˢ fiber s f a := by
    ext ⟨x,y⟩
    simp only [mem_filter, mem_agrees, mem_product, fiber]
    exact ⟨fun ⟨⟨hx,hy,h⟩,ha⟩ => ⟨⟨hx,ha⟩,hy,h.symm.trans ha⟩,
      fun ⟨⟨hx,ha⟩,hy,hb⟩ => ⟨⟨hx,hy,ha.trans hb.symm⟩,ha⟩⟩
  have he := sum_card_fiberwise_eq_card_filter (agrees s f) univ (fun z => f z.1)
  simpa [hf, pow_two] using he.symm

theorem inclusion (s : Finset E) (f : E → A) (g : A → B) :
    agrees s f ⊆ agrees s (g ∘ f) := by
  rintro ⟨x,y⟩ h
  rw [mem_agrees] at h ⊢
  exact ⟨h.1, h.2.1, congrArg g h.2.2⟩

/-- No new agreements if and only if no two occupied labels were identified. -/
theorem no_loss (s : Finset E) (f : E → A) (g : A → B) :
    #(agrees s f) = #(agrees s (g ∘ f)) ↔
    ∀ x ∈ s, ∀ y ∈ s, g (f x) = g (f y) → f x = f y := by
  constructor
  · intro h x hx y hy he
    have heq := eq_of_subset_of_card_le (inclusion s f g) h.ge
    have hmem : (x,y) ∈ agrees s (g ∘ f) := mem_agrees.mpr ⟨hx,hy,he⟩
    rw [← heq] at hmem
    exact (mem_agrees.mp hmem).2.2
  · intro h
    apply congrArg Finset.card
    refine Subset.antisymm (inclusion s f g) ?_
    rintro ⟨x,y⟩ hh
    obtain ⟨hx,hy,he⟩ := mem_agrees.mp hh
    exact mem_agrees.mpr ⟨hx,hy,h x hx y hy he⟩

abbrev Word := (Bool × Bool) × Bool × Bool
def count (u : Bool × Bool) : ℕ := u.1.toNat + u.2.toNat
def groups (x : Word) := (count x.1, count x.2)
def total (x : Word) := (groups x).1 + (groups x).2
def across (x : Word) := (count (x.1.1,x.2.1),count (x.1.2,x.2.2))

theorem six_four_one :
    #(fiber univ total 2) = 6 ∧ #(fiber univ groups (1,1)) = 4 ∧
    #(fiber univ groups (2,0)) = 1 ∧ #(fiber univ groups (0,2)) = 1 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem four_agreements :
    #(agrees univ groups) = 36 ∧ #(agrees univ total) = 70 := by decide

def swapMiddle (x : Word) : Word := ((x.1.1,x.2.1),(x.1.2,x.2.2))

theorem transpose (x : Word) : swapMiddle (swapMiddle x) = x ∧
    groups (swapMiddle x) = across x := by exact ⟨rfl,rfl⟩

theorem same_sizes (a : ℕ × ℕ) :
    #(fiber univ groups a) = #(fiber univ across a) := by
  refine card_bij' (fun x _ => swapMiddle x) (fun x _ => swapMiddle x) ?_ ?_ ?_ ?_
  · intro x hx
    simpa [fiber, across, swapMiddle, groups] using hx
  · intro x hx
    simpa [fiber, across, swapMiddle, groups] using hx
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

theorem crossed :
    ∃ x y : Word, groups x = groups y ∧ across x ≠ across y := by
  exact ⟨((true,false),(true,false)),((true,false),(false,true)),rfl,by decide⟩

example : total ((true,true),(false,false)) = total ((true,false),(true,false)) := rfl
example : groups ((true,true),(false,false)) ≠ groups ((true,false),(true,false)) := by decide

end R2D213.Scale
