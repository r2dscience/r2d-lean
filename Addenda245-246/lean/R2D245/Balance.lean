/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
# Addendum 245 · When do two compensations express the same invariance?

For a comparison against two descriptions, a change of description must
intertwine the transitions and recover the stated reading. The result gives
an exact condition to test. Existence of such a map from muscle to an
arithmetic shtuka is not an assumption of the counting calculations.
-/
namespace R2D245.Balance

section Comparisons
variable {X Y A : Type} {T : X → X} {S : Y → Y} {f : X → Y} {r : X → A} {w : Y → A}

theorem transfer_invariance (transition : ∀ x, f (T x) = S (f x))
    (reading : ∀ x, r x = w (f x)) (inv : ∀ y, w (S y) = w y) (x : X) :
    r (T x) = r x := by
  rw [reading (T x), transition, inv, ← reading x]

theorem no_single_reading {x x' : X} (same : f x = f x') (diff : r x ≠ r x') :
    ¬ ∃ g : Y → A, ∀ a, r a = g (f a) := by
  rintro ⟨g, h⟩
  exact diff ((h x).trans ((congrArg g same).trans (h x').symm))

/-- A shared invariant alone does not force a map matching the two changes.
The Bool flip has no fixed point, the identity has one. -/
theorem invariant_without_intertwiner :
    (∀ x : Bool, (fun _ : Bool => true) (id x) = (fun _ : Bool => true) x) ∧
    (∀ x : Bool, (fun _ : Bool => true) (!x) = (fun _ : Bool => true) x) ∧
    ¬ ∃ g : Bool → Bool, ∀ a, g (id a) = !(g a) := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
  rintro ⟨g, h⟩
  have e : g true = !(g true) := h true
  cases he : g true <;> rw [he] at e <;> contradiction
end Comparisons

/-- Only the additive laws used below are needed. Values can already
be in common energy units. -/
structure SumLaw (A : Type) where
  add : A → A → A
  assoc : ∀ x y z, add (add x y) z = add x (add y z)
  commute : ∀ x y, add x y = add y x
  cancel : ∀ x y z, add x y = add x z → y = z

section Compensation
variable {A : Type} (s : SumLaw A)
local infixl:65 " ⊕ₑ " => s.add

/-- Compare two balances at one fixed standard term. r is the population
term, c the phosphate term and m the mechanical term. -/
theorem compensated_iff (r c m r' c' m' : A)
    (balance : (r ⊕ₑ c) ⊕ₑ m = (r' ⊕ₑ c') ⊕ₑ m') :
    r = r' ↔ c ⊕ₑ m = c' ⊕ₑ m' := by
  rw [s.assoc, s.assoc r'] at balance
  constructor
  · intro e
    rw [← e] at balance
    exact s.cancel _ _ _ balance
  · intro e
    rw [← e, s.commute r, s.commute r'] at balance
    exact s.cancel _ _ _ balance

/-- A compensating change of the two energetic terms leaves the sum fixed. -/
theorem exchange (r c m m' d : A) (offset : m = d ⊕ₑ m') :
    (r ⊕ₑ c) ⊕ₑ m = (r ⊕ₑ (c ⊕ₑ d)) ⊕ₑ m' := by
  rw [offset, s.assoc, s.assoc r (s.add c d), s.assoc c]

end Compensation
end R2D245.Balance
