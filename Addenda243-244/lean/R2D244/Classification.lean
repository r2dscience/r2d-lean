/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
# R²D Addendum 244 · When two implementations count as one

Equation (244.1) is proved for arbitrary maps. Proposition 244.1 is then
proved for the specific four implementations, with no bound on the
length of the observed history. The law on the image has no values
assigned to states that the comparison never represents.
-/

namespace R2D244.Classification

section General
variable {X Y : Type}

/-- The higher states represented by at least one implementation. -/
def Image (π : X → Y) := { y : Y // ∃ x, π x = y }

def project (π : X → Y) (x : X) : Image π := ⟨π x, x, rfl⟩

def Coherent (π : X → Y) (T : X → X) : Prop :=
  ∀ x y, π x = π y → π (T x) = π (T y)

def Induces (π : X → Y) (T : X → X) (F : Image π → Image π) : Prop :=
  ∀ x, project π (T x) = F (project π x)

/-- (244.1). An update descends to the represented states exactly when
its projected result is independent of the chosen representative. -/
theorem induced_iff_coherent (π : X → Y) (T : X → X) :
    (∃ F, Induces π T F) ↔ Coherent π T := by
  constructor
  · rintro ⟨F, hF⟩ x y h
    have e : project π x = project π y := Subtype.ext h
    have e' : project π (T x) = project π (T y) := by rw [hF x, hF y, e]
    exact congrArg (fun z : Image π => z.val) e'
  · intro h
    refine ⟨fun z => project π (T (Classical.choose z.property)), ?_⟩
    intro x
    apply Subtype.ext
    exact h x _ (Classical.choose_spec (project π x).property).symm

/-- Two such laws on the image coincide, including for an empty image. -/
theorem induced_unique {π : X → Y} {T : X → X} {F G : Image π → Image π}
    (f : Induces π T F) (g : Induces π T G) : F = G := by
  funext z
  obtain ⟨x, hx⟩ := z.property
  have e : project π x = z := Subtype.ext hx
  rw [← e, ← f x, ← g x]

def advance (T : X → X) (x : X) : Nat → X
  | 0 => x
  | n + 1 => T (advance T x n)

/-- One-step coherence propagates through a history of any length. -/
theorem history_projection {π : X → Y} {T : X → X} {F : Y → Y}
    (h : ∀ x, π (T x) = F (π x)) (x : X) (n : Nat) :
    π (advance T x n) = advance F (π x) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [advance, h, ih, advance]

end General

inductive Impl where
  | a | b | c | d
  deriving DecidableEq, Repr

open Impl

def implementations : List Impl := [a, b, c, d]

theorem implementations_complete (x : Impl) : x ∈ implementations := by
  cases x <;> decide

theorem implementations_nodup : implementations.Nodup := by decide

/-- The lower motion exchanges two disjoint pairs. -/
def motion : Impl → Impl
  | a => c
  | c => a
  | b => d
  | d => b

abbrev Reading := Impl → Bool

/-- false names state 0 and true names state 1. -/
def A : Reading
  | a | b => false
  | c | d => true

def B : Reading
  | a | d => false
  | c | b => true

def W (π : Reading) (i : Bool) : Nat :=
  (implementations.filter (fun x => π x == i)).length

/-- The two anchors, the higher law, and the two local counts in §244.3. -/
structure Admissible (π : Reading) : Prop where
  start : π a = false
  next : π c = true
  flips : ∀ x, π (motion x) = !(π x)
  balanced : ∀ i, W π i = 2

theorem A_admissible : Admissible A := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro x; cases x <;> rfl
  · intro i; cases i <;> rfl

theorem B_admissible : Admissible B := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro x; cases x <;> rfl
  · intro i; cases i <;> rfl

theorem A_ne_B : A ≠ B := by
  intro h
  have impossible : false = true := congrFun h b
  contradiction

/-- Proposition 244.1, exhaustiveness. After b is assigned, d is forced. -/
theorem admissible_iff (π : Reading) : Admissible π ↔ π = A ∨ π = B := by
  constructor
  · intro h
    have hd : π d = !(π b) := h.flips b
    cases hb : π b with
    | false =>
      left
      funext x
      cases x
      · exact h.start
      · exact hb
      · exact h.next
      · exact hd.trans (congrArg Bool.not hb)
    | true =>
      right
      funext x
      cases x
      · exact h.start
      · exact hb
      · exact h.next
      · exact hd.trans (congrArg Bool.not hb)
  · rintro (rfl | rfl)
    · exact A_admissible
    · exact B_admissible

theorem admissible_coherent {π : Reading} (h : Admissible π) :
    Coherent π motion := by
  intro x y eq
  rw [h.flips, h.flips, eq]

def history (π : Reading) (n : Nat) : Bool := π (advance motion a n)

/-- Every admissible reading gives 0,1,0,1,... from a. -/
theorem history_alternates {π : Reading} (h : Admissible π) (n : Nat) :
    history π n = advance Bool.not false n := by
  unfold history
  rw [history_projection h.flips, h.start]

/-- Proposition 244.1, agreement on every step, not merely a finite prefix. -/
theorem same_history : history A = history B := by
  funext n
  rw [history_alternates A_admissible, history_alternates B_admissible]

theorem same_W : W A = W B := by
  funext i
  rw [A_admissible.balanced, B_admissible.balanced]

/-- No rule using the two counts and this entire observed history can
recover the classification, even with the lower and higher laws fixed. -/
theorem no_decoder :
    ¬ ∃ read : (Bool → Nat) → (Nat → Bool) → Reading,
      ∀ π, Admissible π → read (W π) (history π) = π := by
  rintro ⟨read, hr⟩
  have h := hr A A_admissible
  rw [same_W, same_history, hr B B_admissible] at h
  exact A_ne_B h.symm

/-- A single further comparison is sufficient. -/
theorem substitution_decides {π : Reading} (h : Admissible π) :
    π b = π a ↔ π = A := by
  rcases (admissible_iff π).mp h with rfl | rfl
  · exact iff_of_true rfl rfl
  · exact iff_of_false (by decide) (Ne.symm A_ne_B)

end R2D244.Classification
