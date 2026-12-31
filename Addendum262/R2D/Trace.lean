import Std

/-! A record is given by its first sample x and the remaining list xs.
The observation f specifies which distinction is being counted. -/
namespace R2D.Addendum262

variable {X I : Type} [DecidableEq I]

/-- Contribution of one adjacent pair of observed states. -/
def step (a b : I) : Nat := if a = b then 0 else 1

/-- Number of changes seen by f on the nonempty record x :: xs. -/
def changes (f : X → I) (x : X) : List X → Nat
  | [] => 0
  | y :: ys => step (f x) (f y) + changes f y ys

theorem changes_le_length (f : X → I) (x : X) (xs : List X) :
    changes f x xs ≤ xs.length := by
  induction xs generalizing x with
  | nil => exact Nat.le_refl 0
  | cons y ys ih =>
    have h := ih y
    simp only [changes, step, List.length_cons]
    split <;> omega

/-- A zero count checks every sample, including those between the endpoints. -/
theorem zero_iff_constant (f : X → I) (x : X) (xs : List X) :
    changes f x xs = 0 ↔ ∀ y ∈ xs, f y = f x := by
  induction xs generalizing x with
  | nil => simp [changes]
  | cons y ys ih =>
    rw [changes, Nat.add_eq_zero_iff, ih]
    by_cases h : f y = f x
    · simp [step, h]
    · simp [step, h, Ne.symm h]

/-- A second sample with the same observed value contributes no new change. -/
theorem repeat_observation (f : X → I) (x y : X) (xs : List X) (h : f x = f y) :
    changes f x (y :: xs) = changes f x xs := by
  cases xs <;> simp [changes, step, h]

/-- Appending a final observation adds the contribution from the last pair. -/
theorem changes_append_one (f : X → I) (x : X) (xs : List X) (y : X) :
    changes f x (xs ++ [y]) =
      changes f x xs + step (f ((x :: xs).getLast (by simp))) (f y) := by
  induction xs generalizing x with
  | nil => simp [changes]
  | cons z zs ih =>
    rw [List.cons_append, changes, ih z, changes, Nat.add_assoc]
    rfl

theorem step_triangle (a b c : I) : step a c ≤ step a b + step b c := by
  by_cases h : a = b
  · simp [step, h]
  · unfold step
    rw [if_neg h]
    split <;> omega

/-- Skipping the sample y can conceal changes. -/
theorem skip_sample (f : X → I) (x y : X) (xs : List X) :
    changes f x xs ≤ changes f x (y :: xs) := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons z zs =>
    have h := step_triangle (f x) (f y) (f z)
    simp only [changes]
    omega

/-- Keep the first sample and any ordered subsequence of the remaining ones. -/
theorem changes_sublist (f : X → I) (x : X) {xs ys : List X} (h : xs.Sublist ys) :
    changes f x xs ≤ changes f x ys := by
  induction h generalizing x with
  | slnil => exact Nat.le_refl _
  | cons y _ ih => exact Nat.le_trans (ih x) (skip_sample f x y _)
  | cons₂ y _ ih => exact Nat.add_le_add_left (ih y) _

/-- For statements about sublists the empty record is allowed and counts zero. -/
def transitions (f : X → I) : List X → Nat
  | [] => 0
  | x :: xs => changes f x xs

theorem transitions_sublist (f : X → I) {xs ys : List X} (h : xs.Sublist ys) :
    transitions f xs ≤ transitions f ys := by
  induction h with
  | slnil => exact Nat.le_refl _
  | @cons xs ys y _ ih =>
    apply Nat.le_trans ih
    cases ys with
    | nil => exact Nat.zero_le _
    | cons z zs => exact Nat.le_add_left _ _
  | cons₂ y h _ => exact changes_sublist f y h

end R2D.Addendum262
