import Std

namespace R2D211

/-!
Addendum 211. Comparison at the specified boundary and at the observer.
Run with Lean 4.19.0 and Std.


The first two sections check logical distinctions. The last section constructs
a counterexample to an inference about the past from a fixed reference test.
No physical interpretation or property of sentience is postulated.
-/

namespace Whole

section Comparisons
variable {E Z : Type}

/-- Fixed on each class of a specified comparison. -/
def Respects (k : E → Z) (c : E → Bool) : Prop :=
  ∀ x y, k x = k y → c x = c y

/-- The assignment of a target to the comparison classes is well defined. -/
theorem factors (k : E → Z) (c : E → Bool) :
    Respects k c ↔ ∃ d : Z → Bool, ∀ x, d (k x) = c x := by
  constructor
  · intro h
    classical
    refine ⟨fun z => decide (∃ y, k y = z ∧ c y = true), ?_⟩
    intro x
    cases e : c x with
    | true =>
      have yes : ∃ y, k y = k x ∧ c y = true := ⟨x,rfl,e⟩
      simp [yes]
    | false =>
      have no : ¬ ∃ y, k y = k x ∧ c y = true := by
        rintro ⟨y,eq,hy⟩
        exact Bool.noConfusion (hy.symm.trans ((h y x eq).trans e))
      simp [no]
  · rintro ⟨d,hd⟩ x y eq
    exact (hd x).symm.trans ((congrArg d eq).trans (hd y))

/-- One bit describes a whole-level function, the other its implementation.
Here the witness target is the implementation bit. -/
theorem readable_without_whole_invariance :
    Respects (@Prod.snd Bool Bool) Prod.snd ∧
    ¬ Respects (@Prod.fst Bool Bool) Prod.snd := by
  refine ⟨fun _ _ eq => eq, ?_⟩
  intro h
  exact Bool.noConfusion (h (false,false) (false,true) rfl)

/-- An observer who sees only the implementation bit can miss the whole bit.
The examples are logical independence checks using a declared product. -/
theorem whole_invariance_without_readability :
    Respects (@Prod.fst Bool Bool) Prod.fst ∧
    ¬ Respects (@Prod.snd Bool Bool) Prod.fst := by
  refine ⟨fun _ _ eq => eq, ?_⟩
  intro h
  exact Bool.noConfusion (h (false,false) (true,false) rfl)
end Comparisons

section Continuations
variable {E A Z R : Type}

/-- The enclosure supplies the continuation relation before a rule is chosen. -/
def CanMeet (ok : E → A → Prop) (read : E → Z) : Prop :=
  ∃ f : Z → A, ∀ e, ok e (f (read e))

theorem common_act (ok : E → A → Prop) (read : E → Z)
    (works : CanMeet ok read) (x y : E) (eq : read x = read y) :
    ∃ a, ok x a ∧ ok y a := by
  obtain ⟨f,hf⟩ := works
  exact ⟨f (read x),hf x,by rw [eq]; exact hf y⟩

/-- If two cases share a coarse read but have no common acceptable act,
any successful refined rule must distinguish the records in these cases. -/
theorem refinement_needed (ok : E → A → Prop) (base : E → Z) (record : E → R)
    (x y : E) (eq : base x = base y) (disjoint : ¬ ∃ a, ok x a ∧ ok y a)
    (works : CanMeet ok (fun e => (base e,record e))) :
    ¬ CanMeet ok base ∧ record x ≠ record y := by
  constructor
  · exact fun h => disjoint (common_act ok base h x y eq)
  · intro he
    exact disjoint (common_act ok _ works x y (Prod.ext eq he))

/-- A common safe act can coexist with two different unobserved situations. -/
theorem common_without_identification :
    CanMeet (fun e a : Bool => a = false ∨ a = e) (fun _ => ()) ∧
    ¬ Respects (fun _ : Bool => ()) id := by
  refine ⟨⟨fun _ => false,fun _ => Or.inl rfl⟩, ?_⟩
  intro h
  exact Bool.noConfusion (h false true rfl)
end Continuations

namespace Crossing

inductive Setting | one | two | three | four
  deriving DecidableEq, Repr
open Setting

def settings := [one,two,three,four]
def count (f : Setting → Bool) := (settings.filter f).length

/-- The forecast p(h) is h in settings 1, 2 and 3 and constant in setting 4. -/
def forecast (i : Setting) (h : Bool) : Bool :=
  match i with
  | four => true
  | _ => h

inductive Rule | follow | either
  deriving DecidableEq, Repr

/-- In setting 1, compare p with h OR p. Other settings are held fixed. -/
def act (m : Rule) (i : Setting) (h p : Bool) : Bool :=
  match i with
  | one => match m with
    | .follow => p
    | .either => h || p
  | two | three => h
  | four => p

def first (i : Setting) := forecast i false != forecast i true
def second (m : Rule) (i : Setting) := act m i false false != act m i false true
def bothAt (m : Rule) (h : Bool) (i : Setting) :=
  act m i h (forecast i false) != act m i h (forecast i true)

/-- Even full matching of both reference tests and both ordinary rows
for every setting leaves the crossed row (h=1, p=0) undetermined. -/
theorem same_observations (i : Setting) (h p : Bool) :
    act .follow i h (forecast i h) = act .either i h (forecast i h) ∧
    act .follow i false p = act .either i false p := by
  cases i <;> cases h <;> cases p <;> decide

theorem same_margins_and_overlap (m : Rule) :
    count first = 3 ∧ count (second m) = 2 ∧
    count (fun i => first i && second m i) = 1 ∧
    count (bothAt m false) = 1 := by
  cases m <;> decide

theorem different_at_realized_history :
    count (bothAt .follow true) = 1 ∧ count (bothAt .either true) = 0 := by
  decide

theorem missing_comparison :
    act .follow one true false = false ∧ act .either one true false = true := by
  decide

end Crossing
end Whole

end R2D211
