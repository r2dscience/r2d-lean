import R2D.Counting

/-! Two questions asked of the same preparation. The published central
fractions in Baker et al. (1998), Fig. 5, enter as data. They are percentages,
not sample sizes, rates, a time series, or counts of heads tracked individually. -/
namespace R2D.Addendum261.Muscle

inductive Condition where
  | relaxed
  | contracted
  deriving DecidableEq

inductive Orientation where
  | first
  | second
  deriving DecidableEq

open Condition Orientation

def conditions := [relaxed, contracted]
def orientations := [first, second]

/-- Rounded central values of the second population, in percentage points. -/
def secondPct : Condition → Nat
  | relaxed => 50
  | contracted => 67

def pct (m : Condition) : Orientation → Nat
  | first => 100 - secondPct m
  | second => secondPct m

def present (m : Condition) : List Orientation :=
  orientations.filter (fun o => decide (0 < pct m o))

theorem two_conditions : Once conditions ∧ conditions.length = 2 := by
  constructor
  · intro m
    cases m <;> decide
  · rfl

theorem total_percent (m : Condition) : pct m first + pct m second = 100 := by
  cases m <;> decide

theorem shift : pct contracted second = pct relaxed second + 17 ∧
    pct relaxed first = pct contracted first + 17 := by
  decide

theorem full_support (m : Condition) (o : Orientation) : 0 < pct m o := by
  cases m <;> cases o <;> decide

theorem same_alternatives (m : Condition) : present m = orientations :=
  List.filter_eq_self.mpr fun o _ => decide_eq_true (full_support m o)

theorem two_orientations_in_each (m : Condition) :
    Once (present m) ∧ (present m).length = 2 := by
  rw [same_alternatives]
  constructor
  · intro o
    cases o <;> decide
  · rfl

/-- If a single input is compatible with distinct outputs, no deterministic
rule of that input returns the right output for every compatible pair. -/
theorem no_single_answer {X Y : Type} {p : X → Y → Prop}
    {x : X} {y z : Y} (hy : p x y) (hz : p x z) (diff : y ≠ z) :
    ¬ ∃ f : X → Y, ∀ a b, p a b → f a = b := by
  rintro ⟨f,h⟩
  exact diff ((h x y hy).symm.trans (h x z hz))

theorem condition_does_not_select_orientation :
    ¬ ∃ f : Condition → Orientation, ∀ m o, 0 < pct m o → f m = o :=
  no_single_answer (p := fun m o => 0 < pct m o)
    (full_support relaxed first) (full_support relaxed second) (by decide)

theorem orientation_does_not_identify_condition :
    ¬ ∃ f : Orientation → Condition, ∀ o m, 0 < pct m o → f o = m :=
  no_single_answer (p := fun o m => 0 < pct m o)
    (full_support relaxed first) (full_support contracted first) (by decide)

theorem proportions_differ_despite_same_count :
    (present relaxed).length = (present contracted).length ∧
    pct relaxed second ≠ pct contracted second := by
  rw [same_alternatives, same_alternatives]
  decide

end R2D.Addendum261.Muscle
