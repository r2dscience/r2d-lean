import Std

namespace R2D211

/-!
A binary encounter record h normally gives a prospective classification p=h
and the normal act is coded a=h. The independent interventions below are valid
only if each crossed comparison is admitted while the response rule is held fixed.
-/
namespace Route

abbrev Rule := Bool → Bool → Bool

def ordinary (f : Rule) := ∀ h, f h h = h
def usesPlan (f : Rule) := ∃ h, f h false ≠ f h true
def follows (f : Rule) := ∀ h p, f h p = p
def bypass (f : Rule) := ∀ h p, f h p = h

theorem use_iff (f : Rule) (norm : ordinary f) :
    usesPlan f ↔ f false true = true ∨ f true false = false := by
  have h0 := norm false
  have h1 := norm true
  constructor
  · rintro ⟨h, diff⟩
    cases h with
    | false => left; cases eq : f false true <;> simp_all
    | true => right; cases eq : f true false <;> simp_all
  · rintro (a|b)
    · exact ⟨false, by simp [h0,a]⟩
    · exact ⟨true, by simp [h1,b]⟩

theorem follows_iff (f : Rule) (norm : ordinary f) :
    follows f ↔ f false true = true ∧ f true false = false := by
  constructor
  · exact fun h => ⟨h _ _,h _ _⟩
  · rintro ⟨p,q⟩ h a
    cases h <;> cases a
    · exact norm _
    · exact p
    · exact q
    · exact norm _

theorem bypass_iff (f : Rule) (norm : ordinary f) :
    bypass f ↔ f false true = false ∧ f true false = true := by
  constructor
  · exact fun h => ⟨h _ _,h _ _⟩
  · rintro ⟨p,q⟩ h a
    cases h <;> cases a
    · exact norm _
    · exact p
    · exact q
    · exact norm _

def pure : Rule := fun _ p => p
def direct : Rule := fun h _ => h
def hybrid (row : Bool) : Rule := fun h p => if h == row then p else h

theorem ordinary_agree : ordinary pure ∧ ordinary direct ∧
    (∀ row, ordinary (hybrid row)) ∧ usesPlan pure ∧ ¬usesPlan direct := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_,⟨false, by decide⟩,?_⟩
  · intro row h
    simp [hybrid]
  · rintro ⟨h,d⟩
    exact d rfl

theorem one_cross_incomplete (row : Bool) :
    (∀ p, hybrid row row p = pure row p) ∧ ¬ follows (hybrid row) ∧
    (∀ p, hybrid (!row) row p = direct row p) ∧ ¬ bypass (hybrid (!row)) := by
  have n := ordinary_agree.2.2.1
  rw [follows_iff _ (n row), bypass_iff _ (n (!row))]
  cases row <;> decide

/-- Waiting initially is common to both plans. A subsequent cue can
make the two policies reveal their distinct commitments. -/
def later (h cue : Bool) := h && cue
theorem shared_first_action :
    later false false = later true false ∧ later false true ≠ later true true := by
  decide

end Route

end R2D211
