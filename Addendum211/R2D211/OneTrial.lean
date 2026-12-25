import Std

namespace R2D211

/-! The response of one boundary to two admissible records is a binary table.
     The recorder can take only one entry unless a common comparison is licensed. -/
namespace OneTrial
abbrev Table := Bool × Bool
def out (f : Table) (h : Bool) := if h then f.2 else f.1
def uses (f : Table) : Bool := f.1 ^^ f.2

theorem opposite_pair_separable (f g : Table) (h : uses f ≠ uses g) :
    ∃ x, out f x ≠ out g x := by
  by_cases e : f.1 = g.1
  · refine ⟨true, ?_⟩
    intro eq
    exact h (congrArg uses (Prod.ext e eq))
  · exact ⟨false,e⟩

theorem any_single_entry_ambiguous (h b label : Bool) :
    ∃ f, out f h = b ∧ uses f = label := by
  refine ⟨if h then (b ^^ label,b) else (b,b ^^ label), ?_⟩
  cases h <;> cases b <;> cases label <;> decide

theorem no_single_rule (h : Bool) (judge : Bool → Bool) :
    ¬ ∀ f, judge (out f h) = uses f := by
  intro rules
  obtain ⟨f,eq,label⟩ := any_single_entry_ambiguous h false (!(judge false))
  have bad := rules f
  rw [eq, label] at bad
  cases e : judge false <;> simp [e] at bad

theorem common_comparison (f : Table) :
    (out f false ^^ out f true) = uses f := rfl

/-- Allow arbitrary different tables for the two episodes, with the same label.
Observing one entry from each does not certify that label. -/
theorem unmatched (a b label : Bool) :
    ∃ f g, out f false = a ∧ out g true = b ∧ uses f = label ∧ uses g = label := by
  obtain ⟨f,hf,sf⟩ := any_single_entry_ambiguous false a label
  obtain ⟨g,hg,sg⟩ := any_single_entry_ambiguous true b label
  exact ⟨f,g,hf,hg,sf,sg⟩

def domain : List Table := [(false,false),(false,true),(true,false),(true,true)]
theorem all_tables (f : Table) : f ∈ domain ∧ domain.Nodup := by
  rcases f with ⟨a,b⟩
  cases a <;> cases b <;> decide

def conflicting (q : Table → Bool) (f g : Table) : Bool :=
   (uses f && !(uses g)) && (q f == q g)
def pairs (q : Table → Bool) :=
  (domain.flatMap fun f => domain.filter (conflicting q f)).length

theorem two_conflicts (h : Bool) : pairs (fun f => out f h) = 2 := by
  cases h <;> decide

end OneTrial

end R2D211
