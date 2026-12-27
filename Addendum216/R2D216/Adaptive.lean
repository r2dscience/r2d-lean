import Std

/-!
# Observers with a finite number of calls

The type Q contains the admissible questions. A deterministic observer may
decide to stop or pick its next question from the entire ordered transcript.
Each instrument is a fixed, total function of this one question. There is no
sampling, information about other completions, or accumulation between calls.
-/
namespace R2D216
set_option autoImplicit false

abbrev History (Q : Type) := List (Q × Bool)
abbrev Observer (Q : Type) := History Q → Sum Q Bool

variable {Q : Type}

/-- Return the record and the decision. A missing decision means the observer
wanted another question after the allowed number of calls was exhausted. -/
def run (read : Q → Bool) (strategy : Observer Q) :
    Nat → History Q → History Q × Option Bool
  | 0, h =>
    match strategy h with
    | .inl _ => (h, none)
    | .inr d => (h, some d)
  | n+1, h =>
    match strategy h with
    | .inl q => run read strategy n (h ++ [(q, read q)])
    | .inr d => (h, some d)

variable {f g : Q → Bool}

/-- The same replies force the same future record and
verdict even when the observer starts with a shared nonempty history. -/
theorem same_run (agree : ∀ q, f q = g q) (s : Observer Q)
    (n : Nat) (h : History Q) : run f s n h = run g s n h := by
  induction n generalizing h with
  | zero => simp only [run]
  | succ n ih =>
    simp only [run]
    cases s h with
    | inr => rfl
    | inl q => simpa only [agree q] using ih (h ++ [(q, g q)])

/-- Ask one specified question and then report its answer. -/
def once (q : Q) : Observer Q
  | [] => .inl q
  | (_, b) :: _ => .inr b

theorem once_read (f : Q → Bool) (q : Q) :
    run f (once q) 1 [] = ([(q, f q)], some (f q)) := rfl

/-- The complete observational equivalence includes every adaptive strategy. -/
theorem same_iff :
    (∀ (s : Observer Q) n, run f s n [] = run g s n []) ↔
      ∀ q, f q = g q := by
  constructor
  · intro h q
    have h' := congrArg Prod.snd (h (once q) 1)
    exact Option.some.inj h'
  · exact fun agree s n => same_run agree s n []

/-- A successful procedure returns opposite, definite decisions. -/
def Resolves (f g : Q → Bool) : Prop :=
  ∃ (s : Observer Q) (n : Nat) (b : Bool),
    (run f s n []).2 = some b ∧ (run g s n []).2 = some (!b)

theorem resolves_iff :
    Resolves f g ↔ ∃ q, f q ≠ g q := by
  constructor
  · rintro ⟨s,n,b,u,v⟩
    apply Classical.byContradiction
    intro bad
    have e : ∀ q, f q = g q := by
      intro q
      apply Classical.byContradiction
      intro ne
      exact bad ⟨q,ne⟩
    rw [same_run e, v] at u
    cases b <;> contradiction
  · rintro ⟨q,h⟩
    refine ⟨once q,1,f q,rfl,?_⟩
    change some (g q) = some (!f q)
    cases a : f q <;> cases b : g q <;> simp_all

end R2D216
