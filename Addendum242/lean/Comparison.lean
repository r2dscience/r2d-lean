/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Readability
import QuantumSpacingAndRecurrence

/-!
R²D Addendum 242. A comparison of gaps can preserve the directed rate
even when neither gap is a certified elementary step. We reuse the
complete-record decoder of Addendum 241. The second use of Tally stores
a pair of positive occupation differences rather than two cycle counts.
-/
namespace R2D.A242
open R2D.A241

section Comparison
variable {X Q : Type} {q : X → Q} {c d : X → Tally}

/-- An accessible ratio of gaps in the matched calibration equals the
product of the recurrence ratio and the ratio of step counts. -/
def combine (c d : Tally) : Tally :=
  ⟨c.N*d.N, c.L*d.L, Nat.mul_pos c.local_pos d.local_pos⟩

theorem determined_iff_constant (q : X → Q) (c : X → Tally) :
    ReadsRate q c ↔ ∀ x y, q x = q y → SameRate (c x) (c y) := by
  rw [rate_decoder_iff]
  constructor
  · intro h x y eq
    exact Classical.byContradiction fun ne => h ⟨x,y,eq,ne⟩
  · rintro con ⟨x,y,eq,ne⟩
    exact ne (con x y eq)

/-- Cancel a positive common ratio after clearing denominators. -/
theorem cancel_common {a b s t : Tally} (pos : 0 < a.N)
    (eq : SameRate (combine a s) (combine b t))
    (fixed : SameRate a b) : SameRate s t := by
  apply Nat.mul_left_cancel (Nat.mul_pos pos b.local_pos)
  change (a.N*s.N)*(b.L*t.L) = (b.N*t.N)*(a.L*s.L) at eq
  calc
    a.N*b.L*(s.N*t.L) = (a.N*s.N)*(b.L*t.L) := by ac_rfl
    _ = (b.N*t.N)*(a.L*s.L) := eq
    _ = b.N*a.L*(t.N*s.L) := by ac_rfl
    _ = a.N*b.L*(t.N*s.L) := by rw [show a.N*b.L = b.N*a.L from fixed]

theorem swap_factors (a b : Tally) : combine a b = combine b a := by
  simp only [combine,Nat.mul_comm a.N b.N,Nat.mul_comm a.L b.L]

theorem paired_equality {a b s t : Tally} (pa : 0 < a.N) (ps : 0 < s.N)
    (eq : SameRate (combine a s) (combine b t)) :
    SameRate a b ↔ SameRate s t := by
  refine ⟨cancel_common pa eq, ?_⟩
  rw [swap_factors a s, swap_factors b t] at eq
  exact cancel_common ps eq

/-- The exact relative-step criterion on arbitrary families of records.
The ratio of gaps need not be constant across different records. -/
theorem relative_steps_iff (cp : ∀ x, 0 < (c x).N)
    (dp : ∀ x, 0 < (d x).N)
    (gaps : ReadsRate q (fun x => combine (c x) (d x))) :
    ReadsRate q c ↔ ReadsRate q d := by
  rw [determined_iff_constant] at gaps ⊢
  rw [determined_iff_constant q d]
  constructor
  · intro h x y eq
    exact (paired_equality (cp x) (dp x) (gaps x y eq)).mp (h x y eq)
  · intro h x y eq
    exact (paired_equality (cp x) (dp x) (gaps x y eq)).mpr (h x y eq)

/-- Even a common unknown number of skipped steps can cancel. -/
theorem matched_skips (dp : ∀ x, 0 < (d x).N)
    (matched : ∀ x, (d x).N = (d x).L)
    (gaps : ReadsRate q (fun x => combine (c x) (d x))) : ReadsRate q c := by
  apply (determined_iff_constant _ _).mpr
  intro x y eq
  have e := (determined_iff_constant _ _).mp gaps x y eq
  rw [swap_factors (c x) (d x), swap_factors (c y) (d y)] at e
  apply cancel_common (dp x) e
  unfold SameRate
  rw [matched x, matched y, Nat.mul_comm]

theorem hidden_requires_hidden_steps (cp : ∀ x, 0 < (c x).N)
    (dp : ∀ x, 0 < (d x).N)
    (gaps : ReadsRate q (fun x => combine (c x) (d x)))
    (h : Hidden q c) : Hidden q d := by
  rw [hidden_iff_no_decoder] at h ⊢
  exact fun r => h ((relative_steps_iff cp dp gaps).mpr r)

/-- An arbitrary refinement of a sufficient record remains sufficient. -/
theorem refinement {Z : Type} (z : X → Z) (finer : ∀ x y, z x = z y → q x = q y)
    (reads : ReadsRate q c) : ReadsRate z c := by
  apply (determined_iff_constant _ _).mpr
  intro x y eq
  exact (determined_iff_constant _ _).mp reads x y (finer x y eq)
end Comparison

section TwoPassages
open R2D.QuantumSpacing
/-- Each branch can reach every final identity, as in §241.6.
Each has four local closures. The second branch visits the interior level. -/
abbrev History := Bool × Fin 4
def cycles (x : History) : Tally := ⟨if x.1 then 2 else 1,4,by decide⟩
def steps (x : History) : Tally := ⟨if x.1 then 1 else 2,1,by decide⟩
def exterior (x : History) := (1,4,4,x.2)
def energies (x : History) := trace (cycles x).N (steps x).N
def record (x : History) := (exterior x, energies x)

theorem all_marks_match (y : Fin 4) :
    record (false,y) = record (true,y) ∧
    ¬ SameRate (cycles (false,y)) (cycles (true,y)) := by
  constructor
  · exact congrArg (fun f => ((1,4,4,y),f)) (funext matching_repeated_tests.1)
  · change ¬ ((1:Nat)*4 = 2*4)
    decide

theorem whole_trace_hidden : Hidden record cycles :=
  ⟨(false,0),(true,0),all_marks_match 0⟩

theorem ratio_survives : ReadsRate record (fun x => combine (cycles x) (steps x)) := by
  apply (determined_iff_constant _ _).mpr
  rintro ⟨x,_⟩ ⟨y,_⟩ _
  cases x <;> cases y <;> rfl

theorem steps_hidden : Hidden record steps := by
  apply hidden_requires_hidden_steps _ _ ratio_survives whole_trace_hidden
  · rintro ⟨b,_⟩
    cases b <;> simp [cycles, steps]
  · rintro ⟨b,_⟩
    cases b <;> simp [cycles, steps]

/-- Reading one native occupation change separates the same two histories. -/
theorem elementary_mark_recovers :
    ReadsRate (fun x => (record x, level (cycles x).N 1)) cycles := by
  apply (determined_iff_constant _ _).mpr
  intro x y eq
  apply (same_local_iff (x := cycles x) (y := cycles y) rfl).mpr
  exact known_occupation (m := 1) (by decide) (congrArg Prod.snd eq)
end TwoPassages
end R2D.A242
