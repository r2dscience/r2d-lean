import R2DPartI.Realization

/-!
# Finite tests of the two realization postulates

The examples check arithmetic on explicit finite records. No sampling
assumption or path of an individually identified microstate is used.
-/

set_option autoImplicit false
noncomputable section
namespace R2D.PartI.RealizationExamples
open Realization

/-! ## Addendum 171 §171.3

The enumeration and the origin symmetry are inputs from the addendum.
Fix a nonzero q. Compare visits to q with visits to 0, counting each
(passage, visited pattern) once before the terminal return.
-/

def visits (hit miss : ℕ) : ℕ × ℕ :=
  (4032 * hit + 288 * miss, 4032 * hit)

theorem same_size : visits 2 2 = (8640, 8064) ∧ visits 1 16 = (8640, 4032) := by
  decide

theorem shift_persistent (n : ℕ) (hn : 0 < n) :
    ((visits (2*n) (2*n)).2 : ℝ) / (visits (2*n) (2*n)).1 = 14 / 15 ∧
    ((visits n (16*n)).2 : ℝ) / (visits n (16*n)).1 = 7 / 15 := by
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold visits
  push_cast
  constructor <;> apply (div_eq_div_iff (by positivity) (by norm_num)).mpr <;> ring

theorem log_gap : |Real.log (7 / 15) - Real.log (14 / 15)| = Real.log 2 := by
  rw [abs_sub_comm, ← Real.log_div (by norm_num) (by norm_num)]
  norm_num
  exact (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le

/-- At each origin, m passages miss q out of N. Over 15 origins each
passage misses q once. These two hypotheses imply 14 hits per 15. -/
theorem origin_balance (N m : ℕ) (totalMiss : 15 * m = N) :
    15 * (N - m) = 14 * N := by omega

/-! ## One record with two readings

Each row counts a configuration with three compatible extensions.
One extension projects to i and two project to k. There is one
native possibility in each class and zero productive retention.
Every combination of two twelve-entry configurations is permitted.
The entire pair counts occurrences. Its marked second configuration
supplies the occupancy. This is an illustrative admissible reading,
not a proposed rule for all physical systems.
-/

structure Row where
  i : ℕ
  ka : ℕ
  kb : ℕ
deriving DecidableEq

def Row.k (r : Row) : ℕ := r.ka + r.kb

def Row.full (r : Row) : Bool :=
  r.i > 0 && r.ka > 0 && r.kb > 0 && r.i + r.k == 12

structure Record where
  other : Row
  marked : Row

def Record.totals (r : Record) : Row :=
  ⟨r.other.i + r.marked.i, r.other.ka + r.marked.ka, r.other.kb + r.marked.kb⟩

def Row.change (r : Row) : ℝ := Real.log ((r.k : ℝ) / r.i)

def P1 (r : Record) (ε : ℝ) : Prop := Proportional r.totals.change 0 ε

def P2 (r : Record) : Prop :=
  BiasedOccupancy r.marked.change r.totals.change (asymmetry (Real.log 2) 0)

def A : Record := ⟨⟨8,2,2⟩, ⟨4,4,4⟩⟩
def B : Record := ⟨⟨6,3,3⟩, ⟨6,3,3⟩⟩
def C : Record := ⟨⟨10,1,1⟩, ⟨6,3,3⟩⟩

theorem full_coverage :
    A.other.full ∧ A.marked.full ∧ B.other.full ∧ B.marked.full ∧
    C.other.full ∧ C.marked.full := by decide

theorem totals : A.totals = B.totals ∧ B.totals = ⟨12,6,6⟩ ∧
    C.totals = ⟨16,4,4⟩ := by decide

theorem both : P1 A 0 ∧ P2 A := by
  norm_num [A, Record.totals, P1, Proportional, P2, BiasedOccupancy,
    asymmetry, Row.change, Row.k, Real.log_one]

theorem occurrence_without_occupancy : P1 B 0 ∧ ¬ P2 B := by
  have h := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  norm_num [B, Record.totals, P1, Proportional, P2, BiasedOccupancy,
    asymmetry, Row.change, Row.k, Real.log_one]
  exact h.ne

theorem occupancy_without_occurrence {ε : ℝ} (h : ε < Real.log 2) :
    P2 C ∧ ¬ P1 C ε := by
  have ht := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  norm_num [C, Record.totals, P1, Proportional, P2, BiasedOccupancy,
    asymmetry, Row.change, Row.k, Real.log_one, one_div, Real.log_inv]
  simpa [abs_of_pos ht] using h

end R2D.PartI.RealizationExamples
