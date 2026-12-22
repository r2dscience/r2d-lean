import R2DProofs.CountedContext
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv

/-!
# Subordinate intervals under a cyclic two-site comparison

The enclosing rule admits every binary ring with equally many marked
and unmarked sites. The receiver can count each ordered pair of values
at every cyclic lag, pooling the origins. This specifies its read before
we ask about the largest step from one marked site to the next.
The ring describes an incidence pattern. No intermediate orbit is assumed.
-/
set_option autoImplicit false
namespace R2D.Proofs.PairIntervals
open R2D.PartI.Carry

variable {n : ℕ}

def count (x : Fin n → Bool) (a : Bool) : ℕ :=
  ∑ i, if x i = a then 1 else 0

def pairs (x : Fin n → Bool) (k : Fin n) (a b : Bool) : ℕ :=
  ∑ i, if x i = a ∧ x (i+k) = b then 1 else 0

def swap (x : Fin n → Bool) (i : Fin n) := !(x i)

def balanced (x : Fin n → Bool) := count x false = count x true

theorem row (x : Fin n → Bool) (k : Fin n) (a : Bool) :
    pairs x k a false + pairs x k a true = count x a := by
  unfold pairs count
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases a <;> cases h : x i <;> cases g : x (i+k) <;> simp [h,g]

theorem column [NeZero n] (x : Fin n → Bool) (k : Fin n) (b : Bool) :
    pairs x k false b + pairs x k true b = count x b := by
  unfold pairs count
  rw [← Finset.sum_add_distrib]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight k) (fun i => if x i = b then (1 : ℕ) else 0))
  apply Finset.sum_congr rfl
  intro i _
  change _ = if x (i+k) = b then 1 else 0
  cases b <;> cases h : x i <;> cases g : x (i+k) <;> simp [h,g]

theorem swap_admitted (x : Fin n → Bool) (h : balanced x) : balanced (swap x) := by
  have flip (a : Bool) : count (swap x) a = count x (!a) := by
    unfold count swap
    apply Finset.sum_congr rfl
    intro i _
    cases a <;> cases x i <;> decide
  rw [balanced, flip, flip]
  exact h.symm

theorem swap_pairs (x : Fin n → Bool) (k : Fin n) (a b : Bool) :
    pairs (swap x) k a b = pairs x k (!a) (!b) := by
  unfold pairs swap
  apply Finset.sum_congr rfl
  intro i _
  cases a <;> cases b <;> cases x i <;> cases x (i+k) <;> decide

/-- Even a single complete lag table is invariant under complement
precisely at equal marked and unmarked count. -/
theorem at_lag [NeZero n] (x : Fin n → Bool) (k : Fin n) :
    pairs x k = pairs (swap x) k ↔ balanced x := by
  have r := row x k false
  have s := row x k true
  have c := column x k false
  unfold balanced
  constructor
  · intro e
    have h := congrFun (congrFun e false) false
    rw [swap_pairs] at h
    change pairs x k false false = pairs x k true true at h
    omega
  · intro h
    funext a b
    rw [swap_pairs]
    cases a <;> cases b <;> simp only [Bool.not_false, Bool.not_true] <;> omega

theorem all_lags [NeZero n] (x : Fin n → Bool) :
    pairs x = pairs (swap x) ↔ balanced x := by
  exact ⟨fun e => (at_lag x 0).mp (congrFun e 0),
    fun h => funext fun k => (at_lag x k).mpr h⟩

/-- False selects the marks at 0, 1, 2, 5. True selects their complement. -/
def marks (q : Bool) (i : Fin 8) : Bool :=
  (i.val < 3 || i.val == 5) != q

def table (q : Bool) : Fin 8 → Bool → Bool → ℕ := pairs (marks q)

theorem counts : ∀ q : Bool, count (marks q) false = 4 ∧ count (marks q) true = 4 := by
  decide

theorem table_same : table false = table true := by
  have h : marks true = swap (marks false) := funext (by decide)
  unfold table
  rw [h, all_lags]
  exact (counts false).1.trans (counts false).2.symm

/-- Among shifts represented modulo eight, only zero restores all sites. -/
theorem period_eight : ∀ (q : Bool) (k : Fin 8),
    (∀ i, marks q (i+k) = marks q i) ↔ k = 0 := by
  decide

/-- A positive step, at most one circuit, whose endpoints are marked
and whose strict interior contains no mark. -/
def intermark (q : Bool) (i : Fin 8) (d : ℕ) : Bool :=
  marks q i && marks q (i + (d : Fin 8)) &&
    decide (∀ j : Fin 8, 0 < j.val → j.val < d → marks q (i+j) = false)

def gap (q : Bool) : ℕ :=
  Finset.univ.sup fun i : Fin 8 =>
    Finset.univ.sup fun j : Fin 8 =>
      if intermark q i (j.val + 1) then j.val + 1 else 0

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem gap_false : gap false = 3 := by decide

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem gap_true : gap true = 4 := by decide

theorem missing_gap : ¬ Determines table gap := by
  intro h
  have e := (determines_iff _ _).mp h false true table_same
  rw [gap_false, gap_true] at e
  contradiction

/-- The permitted comparison changes if three consecutive sites are
read together at a common origin. -/
def triple (q : Bool) : ℕ :=
  ∑ i : Fin 8, if marks q i && marks q (i+1) && marks q (i+2) then 1 else 0

theorem triple_counts : triple false = 1 ∧ triple true = 0 := by decide

theorem triple_ne : triple false ≠ triple true := by decide

end R2D.Proofs.PairIntervals
