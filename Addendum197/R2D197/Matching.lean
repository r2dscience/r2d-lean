import Mathlib.Tactic.Ring

/-!
# Which marks are assigned to the same occurrence?

The names a,b,c are fixed by the first list in increasing order.
An order names the labels from the least value to the greatest. It can
specify the second list or the proposed result of the comparison.
-/

namespace R2D197.Matching

inductive Order where
  | abc | acb | bac | bca | cab | cba
  deriving DecidableEq, Repr

open Order

abbrev Triple := ℤ × ℤ × ℤ

/-- The centered second marks at A, B and C, respectively. -/
def marks : Order → Triple
  | abc => (-1,0,1)
  | acb => (-1,1,0)
  | bac => (0,-1,1)
  | bca => (1,-1,0)
  | cab => (0,1,-1)
  | cba => (1,0,-1)

def strict (r : Order) (x : Triple) : Prop :=
  let (a,b,c) := x
  match r with
  | abc => a < b ∧ b < c
  | acb => a < c ∧ c < b
  | bac => b < a ∧ a < c
  | bca => b < c ∧ c < a
  | cab => c < a ∧ a < b
  | cba => c < b ∧ b < a

instance (r : Order) (x : Triple) : Decidable (strict r x) := by
  cases r <;> unfold strict <;> dsimp <;> infer_instance

/-- A strict list determines its matching when its reference is retained. -/
theorem marks_recognize (q r : Order) : strict r (marks q) ↔ r = q := by
  cases q <;> cases r <;> decide

/-- All four class multiplicities are positive. -/
def valid (M u v : ℤ) : Prop :=
  0 < M+u ∧ 0 < M-u ∧ 0 < M+v ∧ 0 < M-v

def count (M u v p q : ℤ) :=
  (M+u)*p + (M-u)*(4-p) + (M+v)*q + (M-v)*(4-q)

theorem total_weights (M u v : ℤ) : (M+u)+(M-u)+(M+v)+(M-v) = 4*M := by
  omega

/-- Arbitrary size K of the complementary pairs. -/
theorem expansion (K M u v p q : ℤ) :
    (M+u)*p + (M-u)*(K-p) + (M+v)*q + (M-v)*(K-q) =
    2*K*M - K*(u+v) + 2*(u*p+v*q) := by ring

theorem centered_count (M u v p q : ℤ) :
    count M u v (2+p) (2+q) = 8*M + 2*(u*p+v*q) := by
  unfold count
  ring

def L (q : Order) (u v : ℤ) : Triple :=
  let (a,b,c) := marks q
  (-u + v*a, v*b, u + v*c)

def counts (M : ℤ) (q : Order) (u v : ℤ) : Triple :=
  let (a,b,c) := marks q
  (count M u v 1 (2+a), count M u v 2 (2+b), count M u v 3 (2+c))

theorem reduce_counts (M : ℤ) (q r : Order) (u v : ℤ) :
    strict r (counts M q u v) ↔ strict r (L q u v) := by
  obtain ⟨a,b,c,h⟩ : ∃ a b c, marks q = (a,b,c) := ⟨_,_,_,rfl⟩
  simp only [counts,L,h]
  change strict r (count M u v (2 + (-1)) (2+a), count M u v (2+0) (2+b),
    count M u v (2+1) (2+c)) ↔ _
  rw [centered_count, centered_count, centered_count]
  cases r <;> simp [strict]

def shared (q : Order) : Prop := (marks q).2.1 = 0

def permitted (M : ℤ) (q r : Order) : Prop :=
  ∃ u v : ℤ, valid M u v ∧ strict r (counts M q u v)

/-- Use the requested centered marks to choose two contrasts of size at most one. -/
def witness (q r : Order) : ℤ × ℤ :=
  let (a,b,c) := marks r
  match q with
  | abc | cba => (c,0)
  | acb => (c,b)
  | bca => (c,-b)
  | bac => (-a,-b)
  | cab => (-a,b)

theorem small_witness (q r : Order) (h : shared q → shared r) :
    let (u,v) := witness q r
    valid 2 u v ∧ L q u v = marks r := by
  cases q <;> cases r <;> simp [shared, marks, witness, L, valid] at h ⊢

/-- Exact classification, including the least positive integer baseline. -/
theorem permitted_iff (M : ℤ) (q r : Order) :
    permitted M q r ↔ 2 ≤ M ∧ (shared q → shared r) := by
  constructor
  · rintro ⟨u,v,h,k⟩
    rw [reduce_counts] at k
    unfold valid at h
    constructor
    · by_contra hM
      have hu : u = 0 := by omega
      have hv : v = 0 := by omega
      cases r <;> simp [hu,hv,strict,L] at k
    · cases q <;> cases r <;> simp [strict, L, shared, marks] at k ⊢ <;> omega
  · rintro ⟨bound,h⟩
    have hw := small_witness q r h
    obtain ⟨u,v,eq⟩ : ∃ u v, witness q r = (u,v) := ⟨_,_, rfl⟩
    rw [eq] at hw
    have h2 : valid 2 u v := hw.1
    refine ⟨u,v, by unfold valid at *; omega, ?_⟩
    rw [reduce_counts, hw.2]
    exact (marks_recognize r r).mpr rfl

def orders : List Order := [abc,acb,bac,bca,cab,cba]

theorem inventory : orders.Nodup ∧ ∀ r : Order, r ∈ orders := by
  constructor
  · decide
  · intro r
    cases r <;> decide

instance (q : Order) : Decidable (shared q) := by unfold shared; infer_instance

instance (M : ℤ) (q r : Order) : Decidable (permitted M q r) :=
  decidable_of_iff _ (permitted_iff M q r).symm

def support (M : ℤ) (q : Order) := orders.filter fun r => decide (permitted M q r)

theorem support_iff (M : ℤ) (q r : Order) :
    r ∈ support M q ↔ permitted M q r := by
  simp [support, inventory.2 r]

theorem two_or_six (M : ℤ) (h : 2 ≤ M) (q : Order) :
    (support M q).length = if shared q then 2 else 6 := by
  cases q <;> simp [support, orders, permitted_iff, h, shared, marks]

theorem same_support (M : ℤ) (h : 2 ≤ M) (q q' : Order) :
    support M q = support M q' ↔ (shared q ↔ shared q') := by
  constructor
  · intro e
    have t := congrArg List.length e
    rw [two_or_six M h, two_or_six M h] at t
    split_ifs at t <;> simp_all
  · intro e
    simp only [support, permitted_iff, e]

theorem second_alone (M : ℤ) (q r : Order) :
    strict r (counts M q 0 1) ↔ r = q := by
  rw [reduce_counts]
  simpa [L] using marks_recognize q r

end R2D197.Matching
