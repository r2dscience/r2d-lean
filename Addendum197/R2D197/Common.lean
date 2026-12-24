import R2D197.Matching

/-! # The six common comparisons and a nonlinear receiving test -/

namespace R2D197.Matching

open Order

def settings : List (ℤ × ℤ) := [(1,0),(-1,0),(0,1),(0,-1),(-2,3),(2,-3)]

def table (q : Order) := settings.map fun t => counts 4 q t.1 t.2

theorem common_counts :
    table abc = [(30,32,34), (34,32,30), (30,32,34), (34,32,30),
                 (30,32,34), (34,32,30)] ∧
    table acb = [(30,32,34), (34,32,30), (30,34,32), (34,30,32),
                 (30,38,28), (34,26,36)] := by decide

def wins (q : Order) (i j : Triple → ℤ) :=
  ((table q).filter fun t => decide (i t < j t)).length

def frequencies (q : Order) : ℕ × ℕ × ℕ :=
  (wins q Prod.fst (·.2.1), wins q Prod.fst (·.2.2), wins q (·.2.1) (·.2.2))

theorem same_pair_counts : frequencies abc = (3,3,3) ∧ frequencies acb = (3,3,3) := by
  decide

theorem neutral (M : ℤ) (q : Order) :
    counts M q 0 0 = (8*M,8*M,8*M) := by
  cases q <;> simp [counts, marks, count] <;> ring_nf <;> trivial

def probe : Order → ℤ × ℤ
  | abc => (1,0)
  | cba => (-1,0)
  | acb => (0,1)
  | bca => (0,-1)
  | cab => (-2,3)
  | bac => (2,-3)

theorem probe_works (M : ℤ) (h : 4 ≤ M) (r : Order) :
    let (u,v) := probe r
    (u,v) ∈ settings ∧ valid M u v ∧
      (strict abc (counts M abc u v) ∨ strict cba (counts M abc u v)) ∧
       strict r (counts M acb u v) := by
  cases r <;> simp only [probe, reduce_counts] <;> simp [settings, valid, strict, L, marks] <;> omega

/-- At baseline three or lower a CAB reading of the second matching
forces a complete tie in the first matching. -/
theorem forced_tie (M u v : ℤ) (h : M ≤ 3) (hv : valid M u v)
    (hord : strict cab (counts M acb u v)) : u + v = 0 := by
  rw [reduce_counts] at hord
  simp [strict, L, marks] at hord
  unfold valid at hv
  omega

/-- All six strict orders of II, each read alongside a strict order of I. -/
def joint (M : ℤ) : Prop :=
  ∀ r : Order, ∃ u v, valid M u v ∧
    (strict abc (counts M abc u v) ∨ strict cba (counts M abc u v)) ∧
    strict r (counts M acb u v)

theorem joint_iff (M : ℤ) : joint M ↔ 4 ≤ M := by
  constructor
  · intro h
    obtain ⟨u,v,hv,ht,hr⟩ := h cab
    by_contra hM
    have h0 := forced_tie M u v (by omega) hv hr
    simp only [reduce_counts] at ht
    simp [strict, L, marks] at ht
    omega
  · intro h r
    have hp := probe_works M h r
    cases e : probe r with
    | mk u v =>
      rw [e] at hp
      exact ⟨u,v,hp.2⟩

/-- Ordered pairs from the same class, plus singled-out first-class ways. -/
def nonlinear (x : ℕ × ℕ × ℕ × ℕ) :=
  let (a,b,c,d) := x
  a*a+b*b+c*c+d*d+a

theorem nonlinear_reversal :
    nonlinear (1,3,1,3) = 21 ∧ nonlinear (2,2,2,2) = 18 ∧ nonlinear (3,1,3,1) = 23 ∧
    nonlinear (2,2,2,2) < nonlinear (1,3,1,3) ∧
    nonlinear (1+2,3,1,3) = 31 ∧ nonlinear (2+2,2,2,2) = 32 ∧
    nonlinear (1+2,3,1,3) < nonlinear (2+2,2,2,2) := by decide

end R2D197.Matching
