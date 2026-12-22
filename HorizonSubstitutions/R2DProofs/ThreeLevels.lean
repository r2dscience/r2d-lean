import R2DProofs.OuterComparison
import R2DProofs.PairIntervals
import R2DProofs.CutInvariant
import R2DProofs.ResponseProbe
import Mathlib.Tactic.Positivity

/-!
# Two substitutions in a common three-level count domain

One specified peer per edge. Each middle closure has one selected
transition in the lower comparison. The common count of those transitions
and middle closures is 12n. For n ≥ 2 each encloses n subordinate closures.
The upper group sizes and the subordinate interval calibration are
choices of the model. We keep both branch indices until an enclosing
rule actually pairs them. This file verifies the adjacent count laws,
not that any external system realizes this count menu.
-/
set_option autoImplicit false
noncomputable section
namespace R2D.Proofs.ThreeLevels
open R2D.PartI R2D.Proofs.PairIntervals R2D.Proofs.CutInvariant
open R2D.Proofs.OuterComparison R2D.Proofs.ResponseProbe Filter

def cuts (n : ℕ) (g : Bool) : List ℕ :=
  if g then [4*n,4*n,4*n] else [3*n,3*n,3*n,3*n]

def localCount (n : ℕ) := 12*n*n
def middle (n : ℕ) := 12*n
def outer (n : ℕ) (g : Bool) := (cuts n g).length

theorem cover (n : ℕ) (g : Bool) :
    (cuts n g).sum = middle n ∧ middle n * n = localCount n ∧
    outer n g * (gap g * n) = middle n ∧
    ∀ d ∈ cuts n g, d = gap g * n := by
  cases g <;> simp [outer, cuts, middle, localCount, gap_false, gap_true] <;> omega

theorem same_exterior {X : Type} {F : ℕ → X → X} (h : AllCuts F)
    (n : ℕ) (g g' : Bool) (x : X) :
    run F (cuts n g) x = run F (cuts n g') x :=
  h _ _ ((cover n g).1.trans (cover n g').1.symm) x

theorem flag {n : ℕ} (hn : 0 < n) (x : Bool) :
    run marker (cuts n false) x ≠ run marker (cuts n true) x := by
  cases x <;> simp [run, cuts, marker, hn.ne']

def innerRatio (n : ℕ) : ℝ := (middle n : ℝ) / localCount n
def outerRatio (n : ℕ) (g : Bool) : ℝ := (outer n g : ℝ) / middle n

/-- u is the fixed positive magnitude at both the middle and outer
levels. At the subordinate level one gap step has magnitude u. -/
def interval (u : ℝ) (q : Bool) : ℝ := u * (gap q : ℝ)
def constraint (n : ℕ) (g : Bool) : ℝ := (gap g : ℝ) * n

theorem gap_pos (q : Bool) : 0 < (gap q : ℝ) := by
  cases q <;> norm_num [gap_false,gap_true]

variable {n : ℕ} {u : ℝ}

theorem inner_eq (hn : 0 < n) : innerRatio n = (n:ℝ)⁻¹ := by
  simp only [innerRatio, middle, localCount, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

theorem outer_eq (hn : 0 < n) (g : Bool) : outerRatio n g = (constraint n g)⁻¹ := by
  have e := (cover n g).2.2.1
  have k : 0 < outer n g := by cases g <;> simp [outer,cuts]
  have gp := gap_pos g
  unfold outerRatio constraint
  rw [← e, Nat.cast_mul, Nat.cast_mul]
  field_simp

theorem split_Q (hu : 0 < u) :
    interval u false ≠ interval u true := by
  apply ne_of_lt
  exact mul_lt_mul_of_pos_left (by norm_num [gap_false,gap_true]) hu

theorem split_G (hn : 0 < n) : outerRatio n false ≠ outerRatio n true := by
  rw [outer_eq hn, outer_eq hn, Ne, inv_inj]
  simp only [constraint, gap_false, gap_true, Nat.cast_ofNat,
    mul_left_inj' (show (n:ℝ) ≠ 0 by positivity)]
  norm_num

/-- Both recurrence-weighted laws. Inner total constraint n and
closure asymmetry u. Outer total constraint gap(g)*n and closure
asymmetry u. Productive component 1 at both, independent of the
unmeasured outer background-associated coefficient. -/
theorem weighted (hn : 0 < n) (u : ℝ) (g : Bool) :
    u * localCount n = (n:ℝ) * u * middle n ∧
    u * middle n = constraint n g * u * outer n g ∧
    0 ≤ constraint n g - 1 := by
  constructor
  · simp only [localCount, middle, Nat.cast_mul, Nat.cast_ofNat]
    ring
  constructor
  · rw [← (cover n g).2.2.1, Nat.cast_mul, Nat.cast_mul, constraint]
    ring
  · have h : 1 ≤ gap g * n := Nat.mul_pos (by cases g <;> simp [gap_false,gap_true]) hn
    apply sub_nonneg.mpr
    unfold constraint
    exact_mod_cast h

/-- On an outward and opposite leg take the productive coefficient
to be one. Allow the branch's directional possibility to vary by
the same amount as retention. Each leg response, its occupancy
offset by occurrence, and the two closure sums then agree. -/
theorem two_legs (u τ : ℝ) (q : Bool) :
    let d := interval u q
    let a := u
    let p := d + a
    let p' := -d
    occupancy (τ+p) 1 d = τ+a ∧ occupancy (τ+p') 1 (-d) = τ ∧
    p+p' = a ∧ retention 1 d + retention 1 (-d) = 0 := by
  dsimp only [occupancy, retention]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

def totalRatio (u : ℝ) (n : ℕ) (q g : Bool) :=
  span u (interval u q) (innerRatio n) (outerRatio n g)

theorem total_eq (hn : 0 < n) (hu : 0 < u) (q g : Bool) :
    totalRatio u n q g = ((gap g : ℝ) / gap q) * (n:ℝ)^2 := by
  have gp := gap_pos g
  have qp := gap_pos q
  unfold totalRatio span interval
  rw [inner_eq hn,outer_eq hn,constraint]
  field_simp
  ring

theorem linked_iff (hn : 0 < n) (hu : 0 < u) (q g : Bool) :
    totalRatio u n q g = (n:ℝ)^2 ↔ q = g := by
  rw [total_eq hn hu]
  have step (z : ℝ) : z * (n:ℝ)^2 = (n:ℝ)^2 ↔ z = 1 := by
    conv_lhs => rhs; rw [← one_mul ((n:ℝ)^2)]
    exact mul_left_inj' (by positivity)
  rw [step]
  cases q <;> cases g <;> norm_num [gap_false,gap_true]

/-- Exact classification among the four candidate assignments. -/
theorem all_choices (hn : 0 < n) (hu : 0 < u) (q g q' g' : Bool) :
    totalRatio u n q g = totalRatio u n q' g' ↔
      (q = q' ∧ g = g') ∨ (q = g ∧ q' = g') := by
  rw [total_eq hn hu, total_eq hn hu,mul_left_inj' (show (n:ℝ)^2 ≠ 0 by positivity)]
  cases q <;> cases g <;> cases q' <;> cases g' <;> norm_num [gap_false,gap_true]

/-- The upper coefficient is selected by the frequency of the
enclosing completions if the other inputs of the directed law are given. -/
theorem directed_unique (hn : 0 < n) (hu : 0 < u) (g : Bool) (c : ℝ) :
    u = directed (c*u) (outerRatio n g) ↔ c = constraint n g := by
  have gp := gap_pos g
  rw [outer_eq hn,directed,constraint]
  field_simp
  rw [mul_comm c u, mul_right_inj' hu.ne', eq_comm]

end R2D.Proofs.ThreeLevels
