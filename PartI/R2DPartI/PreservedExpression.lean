import R2DPartI.CountedChanges
import R2DPartI.EnclosingCover

/-!
# When preserving a counted comparison gives the occupancy law

The parent relation admits mixed patterns with k minority places in
[1,m]. It defines the admissible one-place comparisons. R indexes the
configurations proposed as different expressions of ONE finer identity.
A comparison may leave this finer identity while remaining inside the
parent. Counts of those comparisons must refer to the same parent for
every r. No extension multiplicities are estimated from actual frequency.

X and Y are independently specified families of admitted extensions of
the minority and majority classes. A configuration selects extensions
that express its simultaneous occupied places. No individual place is
carried through a history. The record of possibilities and its restriction
enter through EnclosingCover.Data.
-/

set_option autoImplicit false
noncomputable section
namespace R2D.PartI.PreservedExpression
open CountedChanges EnclosingCover Realization

variable {R X Y : Type} [Fintype X] [Fintype Y] {N m : ℕ}

structure Comparison (R X Y : Type) [Fintype X] [Fintype Y] (N m : ℕ) where
  p : R → Pattern N
  f : R → X → Bool
  g : R → Y → Bool
  strict : 2*m < N
  permitted : ∀ r, 1 ≤ minority (p r) ∧ minority (p r) ≤ m
  expressed : ∀ r, occupied f r = minority (p r)
  total : ∀ r, occupied f r + occupied g r = N

variable (a : Comparison R X Y N m)

def Preserves := ∀ r s, ∀ d, 1 ≤ d → d ≤ m/2 →
  continuations m d (a.p r) = continuations m d (a.p s)

theorem identifiable : Preserves a ↔ Stable a.f ∧ Stable a.g := by
  have h (r s : R) := iff_equal (a.p r) (a.p s) a.strict (a.permitted r) (a.permitted s)
  constructor
  · intro equal
    have e (r s : R) : occupied a.f r = occupied a.f s := by
      rw [a.expressed, a.expressed, (h r s).mp (equal r s)]
    exact ⟨e, fun r s => by have := a.total r; have := a.total s; have := e r s; omega⟩
  · intro st r s
    apply (h r s).mpr
    rw [← a.expressed, ← a.expressed, st.1 r s]

theorem positive (r : R) : 0 < occupied a.f r ∧ 0 < occupied a.g r := by
  have := a.permitted r
  have := a.strict
  have := a.total r
  have := a.expressed r
  omega

variable (i : Data X) (k : Data Y)

def Law (r : R) := BiasedOccupancy
  (Real.log ((occupied a.g r : ℝ) / occupied a.f r))
  (Real.log ((k.ν : ℝ) / i.ν)) (bias i k)

/-- This direction assumes P2 on the entire family. -/
theorem from_law (h : ∀ r, Law a i k r) : Preserves a := by
  apply (identifiable a).mpr
  suffices same : ∀ r s, occupied a.f r = occupied a.f s by
    exact ⟨same, fun r s => by have := a.total r; have := a.total s; have := same r s; omega⟩
  intro r s
  have pf (t : R) : (0 : ℝ) < occupied a.f t := Nat.cast_pos.mpr (positive a t).1
  have pg (t : R) : (0 : ℝ) < occupied a.g t := Nat.cast_pos.mpr (positive a t).2
  have e := Real.log_injOn_pos (div_pos (pg r) (pf r)) (div_pos (pg s) (pf s))
    ((show _ = _ from h r).trans (show _ = _ from h s).symm)
  have q := (div_eq_div_iff (pf r).ne' (pf s).ne').mp e
  have total (t : R) : (occupied a.f t : ℝ) + occupied a.g t = N := by exact_mod_cast a.total t
  have pn : (0 : ℝ) < N := Nat.cast_pos.mpr (by have := a.strict; omega)
  apply Nat.cast_injective (R := ℝ)
  apply mul_left_cancel₀ pn.ne'
  calc
    _ = ((occupied a.f s : ℝ) + occupied a.g s) * occupied a.f r := by rw [total]
    _ = ((occupied a.f r : ℝ) + occupied a.g r) * occupied a.f s := by
      rw [add_mul, add_mul, q, mul_comm (occupied a.f s : ℝ)]
    _ = _ := by rw [total]

variable [Fintype R] [Nonempty X] [Nonempty Y]

/-- A sufficient condition checked before selecting an actual configuration. -/
theorem derive (same : Preserves a) {n : ℕ} (f : Regular a.f n) (g : Regular a.g n)
    (hn : 0 < n) (p1 : (k.ν : ℝ) / i.ν = (k.W : ℝ) / i.W) (r : R) :
    Law a i k r := by
  obtain ⟨u,v⟩ := (identifiable a).mp same
  exact from_regular i k u v f g hn p1 r

/-- Necessary and sufficient within this finite configuration model.
The common mean is weaker than equal incidence of each extension. -/
theorem characterization [Nonempty R] (p1 : (k.ν : ℝ) / i.ν = (k.W : ℝ) / i.W) :
    (∀ r, Law a i k r) ↔ Preserves a ∧ mean a.f = mean a.g := by
  have one (same : Preserves a) (r : R) : Law a i k r ↔ mean a.f = mean a.g := by
    obtain ⟨u,v⟩ := (identifiable a).mp same
    exact (p2_iff i k u v r (positive a r).1 (positive a r).2 p1).trans eq_comm
  constructor
  · intro h
    obtain ⟨r⟩ := ‹Nonempty R›
    have same := from_law a i k h
    exact ⟨same, (one same r).mp (h r)⟩
  · rintro ⟨same,avg⟩ r
    exact (one same r).mpr avg

end R2D.PartI.PreservedExpression
