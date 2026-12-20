import R2DPartI.Realization
import R2DPartI.Compatibility

/-!
# What would make occupancy follow from occurrence?

All differences compare the same oriented pair i → k in the stated
domains. Logs of physical counts are used only for positive counts.
dU denotes the log ratio of enclosing possibilities after any separately
specified constraint. tU denotes the log ratio of actual occurrences in
that enclosing classification. A projection to the occupied configuration
and a count interpretation of retention are explicit hypotheses.
-/

set_option autoImplicit false
noncomputable section
namespace R2D.PartI.Adjacent
open Realization
open scoped Classical

variable {dG dτ dS dP dR dU tU ε δ : ℝ}

/-- If the occupied configuration reads the enclosing occurrences and
the effective enclosing ratio incorporates retention once, the error
in P2 is precisely the difference of the two signed errors in P1. -/
theorem gap (project : dG = tU) (count : dU = dS + dP - dR) :
    dG - (dτ + asymmetry dP dR) = (tU - dU) - (dτ - dS) := by
  rw [project, count, asymmetry]
  ring

/-- Exact P2 requires agreement of the signed discrepancies.
Neither discrepancy has to vanish. -/
theorem exact_iff (project : dG = tU) (count : dU = dS + dP - dR) :
    BiasedOccupancy dG dτ (asymmetry dP dR) ↔ tU - dU = dτ - dS := by
  unfold BiasedOccupancy
  rw [← sub_eq_zero, gap project count, sub_eq_zero]

/-- Two P1 bounds give a P2 bound. No independence premise is used. -/
theorem approx_of_two (project : dG = tU) (count : dU = dS + dP - dR)
    (lower : Proportional dτ dS ε) (upper : Proportional tU dU δ) :
    |dG - (dτ + asymmetry dP dR)| ≤ δ + ε := by
  rw [gap project count]
  exact (abs_sub _ _).trans (add_le_add upper lower)

theorem exact_of_two (project : dG = tU) (count : dU = dS + dP - dR)
    (lower : Proportional dτ dS 0) (upper : Proportional tU dU 0) :
    BiasedOccupancy dG dτ (asymmetry dP dR) := by
  apply (exact_iff project count).mpr
  exact (abs_nonpos_iff.mp upper).trans (abs_nonpos_iff.mp lower).symm

/-- One sufficient *structural* condition for the projection premise.
An occupied local slot of each class corresponds bijectively to a
realized enclosing event of that class. The two domains remain distinct.
No bijection between local and enclosing microstates is required. -/
theorem projection {Slot Event M : Type} [Fintype Slot] [Fintype Event]
    (c : Slot → M) (t : Event → M) (i k : M)
    (ei : {s // c s = i} ≃ {u // t u = i})
    (ek : {s // c s = k} ≃ {u // t u = k}) :
    Real.log ((fiberCount c k : ℝ) / fiberCount c i) =
    Real.log ((fiberCount t k : ℝ) / fiberCount t i) := by
  unfold fiberCount
  rw [Fintype.card_congr ek, Fintype.card_congr ei]

/-- With zero productive retention, the count premise follows immediately
from Theorem 7 on the original compatible enclosing fibers. -/
theorem no_retention {X M U : Type} [Fintype X] [Fintype U]
    (B : Boundary X M) (D : M → U → Prop) (i k : M)
    (hi : 0 < B.W i) (hk : 0 < B.W k)
    (ei : 0 < Compatibility.conditional D i) (ek : 0 < Compatibility.conditional D k) :
    Real.log ((Compatibility.conditional D k : ℝ) / Compatibility.conditional D i) =
      (Real.log (B.W k) - Real.log (B.W i)) +
      (Compatibility.possibility D B k - Compatibility.possibility D B i) - 0 := by
  rw [sub_zero, Compatibility.direction D B i k hi hk ei ek]

/-- In a model where a distinct productive constraint changes the enclosing
ratio from q to q', its identification with retention must be justified
independently. This lemma just converts that hypothesis into log units. -/
theorem with_retention {q q' : ℝ} (hq : 0 < q)
    (direction : Real.log q = dS + dP) (filtering : q' = q * Real.exp (-dR)) :
    Real.log q' = dS + dP - dR := by
  rw [filtering, Real.log_mul hq.ne' (Real.exp_pos _).ne', Real.log_exp, direction,
    sub_eq_add_neg]

end R2D.PartI.Adjacent
