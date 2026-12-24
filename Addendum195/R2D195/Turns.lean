import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Winding from continuous real lifts

The three real coordinates are radius, angular position in turns, and record
phase in turns. Zero radius collapses the angular coordinate. Radius one
gives the common boundary. Only local total phases need real lifts.
-/

namespace R2D195

/-- Two readings in turns differ by an integral number of revolutions. -/
def Integral (v : ℝ) : Prop := ∃ n : ℤ, v = (n : ℝ)

/-- A continuous integer-valued discrepancy is constant on a connected domain. -/
theorem integral_constant {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (f : X → ℝ) (cf : Continuous f) (hf : ∀ x, Integral (f x)) (x y : X) :
    f x = f y := by
  unfold Integral at hf
  choose g hg using hf
  have cg : Continuous g := by
    apply Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.mpr
    have he : Int.cast ∘ g = f := funext fun t => (hg t).symm
    rwa [he]
  rw [hg x, hg y]
  exact congrArg (fun n : ℤ => (n : ℝ)) (PreconnectedSpace.constant inferInstance cg)

/-- A disk chart has zero angular increment. Its central circle has collapsed. -/
theorem angular_increment (A : ℝ × ℝ × ℝ → ℝ) (ca : Continuous A)
    (pa : ∀ t d x : ℝ, Integral (A (t,d+1,x) - A (t,d,x)))
    (za : ∀ d : ℝ, Integral (A (0,d,0) - A (0,0,0))) (t d x : ℝ) :
    A (t,d+1,x) = A (t,d,x) := by
  have hc := integral_constant (fun d : ℝ => A (0,d,0) - A (0,0,0))
    (by fun_prop) za 1 0
  have hp := integral_constant
    (fun p : ℝ × ℝ × ℝ => A (p.1,p.2.1+1,p.2.2) - A p)
    (by fun_prop) (fun p => pa p.1 p.2.1 p.2.2) (t,d,x) (0,0,0)
  simp only [zero_add, sub_self] at hc hp
  exact sub_eq_zero.mp (hp.trans hc)

/-- One fiber increment controls all integral shifts, in either orientation. -/
theorem integral_shift (f : ℝ → ℝ) (v : ℝ) (h : ∀ x, f (x+1) - f x = v) (k : ℤ) :
    f (k : ℝ) - f 0 = (k : ℝ) * v := by
  induction k using Int.induction_on with
  | hz => simp
  | hp n ih =>
    rw [Int.cast_add, Int.cast_one]
    linarith only [ih, h (n : ℤ)]
  | hn n ih =>
    rw [Int.cast_sub, Int.cast_one]
    have step := h (((-(n : ℤ)) : ℝ) - 1)
    rw [sub_add_cancel] at step
    simp only [Int.cast_neg] at ih ⊢
    linarith only [ih, step]

/-- On the equator the transition for the total of all marks adds r signed turns.
A k-turn record therefore has a fiber degree m satisfying k*m = r. -/
theorem degree_obstruction (k : ℤ) (r : ℤ) (A B : ℝ × ℝ × ℝ → ℝ)
    (ca : Continuous A) (cb : Continuous B)
    (pa : ∀ t d x : ℝ, Integral (A (t,d+1,x) - A (t,d,x)))
    (pb : ∀ t d x : ℝ, Integral (B (t,d+1,x) - B (t,d,x)))
    (qb : ∀ t d x : ℝ, Integral (B (t,d,x+1) - B (t,d,x)))
    (za : ∀ d : ℝ, Integral (A (0,d,0) - A (0,0,0)))
    (zb : ∀ d : ℝ, Integral (B (0,d,0) - B (0,0,0)))
    (gl : ∀ d : ℝ, Integral (B (1,d,(k:ℝ)*d) - A (1,d,0) - (r:ℝ)*d)) :
    ∃ m : ℤ, k*m = r := by
  obtain ⟨m,hm⟩ := qb 1 0 0
  refine ⟨m, ?_⟩
  have inc (x : ℝ) : B (1,0,x+1) - B (1,0,x) = (m:ℝ) :=
    (integral_constant (fun x : ℝ => B (1,0,x+1) - B (1,0,x))
      (by fun_prop) (qb 1 0) x 0).trans hm
  have shift := integral_shift (fun x : ℝ => B (1,0,x)) m inc k
  have eq := integral_constant
    (fun d : ℝ => B (1,d,(k:ℝ)*d) - A (1,d,0) - (r:ℝ)*d)
    (by fun_prop) gl 1 0
  have angA := angular_increment A ca pa za 1 0 0
  have angB := angular_increment B cb pb zb 1 0 (k:ℝ)
  simp only [zero_add, mul_one, mul_zero, sub_zero] at angA angB eq
  rw [angA, angB] at eq
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_mul]
  linarith only [shift, eq]

end R2D195
