import R2DPartI.FiniteCuts
import R2DPartI.Inherited
import R2DPartI.Occupied

/-!
# One realized symmetry for two occurrence readings

X records the native alternatives supplied by the enclosing relation.
E records actual occurrence positions within one complete comparison.
We require symmetry of a projection of these positions. There is no law
of motion on native alternatives. Repeated counts are allowed.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace R2D.PartI.RealizedSymmetry

variable {E X M : Type}

/-- Relabeling alternatives can be lifted to actual occurrence positions.
Any further compatibility conditions on allowed relabelings must be
verified where this hypothesis is applied. -/
def Lifted (p : E → X) : Prop :=
  ∀ x y, ∃ (σ : Equiv.Perm E) (ρ : Equiv.Perm X),
    ρ x = y ∧ ∀ e, p (σ e) = ρ (p e)

variable [Fintype E] [Fintype X] {p : E → X}

theorem constant_fibers (h : Lifted p) : ∃ n : ℕ, ∀ x, fiberCount p x = n :=
  (Inherited.every_iff p).mp (Inherited.transitive_suffices p h)

open ReplacementBalance ReturnCriterion Convergence

/-- Check symmetry on complete admissible returns. Uniform approximate
P1 follows on all sufficiently resolved records, including open prefixes.
No symmetry on individual partial records is required. -/
theorem resolved {B Q : Type} [Fintype Q] [Fintype B]
    (r : X → M) (i k : M) (hi : 0 < fiberCount r i) (hk : 0 < fiberCount r k)
    (di dk : B → ℕ) (step : Q → B → Q → Prop)
    (returns : ∀ a bs, Admitted step a bs a →
      ∃ (n : ℕ) (f : Fin n → X), Lifted f ∧
        fiberCount (r ∘ f) i = total di bs ∧ fiberCount (r ∘ f) k = total dk bs) :
    UniformP1 (fiberCount r i) (fiberCount r k) di dk step := by
  apply (FiniteCuts.finite_iff _ _ di dk hi hk).mpr
  intro a bs ha
  obtain ⟨n,f,hf,ei,ek⟩ := returns a bs ha
  have e := Inherited.transitive_suffices f hf M r k i
  rw [ei, ek, mul_comm (total dk bs), mul_comm (total di bs)] at e
  unfold discrepancy gap
  exact sub_eq_zero.mpr (by exact_mod_cast e)

open Occupied Realization

/-- A single projection onto both native classes. Repetitions are the
actual occurrence fiber counts. Slot and coordinate decompositions
are independently supplied by the enclosing comparison. -/
theorem joint_p1_p2 {Y S T : Type} [Fintype Y] [Fintype S] [Fintype T]
    (i : ClassData X) (k : ClassData Y) (f : E → X ⊕ Y) (symmetry : Lifted f)
    (readI : ∀ x, i.reps x = fiberCount f (.inl x))
    (readK : ∀ y, k.reps y = fiberCount f (.inr y))
    (ei : S ≃ Pairs i) (ek : T ≃ Pairs k) (hi : Positive i) (hk : Positive k)
    {b di dk : ℕ} (hb : 0 < b) (s : Coordinates i b di) (t : Coordinates k b dk) :
    Proportional (Real.log ((nu k : ℝ) / nu i))
      (Real.log ((Fintype.card Y : ℝ) / Fintype.card X)) 0 ∧
    BiasedOccupancy (Real.log ((Fintype.card T : ℝ) / Fintype.card S))
      (Real.log ((nu k : ℝ) / nu i))
      (asymmetry (Readings.deltaP (K i) (K k)) (Real.log b * ((dk : ℝ) - di))) := by
  obtain ⟨n, hn⟩ := constant_fibers symmetry
  have fi : ∀ x, i.reps x = n := fun x => (readI x).trans (hn _)
  have fk : ∀ y, k.reps y = n := fun y => (readK y).trans (hn _)
  refine ⟨?_, (p2_coordinates i k ei ek hi hk hb s t fi fk).2⟩
  have ni : nu i = Fintype.card X * n := by simp [nu, fi]
  have nk : nu k = Fintype.card Y * n := by simp [nu, fk]
  have pos : n ≠ 0 := by
    intro hz
    have u := hi.occurrences
    simp [ni, hz] at u
  have rn : (n : ℝ) ≠ 0 := by exact_mod_cast pos
  rw [Proportional, ni, nk, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ rn]
  simp

end R2D.PartI.RealizedSymmetry
