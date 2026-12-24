import R2D195.Turns
import Mathlib.Topology.Instances.AddCircle

/-!
# Collections on two disks

The phase group is the additive circle in turns. We work on the real polar
coordinate cover of each disk times a circle. Radius zero identifies all angles,
radius one is the equator. A disk family may be extended to all real radii by
clamping the radius to [0,1]. Only its restriction to [0,1] is used.

A collection is an unordered multiset, not an ordered choice of branches.
The openness test in Chart.cont uses the quotient topology from ordered
r-tuples. A continuous ordered lift is only used to *construct* examples.
-/

namespace R2D195

abbrev Phase := AddCircle (1 : ℝ)
abbrev Coordinates := ℝ × ℝ × ℝ

/-- Forget the labels, retaining every occurrence with its multiplicity. -/
noncomputable def unordered (r : ℕ) (v : Fin r → Phase) : Multiset Phase :=
  Finset.univ.val.map v

theorem unordered_card (r : ℕ) (v : Fin r → Phase) : (unordered r v).card = r := by
  simp [unordered]

theorem unordered_sum (r : ℕ) (v : Fin r → Phase) :
    (unordered r v).sum = ∑ i, v i := rfl

/-- Local collection of size r. Code the quotient topology by its open sets. -/
structure Chart (r : ℕ) where
  marks : Coordinates → Multiset Phase
  size : ∀ p, (marks p).card = r
  cont : ∀ U : Set (Multiset Phase), IsOpen ((unordered r) ⁻¹' U) → IsOpen (marks ⁻¹' U)
  angle : ∀ t d x : ℝ, marks (t, d+1, x) = marks (t, d, x)
  period : ∀ t d x : ℝ, marks (t, d, x+1) = marks (t, d, x)
  center : ∀ d x : ℝ, marks (0,d,x) = marks (0,0,x)

/-- The input record winds k times. Each output mark winds l times.
These are chart transitions and do not assert a degree for the assignment. -/
def Carries (k l : ℤ) (r : ℕ) : Prop :=
  ∃ A B : Chart r, ∀ d x : ℝ,
    B.marks (1,d,x+(k:ℝ)*d) =
      (A.marks (1,d,x)).map (fun a => a + (((l:ℝ)*d : ℝ) : Phase))

/-- Symmetric addition is continuous on the unordered collections. -/
theorem total_continuous {r : ℕ} (C : Chart r) :
    Continuous (fun p => (C.marks p).sum) := by
  rw [continuous_def]
  intro U hU
  apply C.cont ((fun s : Multiset Phase => s.sum) ⁻¹' U)
  have hs : Continuous (fun v : Fin r → Phase => (unordered r v).sum) := by
    simp_rw [unordered_sum]
    exact continuous_finset_sum _ (fun i _ => continuous_apply i)
  exact hU.preimage hs

/-- A simultaneous translation contributes once for every mark, even at collisions. -/
theorem sum_translate (s : Multiset Phase) (d : Phase) :
    (s.map (fun a => a + d)).sum = s.sum + s.card • d := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.sum_cons,
        Multiset.card_cons, add_smul, one_smul]
    abel

theorem whole_turn {x : ℝ} : Integral x ↔ (x : Phase) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  simp only [Integral, zsmul_eq_mul, mul_one, eq_comm]

theorem equal_turns {x y : ℝ} : Integral (x-y) ↔ (x : Phase) = (y : Phase) := by
  rw [whole_turn, AddCircle.coe_sub, sub_eq_zero]

/-- A lift of the local sum has exactly the integer discrepancies needed to
apply the winding argument. -/
theorem chart_periods {r : ℕ} (C : Chart r) (f : Coordinates → ℝ)
    (hf : ∀ p, (f p : Phase) = (C.marks p).sum) :
    (∀ t d x : ℝ, Integral (f (t,d+1,x) - f (t,d,x))) ∧
    (∀ t d x : ℝ, Integral (f (t,d,x+1) - f (t,d,x))) ∧
    (∀ d : ℝ, Integral (f (0,d,0) - f (0,0,0))) := by
  exact ⟨fun t d x => equal_turns.mpr (by rw [hf, hf, C.angle]),
         fun t d x => equal_turns.mpr (by rw [hf, hf, C.period]),
         fun d => equal_turns.mpr (by rw [hf, hf, C.center])⟩

/-- A continuous tuple on the unrolled record whose multiset is periodic gives
a local chart. An individual branch need not return after one turn. -/
noncomputable def fromTuple {r : ℕ} (f : ℝ → Fin r → Phase) (cf : Continuous f)
    (per : ∀ x, unordered r (f (x+1)) = unordered r (f x)) : Chart r where
  marks p := unordered r (f p.2.2)
  size _ := unordered_card _ _
  cont _ h := h.preimage (cf.comp (continuous_snd.comp continuous_snd))
  angle _ _ _ := rfl
  period _ _ x := per x
  center _ _ := rfl

end R2D195
