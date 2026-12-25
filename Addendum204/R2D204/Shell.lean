import R2D204.Product
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Addendum 204. A shell with every separate count but no pure substitute

Group multiplication in the example is vector addition. The two counterexample
counts are defined at zero as well. No direction at the null mark is used.
The last section handles an arbitrary group and two nonparallel reference axes.
-/

namespace R2D204.Shell
open R2D204.Replacement

noncomputable section

abbrev Triple := ℝ × ℝ × ℝ
abbrev Mark := Multiplicative Triple

def dot (v w : Triple) : ℝ := v.1*w.1 + v.2.1*w.2.1 + v.2.2*w.2.2

def mass (v : Mark) : ℝ :=
  v.toAdd.1 ^ 2 + v.toAdd.2.1 ^ 2 + v.toAdd.2.2 ^ 2

def plus (v : Mark) : ℝ := (mass v + Real.sqrt (mass v) * v.toAdd.2.2) / 2
def minus (v : Mark) : ℝ := (mass v - Real.sqrt (mass v) * v.toAdd.2.2) / 2

theorem mass_nonneg (v : Mark) : 0 ≤ mass v :=
  add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

theorem squares_zero {x y z : ℝ} (h : x^2 + y^2 + z^2 = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hx := sq_nonneg x
  have hy := sq_nonneg y
  have hz := sq_nonneg z
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem mass_zero (v : Mark) : mass v = 0 ↔ v = 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a,b,c⟩ := squares_zero h
    exact Multiplicative.toAdd.injective (Prod.ext a (Prod.ext b c))
  · rw [h]
    change (0 : ℝ)^2 + 0^2 + 0^2 = 0
    norm_num

theorem counts_sum (v : Mark) : plus v + minus v = mass v := by
  unfold plus minus
  ring

theorem joint_zero : JointZero plus minus := by
  intro v
  constructor
  · rintro ⟨h,k⟩
    exact (mass_zero v).mp (by rw [← counts_sum, h, k, add_zero])
  · intro h
    simp [plus, minus, (mass_zero v).mpr h]

theorem counts_nonneg (v : Mark) : 0 ≤ plus v ∧ 0 ≤ minus v := by
  have hz : v.toAdd.2.2 ^ 2 ≤ mass v := le_add_of_nonneg_left
    (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hu := Real.le_sqrt_of_sq_le hz
  have hl := Real.le_sqrt_of_sq_le (show (-v.toAdd.2.2)^2 ≤ mass v by rwa [neg_sq])
  have hs := Real.sq_sqrt (mass_nonneg v)
  have hn := Real.sqrt_nonneg (mass v)
  unfold plus minus
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hl hn]
  · nlinarith [mul_le_mul_of_nonneg_left hu hn]

theorem mass_continuous : Continuous mass :=
  ((continuous_toAdd.fst.pow 2).add (continuous_toAdd.snd.fst.pow 2)).add
    (continuous_toAdd.snd.snd.pow 2)

theorem counts_continuous : Continuous plus ∧ Continuous minus := by
  have h := mass_continuous.sqrt.mul continuous_toAdd.snd.snd
  exact ⟨(mass_continuous.add h).div_const 2, (mass_continuous.sub h).div_const 2⟩

theorem mass_compact (r : ℝ) : IsCompact {x | mass x ≤ r} := by
  let J := Set.Icc (-Real.sqrt r) (Real.sqrt r)
  have hj : IsCompact J := isCompact_Icc
  refine ((hj.prod (hj.prod hj)).image continuous_ofAdd).of_isClosed_subset
    (isClosed_le mass_continuous continuous_const) ?_
  intro v hv
  have h (z : ℝ) (hz : z^2 ≤ mass v) : z ∈ J := by
    have h' := Real.sqrt_le_sqrt (le_trans hz hv)
    rw [Real.sqrt_sq_eq_abs] at h'
    exact abs_le.mp h'
  refine ⟨v.toAdd, ?_, rfl⟩
  have hx := sq_nonneg v.toAdd.1
  have hy := sq_nonneg v.toAdd.2.1
  have hz := sq_nonneg v.toAdd.2.2
  exact ⟨h _ (by unfold mass; linarith), h _ (by unfold mass; linarith),
    h _ (by unfold mass; linarith)⟩

def axial (z : ℝ) : Mark := Multiplicative.ofAdd (0,0,z)

theorem axial_counts {z : ℝ} (hz : 0 ≤ z) :
    (plus (axial z) = z^2 ∧ minus (axial z) = 0) ∧
    (plus (axial (-z)) = 0 ∧ minus (axial (-z)) = z^2) := by
  have hm (a : ℝ) : mass (axial a) = a^2 := by
    change (0 : ℝ)^2 + 0^2 + a^2 = a^2
    ring
  have hz' (a : ℝ) : (axial a).toAdd.2.2 = a := rfl
  simp only [plus, minus, hm, neg_sq, hz', Real.sqrt_sq hz]
  exact ⟨⟨by ring, by ring⟩,⟨by ring, by ring⟩⟩

theorem separate_counts (v : Mark) :
    (∃ a, minus a = 0 ∧ plus v = plus a) ∧
    (∃ b, plus b = 0 ∧ minus v = minus b) := by
  obtain ⟨hp,hq⟩ := counts_nonneg v
  obtain ⟨h₁,h₂⟩ := (axial_counts (Real.sqrt_nonneg (plus v))).1
  obtain ⟨h₃,h₄⟩ := (axial_counts (Real.sqrt_nonneg (minus v))).2
  exact ⟨⟨_, h₂, (h₁.trans (Real.sq_sqrt hp)).symm⟩,
    ⟨_, h₃, (h₄.trans (Real.sq_sqrt hq)).symm⟩⟩

/-- The negative pole has zero plus count. Its positive inverse separates it
from the identity in the plus continuation test. -/
theorem no_pure_substitute : ¬ PureTest plus minus := by
  intro hp
  have a := axial_counts (show (0 : ℝ) ≤ 1 by norm_num)
  let b := axial (-1)
  have he := (hp.zero_profile joint_zero a.2.1).2.1 b⁻¹
  change plus (b * b⁻¹) = 0 ↔ plus (1 * b⁻¹) = 0 at he
  rw [mul_inv_cancel, one_mul] at he
  have hv : b⁻¹ = axial 1 := by
    apply Multiplicative.toAdd.injective
    change -((0,0,-1) : Triple) = (0,0,1)
    simp
  rw [hv, a.1.1] at he
  have h := he.mp joint_zero.identity.1
  norm_num at h

/-! ## Shell fractions and two axes in an arbitrary group -/

variable {G : Type*} (M : G → ℝ) (n : G → Triple)

def capPlus (u : Triple) (g : G) : ℝ := M g * (1 + dot (n g) u) / 2
def capMinus (u : Triple) (g : G) : ℝ := M g * (1 - dot (n g) u) / 2

theorem cap_sum (u : Triple) (g : G) :
    capPlus M n u g + capMinus M n u g = M g := by
  unfold capPlus capMinus
  ring

variable [Group G] {M n} {u w : Triple}

theorem cap_joint_zero (hM : ∀ g, M g = 0 ↔ g = 1) :
    JointZero (capPlus M n u) (capMinus M n u) := by
  intro g
  constructor
  · rintro ⟨a,b⟩
    exact (hM g).mp (by rw [← cap_sum M n u, a, b, add_zero])
  · intro h
    simp [capPlus, capMinus, (hM g).mpr h]

theorem pole_eq {v : Triple} (hv : dot v v = 1) (hu : dot u u = 1)
    (h : dot v u = 1) : v = u := by
  have hd : (v.1-u.1)^2 + (v.2.1-u.2.1)^2 + (v.2.2-u.2.2)^2 = 0 := by
    unfold dot at *
    nlinarith
  obtain ⟨a,b,c⟩ := squares_zero hd
  exact Prod.ext (sub_eq_zero.mp a) (Prod.ext (sub_eq_zero.mp b) (sub_eq_zero.mp c))

theorem at_pole (hM : ∀ g, M g = 0 ↔ g = 1) (hn : ∀ g, g ≠ 1 → dot (n g) (n g) = 1)
    (hu : dot u u = 1) {g : G} (hg : g ≠ 1)
    (h : capPlus M n u g = 0 ∨ capMinus M n u g = 0) : n g = u ∨ n g = -u := by
  have hm := mt (hM g).mp hg
  rcases h with h|h
  · right
    have ha : M g * (1 + dot (n g) u) = 0 := by unfold capPlus at h; linarith
    have hb := (mul_eq_zero.mp ha).resolve_left hm
    apply pole_eq (hn g hg)
    · simpa [dot] using hu
    · simp only [dot, Prod.fst_neg, Prod.snd_neg, mul_neg]
      unfold dot at hb
      linarith
  · left
    have ha : M g * (1 - dot (n g) u) = 0 := by unfold capMinus at h; linarith
    exact pole_eq (hn g hg) hu (sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left hm)).symm

theorem cap_transverse (hM : ∀ g, M g = 0 ↔ g = 1)
    (hn : ∀ g, g ≠ 1 → dot (n g) (n g) = 1)
    (hu : dot u u = 1) (hw : dot w w = 1) (h : u ≠ w) (h' : u ≠ -w) :
    Transverse (capPlus M n u) (capMinus M n u) (capPlus M n w) (capMinus M n w) := by
  intro g a b
  by_contra hg
  rcases at_pole hM hn hu hg a with x|x <;> rcases at_pole hM hn hw hg b with y|y
  · exact h (x.symm.trans y)
  · exact h' (x.symm.trans y)
  · exact h' (neg_eq_iff_eq_neg.mp (x.symm.trans y))
  · exact h (neg_injective (x.symm.trans y))

/-- Two nonparallel cap splits passing the two tests force commutativity.
No group operation on the direction sphere is assumed. -/
theorem two_axes_commute (hM : ∀ g, M g = 0 ↔ g = 1)
    (hn : ∀ g, g ≠ 1 → dot (n g) (n g) = 1)
    (hu : dot u u = 1) (hw : dot w w = 1) (h : u ≠ w) (h' : u ≠ -w)
    (pu : Pass (capPlus M n u) (capMinus M n u))
    (pw : Pass (capPlus M n w) (capMinus M n w)) : ∀ x y : G, x * y = y * x :=
  transverse_commute (cap_joint_zero hM) (cap_joint_zero hM) pu pw
    (cap_transverse hM hn hu hw h h')

/-! ## The example realizes the entire sphere -/

/-- The value chosen at the identity is immaterial for cap counts. -/
def direction (v : Mark) : Triple :=
  (v.toAdd.1 / Real.sqrt (mass v), v.toAdd.2.1 / Real.sqrt (mass v),
   v.toAdd.2.2 / Real.sqrt (mass v))

theorem direction_unit (v : Mark) (hv : v ≠ 1) :
    dot (direction v) (direction v) = 1 := by
  simp only [dot, direction, ← sq, div_pow, ← add_div]
  rw [Real.sq_sqrt (mass_nonneg v)]
  exact div_self (mt (mass_zero v).mp hv)

theorem direction_onto (v : Triple) (hv : dot v v = 1) :
    ∃ g, g ≠ 1 ∧ direction g = v := by
  have h : mass (Multiplicative.ofAdd v) = 1 := by
    simpa [mass, sq, dot] using hv
  refine ⟨Multiplicative.ofAdd v, ?_, ?_⟩
  · intro he
    have h' := (mass_zero _).mpr he
    exact one_ne_zero (h.symm.trans h')
  · simp [direction, h]

theorem direction_continuous (v : Mark) (hv : v ≠ 1) :
    ContinuousAt direction v := by
  have hs := mass_continuous.sqrt.continuousAt (x := v)
  have h := (Real.sqrt_pos.mpr ((mass_nonneg v).lt_of_ne (Ne.symm (mt (mass_zero v).mp hv)))).ne'
  exact (continuous_toAdd.fst.continuousAt.div hs h).prodMk
    ((continuous_toAdd.snd.fst.continuousAt.div hs h).prodMk
     (continuous_toAdd.snd.snd.continuousAt.div hs h))

theorem axial_cap (v : Mark) :
    capPlus mass direction (0,0,1) v = plus v ∧
    capMinus mass direction (0,0,1) v = minus v := by
  have h : mass v * (v.toAdd.2.2 / Real.sqrt (mass v)) =
      Real.sqrt (mass v) * v.toAdd.2.2 := by
    by_cases hm : mass v = 0
    · simp [hm]
    have hh := (Real.sqrt_pos.mpr ((mass_nonneg v).lt_of_ne (Ne.symm hm))).ne'
    calc
      _ = Real.sqrt (mass v) ^ 2 * (v.toAdd.2.2 / Real.sqrt (mass v)) := by
        rw [Real.sq_sqrt (mass_nonneg v)]
      _ = _ := by rw [sq, mul_assoc, mul_div_cancel₀ _ hh]
  simp [capPlus, capMinus, dot, direction, plus, minus, mul_add, mul_sub, h]

end

end R2D204.Shell
