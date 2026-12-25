import R2D204.Marks
import R2D204.Orientation
import Mathlib.Tactic.LinearCombination

/-!
# From a two-sided reading to the Hopf projection

F stores the unnormalized differences ((X,Y),Z) after the two real planes
have been identified with ℂ. The proof takes the plane coordinates and
the connectedness of the two determinant regions as inputs. It does not
take the sign of the missing coordinate or spherical coverage as inputs.
-/
noncomputable section
namespace R2D204.Bridge
open Complex ComplexConjugate R2D204.Hopf195

def det (z : ℂ × ℂ) : ℝ := z.1.re * z.2.im - z.1.im * z.2.re

def reflect (p : ℂ × ℝ) : ℂ × ℝ := (conj p.1, p.2)

def OrientedHopf (F : ℂ × ℂ → ℂ × ℝ) : Prop :=
  F = hopf ∨ F = reflect ∘ hopf

def Covers (F : ℂ × ℂ → ℂ × ℝ) : Prop :=
  ∀ p : ℂ × ℝ, UnitTarget p → ∃ z : ℂ × ℂ, UnitPair z ∧ F z = p

theorem hopf_im (z : ℂ × ℂ) : (hopf z).1.im = 2 * det z := by
  simp [hopf, det, Complex.mul_re, Complex.mul_im]
  ring

theorem reflect_twice (p : ℂ × ℝ) : reflect (reflect p) = p := by
  rcases p with ⟨w,h⟩
  simp [reflect]

variable {F : ℂ × ℂ → ℂ × ℝ}

/-- The two known coordinates determine the square of the missing one. -/
theorem missing_square (z : ℂ × ℂ)
    (hx : (F z).1.re = (hopf z).1.re) (hz : (F z).2 = (hopf z).2)
    (hs : normSq (F z).1 + (F z).2 ^ 2 = (normSq z.1 + normSq z.2) ^ 2) :
    (F z).1.im ^ 2 = 4 * det z ^ 2 := by
  have h := hopf_norm z
  rw [normSq_apply, hx, hz] at hs
  rw [normSq_apply, hopf_im] at h
  linear_combination hs - h

/-- On the two planes, the third comparison has a single global orientation. -/
theorem hopf_of_both_signs
    (hx : ∀ z, (F z).1.re = (hopf z).1.re) (hz : ∀ z, (F z).2 = (hopf z).2)
    (hs : ∀ z, normSq (F z).1 + (F z).2 ^ 2 = (normSq z.1 + normSq z.2) ^ 2)
    (hc : Continuous (fun z => (F z).1.im))
    (pos : IsPreconnected {z | 0 < det z}) (neg : IsPreconnected {z | det z < 0})
    (hp : ∃ z, 0 < (F z).1.im) (hn : ∃ z, (F z).1.im < 0) :
    OrientedHopf F := by
  have hsq : ∀ z, (F z).1.im ^ 2 = 4 * det z ^ 2 :=
    fun z => missing_square (F := F) z (hx z) (hz z) (hs z)
  rcases Orientation.global_orientation (D := det) (Y := fun z => (F z).1.im)
      hc hsq pos neg hp hn with h | h
  · left
    funext z
    exact Prod.ext (Complex.ext (hx z) ((h z).trans (hopf_im z).symm)) (hz z)
  · right
    funext z
    change F z = (conj (hopf z).1, (hopf z).2)
    refine Prod.ext (Complex.ext ?_ ?_) (hz z)
    · simpa using hx z
    · simpa [hopf_im] using h z

/-- Either orientation realizes every target already at total one. -/
theorem covers_of_hopf (hf : OrientedHopf F) : Covers F := by
  intro p hp
  rcases hf with rfl | rfl
  · exact hopf_surjective hp
  have hq : UnitTarget (reflect p) := by
    simpa [UnitTarget, reflect] using hp
  obtain ⟨z,hz,hm⟩ := hopf_surjective hq
  refine ⟨z,hz,?_⟩
  rw [Function.comp_apply, hm, reflect_twice]

/-- The two equal-total readings above the center of the comparison disk. -/
theorem opposite_witnesses (hf : Covers F) :
    ∃ a b, UnitPair a ∧ UnitPair b ∧ F a = (I,0) ∧ F b = (-I,0) := by
  obtain ⟨a,ha,ea⟩ := hf (I,0) (by norm_num [UnitTarget, normSq_apply])
  obtain ⟨b,hb,eb⟩ := hf (-I,0) (by norm_num [UnitTarget, normSq_apply])
  exact ⟨a,b,ha,hb,ea,eb⟩

/-- The same two reports at six, distinguished by the quarter turn. -/
theorem mirror_six :
    normSq (2:ℂ) = 4 ∧ normSq (1+I) = 2 ∧ normSq (1-I) = 2 ∧
    Marks.split 2 (1+I) = (5,1) ∧ Marks.split 2 (1-I) = (5,1) ∧
    Marks.split 2 (-I*(1+I)) = (5,1) ∧ Marks.split 2 (-I*(1-I)) = (1,5) ∧
    Marks.readings (2,1+I) = (4,4,2) ∧ Marks.readings (2,1-I) = (4,-4,2) := by
  norm_num [Marks.readings, Marks.difference, Marks.split, normSq_apply]

end R2D204.Bridge
