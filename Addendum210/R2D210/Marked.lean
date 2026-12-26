import R2D210.AngleCounts
import R2D210.Crossing
import R2D210.CrossingMercury
import R2D210.Certificate

/-! # What a retained angle counts

The label family may contain repeated profiles. The two-branch record
subtracts a different reciprocal angle on each passage, then drops
the direction. Error intervals below are in radians.
-/
namespace R2D210.Marked
open Real R2D210.Crossing R2D210.Signal R2D210.AngleCounts
noncomputable section
set_option autoImplicit false

variable {I : Type*} [Fintype I] {x e : ℝ}

theorem erased (hx : 0 < x) (hu : x ≤ 1/16) (he : |e| ≤ 1) (l : I → ℝ)
    (u : ℝ) (hs : sin u = 0) :
    count (fun i => angle x e (l i) u) (angle x e 0 u) = Fintype.card I := by
  have h : (fun i => angle x e (l i) u) = (fun _ : I => angle x e 0 u) := by
    funext i
    rw [swept hx hu he (l i), hs, origin]
    ring
  rw [h, AngleCounts.constant]

theorem retained (hx : 0 < x) (hu : x ≤ 1/16) (he : 0 < e) (hv : e < 1)
    (l : I → ℝ) (u : ℝ) (hs : sin u ≠ 0) (y : ℝ) :
    count (fun i => angle x e (l i) u) (angle x e y u) = count l y := by
  have he' : |e| ≤ 1 := by rw [abs_of_pos he]; exact hv.le
  have hw : x*wave e (sin u) ≠ 0 := mt (zero_iff hx he hv u).mp hs
  have h : (fun i => angle x e (l i) u) =
      (fun i => angle x e 0 u + l i * (x*wave e (sin u))) := by
    funext i
    exact swept hx hu he' (l i) u
  rw [h, swept hx hu he' y, affine l _ hw]

theorem outward_count (hx : 0 < x) (hu : x ≤ 1/16) (he : 0 < e) (hv : e < 1)
    (l : I → ℝ) (y : ℝ) :
    count (fun i => angle x e (l i) (π/2)) (angle x e y (π/2)) = count l y :=
  retained hx hu he hv l _ (by rw [sin_pi_div_two]; norm_num) y

theorem unique_outward (hx : 0 < x) (hu : x ≤ 1/16) (he : 0 < e) (hv : e < 1)
    {l : I → ℝ} (hl : Function.Injective l) (j : I) :
    count (fun i => angle x e (l i) (π/2)) (angle x e (l j) (π/2)) = 1 := by
  rw [outward_count hx hu he hv, single hl]

def residuals (x e : ℝ) (l : I → ℝ) : I ⊕ I → ℝ :=
  Sum.elim (fun i => angle x e (l i) (π/2) - angle x e 0 (π/2))
           (fun i => angle x e (l i) (3*π/2) - angle x e 0 (3*π/2))

theorem direction_dropped (hx : 0 < x) (hu : x ≤ 1/16) (he : 0 < e) (hv : e < 1)
    (l : I → ℝ) (y : ℝ) :
    count (residuals x e l) (y*gain x e) = count l y + count l (-y) := by
  have he' : |e| ≤ 1 := by rw [abs_of_pos he]; exact hv.le
  have h : residuals x e l = (fun i => 0 + branches l i * gain x e) := by
    funext i
    cases i with
    | inl j =>
      change angle x e (l j) (π/2) - angle x e 0 (π/2) = 0 + l j * gain x e
      rw [outward hx hu he' (l j)]
      ring
    | inr j =>
      change angle x e (l j) (3*π/2) - angle x e 0 (3*π/2) = 0 + -l j * gain x e
      rw [inward hx hu he' (l j)]
      ring
  rw [h]
  simpa only [zero_add] using unmarked l 0 (positive hx he hv).ne' y

/-- An angle can be within the stated error of both predictions exactly
when the separation does not exceed the sum of the two equal error bounds. -/
theorem overlap (A B δ : ℝ) :
    (∃ r : ℝ, |r-A| ≤ δ ∧ |r-B| ≤ δ) ↔ |A-B| ≤ 2*δ := by
  constructor
  · rintro ⟨r, ha, hb⟩
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith
  · intro h
    rw [abs_le] at h
    refine ⟨(A+B)/2, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

theorem resolution (hx : 0 < x) (hu : x ≤ 1/16) (he : 0 < e) (hv : e < 1)
    (a b δ : ℝ) :
    (∃ r : ℝ, |r-angle x e a (π/2)| ≤ δ ∧ |r-angle x e b (π/2)| ≤ δ) ↔
    |a-b| * gain x e ≤ 2*δ := by
  have he' : |e| ≤ 1 := by rw [abs_of_pos he]; exact hv.le
  rw [overlap, difference hx hu he', sin_pi_div_two, at_one, abs_mul,
    abs_of_pos (positive hx he hv)]

open R2D210.Mercury R2D210.CrossingMercury

theorem mercury_angle :
    let d := angle Mercury.x Mercury.e 1 (π/2) - angle Mercury.x Mercury.e 0 (π/2)
    1.0974679535 < mas d ∧ mas d < 1.0974679536 := by
  dsimp only
  rw [outward domain.1 domain.2 Certificate.eccentric 1, one_mul, add_sub_cancel_left]
  exact milliarcseconds

end
end R2D210.Marked
