import R2D204.High
import R2D204.Regions
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Addendum 204. From two signs to the Hopf projection

The inputs are the coordinates obtained in (204.24)–(204.26) on a pair
of copies of an arbitrary finite-dimensional real inner product space.
Both signs of the continuous remaining coordinate force dimension two.
One orthonormal identification of both factors with the complex plane
then suffices for the entire reading, up to the global orientation.
-/

namespace R2D204.ToPlane

open Complex R2D204.Hopf195 R2D204.Bridge
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {F : V × V → ℂ × ℝ}

/-- The missing signed coordinate obeys (204.27) before choosing a dimension. -/
theorem gram_square (a b : V)
    (hx : (F (a, b)).1.re = 2 * ⟪a, b⟫)
    (hz : (F (a, b)).2 = ‖a‖ ^ 2 - ‖b‖ ^ 2)
    (hs : normSq (F (a, b)).1 + (F (a, b)).2 ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ 2) :
    (F (a, b)).1.im ^ 2 = 4 * (‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) := by
  rw [normSq_apply, hx, hz] at hs
  linear_combination hs

/-- The same isometry on both factors transports the real comparison to
the first coordinate of (204.30). -/
theorem transported_dot (e : ℂ ≃ₗᵢ[ℝ] V) (a b : ℂ) :
    2 * ⟪e a, e b⟫ = (hopf (a, b)).1.re := by
  rw [e.inner_map_map, Complex.inner]
  simp only [hopf, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- Implication 2 → 3 of Theorem 204.4 after the two known differences
have been derived. The real dimension and the global orientation are outputs. -/
theorem hopf_of_two_sides [FiniteDimensional ℝ V]
    (hx : ∀ a b : V, (F (a, b)).1.re = 2 * ⟪a, b⟫)
    (hz : ∀ a b : V, (F (a, b)).2 = ‖a‖ ^ 2 - ‖b‖ ^ 2)
    (hs : ∀ a b : V, normSq (F (a, b)).1 + (F (a, b)).2 ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ 2)
    (hc : Continuous (fun z => (F z).1.im))
    (hp : ∃ z, 0 < (F z).1.im) (hn : ∃ z, (F z).1.im < 0) :
    ∃ e : ℂ ≃ₗᵢ[ℝ] V, OrientedHopf (fun z => F (e z.1, e z.2)) := by
  have hd := High.dimension_two hc
    (fun a b => gram_square (F := F) a b (hx a b) (hz a b) (hs a b)) hp hn
  let basis := (stdOrthonormalBasis ℝ V).reindex (finCongr (hd.trans finrank_real_complex.symm))
  let e : ℂ ≃ₗᵢ[ℝ] V := (stdOrthonormalBasis ℝ ℂ).repr.trans basis.repr.symm
  refine ⟨e, (Regions.two_sides (F := fun z => F (e z.1, e z.2)) ?_ ?_ ?_ ?_ ?_ ?_).1⟩
  · rintro ⟨a, b⟩
    exact (hx _ _).trans (transported_dot e a b)
  · rintro ⟨a, b⟩
    simpa only [e.norm_map, Complex.sq_norm, hopf] using hz (e a) (e b)
  · rintro ⟨a, b⟩
    simpa only [e.norm_map, Complex.sq_norm] using hs (e a) (e b)
  · exact hc.comp ((e.continuous.comp continuous_fst).prodMk (e.continuous.comp continuous_snd))
  · obtain ⟨⟨a,b⟩, hab⟩ := hp
    exact ⟨(e.symm a, e.symm b), by simpa only [e.apply_symm_apply] using hab⟩
  · obtain ⟨⟨a,b⟩, hab⟩ := hn
    exact ⟨(e.symm a, e.symm b), by simpa only [e.apply_symm_apply] using hab⟩

end R2D204.ToPlane
