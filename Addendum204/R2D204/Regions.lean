import R2D204.Bridge
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.Data.Complex.FiniteDimensional

/-!
# The two determinant regions

For a nonzero first mark a, write the second as a*c. The two determinant
regions are the continuous images of the punctured plane times the upper
and lower open half-planes. This discharges both preconnectedness inputs
to the orientation argument in §204.12.
-/
noncomputable section
namespace R2D204.Regions
open Complex R2D204.Hopf195 R2D204.Bridge

theorem det_mul (a c : ℂ) : det (a, a*c) = normSq a * c.im := by
  simp only [det, normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- Any strict sign predicate unchanged by positive scaling pulls back
to the corresponding half-plane in the relative coordinate. -/
theorem region_of_halfplane (P : ℝ → Prop) (h0 : ¬ P 0)
    (scale : ∀ x r : ℝ, 0 < r → (P (r*x) ↔ P x))
    (hc : IsPreconnected {c : ℂ | P c.im}) :
    IsPreconnected {z | P (det z)} := by
  let f := fun z : ℂ × ℂ => (z.1, z.1*z.2)
  have hf : Continuous f := continuous_fst.prodMk (continuous_fst.mul continuous_snd)
  have hp : IsPreconnected ({0}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (0 : ℂ)).isPreconnected
  have heq : {z | P (det z)} = f '' (({0}ᶜ : Set ℂ) ×ˢ {c : ℂ | P c.im}) := by
    ext z
    constructor
    · rcases z with ⟨a,b⟩
      intro h
      change P (det (a,b)) at h
      have ha : a ≠ 0 := by
        intro e
        apply h0
        simpa [det,e] using h
      refine ⟨(a,b/a), ⟨ha,?_⟩, ?_⟩
      · change P (b/a).im
        apply (scale _ _ (normSq_pos.mpr ha)).mp
        rw [← det_mul, mul_div_cancel₀ _ ha]
        exact h
      · change (a, a*(b/a)) = (a,b)
        rw [mul_div_cancel₀ _ ha]
    · rintro ⟨⟨a,c⟩,⟨ha,hc'⟩,rfl⟩
      change P (det (a,a*c))
      rw [det_mul]
      exact (scale _ _ (normSq_pos.mpr ha)).mpr hc'
  rw [heq]
  exact (hp.prod hc).image f hf.continuousOn

theorem positive : IsPreconnected {z | 0 < det z} :=
  region_of_halfplane (fun x => 0 < x) (lt_irrefl 0)
    (fun _ _ h => mul_pos_iff_of_pos_left h) (convex_halfSpace_im_gt 0).isPreconnected

theorem negative : IsPreconnected {z | det z < 0} := by
  refine region_of_halfplane (fun x => x < 0) (lt_irrefl 0) ?_
    (convex_halfSpace_im_lt 0).isPreconnected
  intro x r hr
  simpa only [mul_zero] using (show r*x < r*0 ↔ x < 0 from mul_lt_mul_left hr)

/-- Under the two coordinate identities and the shell law, continuity
and the two signs determine the Hopf projection and force coverage. -/
theorem two_sides {F : ℂ × ℂ → ℂ × ℝ}
    (hx : ∀ z, (F z).1.re = (hopf z).1.re) (hz : ∀ z, (F z).2 = (hopf z).2)
    (hs : ∀ z, normSq (F z).1 + (F z).2 ^ 2 = (normSq z.1 + normSq z.2) ^ 2)
    (hc : Continuous (fun z => (F z).1.im))
    (hp : ∃ z, 0 < (F z).1.im) (hn : ∃ z, (F z).1.im < 0) :
    OrientedHopf F ∧ Covers F := by
  have hf := hopf_of_both_signs hx hz hs hc positive negative hp hn
  exact ⟨hf, covers_of_hopf hf⟩

end R2D204.Regions
