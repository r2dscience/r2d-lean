import R2D195.Turns
import R2D195.Lifting
import R2D195.Comparison
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Faithful transport across finite clocks

The same continuous additive map acts on all marks, in turns modulo one.
Continuity and composition first give an integral multiplier. Reading that
map on every finite clock then determines the allowable multipliers.
-/

namespace R2D195

/-- A continuous change of phase respecting addition is multiplication by
one fixed integer on the entire circle. -/
theorem circle_character (T : AddCircle (1:ℝ) →+ AddCircle (1:ℝ)) (ct : Continuous T) :
    ∃ k : ℤ, ∀ z, T z = k • z := by
  obtain ⟨f, cf, hf⟩ := lift_total (fun p => T (p.1 : AddCircle (1:ℝ)))
    (ct.comp (QuotientAddGroup.continuous_mk.comp continuous_fst))
  let g : ℝ → ℝ := fun t => f (t,0,0) - f (0,0,0)
  have cg : Continuous g := by unfold g; fun_prop
  have zg : g 0 = 0 := sub_self _
  have hg (x : ℝ) : (g x : AddCircle (1:ℝ)) = T (x : AddCircle (1:ℝ)) := by
    unfold g
    rw [AddCircle.coe_sub, hf, hf]
    simp only [AddCircle.coe_zero, map_zero, sub_zero]
  have ga (x y : ℝ) : g (x+y) = g x + g y := by
    have hi (t : ℝ) : Integral (g (x+t) - (g x + g t)) := by
      have h0 : ((g (x+t) - (g x + g t) : ℝ) : AddCircle (1:ℝ)) = 0 := by
        rw [AddCircle.coe_sub, AddCircle.coe_add, hg, hg, hg, AddCircle.coe_add,
          map_add, sub_self]
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).mp h0
      exact ⟨n, by simpa only [zsmul_eq_mul, mul_one] using hn.symm⟩
    have e := integral_constant (fun t => g (x+t) - (g x + g t))
      (by fun_prop) hi y 0
    rw [add_zero, zg, add_zero, sub_self] at e
    exact sub_eq_zero.mp e
  let G : ℝ →+ ℝ := ⟨⟨g,zg⟩,ga⟩
  have h1 : (g 1 : AddCircle (1:ℝ)) = 0 := by rw [hg, AddCircle.coe_period, map_zero]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff _).mp h1
  rw [zsmul_eq_mul, mul_one] at hk
  refine ⟨k, fun z => ?_⟩
  obtain ⟨x, _, rfl⟩ := AddCircle.eq_coe_Ico z
  have hm := map_smul (G.toRealLinearMap cg) x (1 : ℝ)
  change g (x • (1:ℝ)) = x • g 1 at hm
  rw [smul_eq_mul, smul_eq_mul, mul_one, ← hk, mul_comm] at hm
  rw [← hg, hm, ← zsmul_eq_mul, AddCircle.coe_zsmul]

/-- The mark numbered j on a clock with m positions. -/
noncomputable def clockMark (m j : ℤ) : AddCircle (1:ℝ) :=
  (((j : ℝ) / (m : ℝ)) : AddCircle (1:ℝ))

/-- Agreement of clock marks is congruence of their integer labels. -/
theorem clockMark_eq (m a b : ℤ) (hm : 2 ≤ m) :
    clockMark m a = clockMark m b ↔ m ∣ a - b := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  unfold clockMark
  rw [← sub_eq_zero, ← AddCircle.coe_sub, ← sub_div, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    rw [zsmul_eq_mul, mul_one, eq_div_iff hm', mul_comm] at hn
    exact ⟨n, by exact_mod_cast hn.symm⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [zsmul_eq_mul, mul_one, eq_div_iff hm', mul_comm]
    exact_mod_cast hn.symm

/-- Multiplication on the circle restricts to the same multiplier on a clock. -/
theorem clockMark_smul (m k j : ℤ) : k • clockMark m j = clockMark m (k*j) := by
  unfold clockMark
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_mul, mul_div_assoc]

/-- A continuous additive transport preserves every finite clock faithfully
precisely when it preserves all turns or reverses all turns. -/
theorem faithful_character (T : AddCircle (1:ℝ) →+ AddCircle (1:ℝ)) (ct : Continuous T) :
    (∀ m : ℤ, 2 ≤ m → ∀ a b : ℤ, T (clockMark m a) = T (clockMark m b) →
      clockMark m a = clockMark m b) ↔
      (∀ z, T z = z) ∨ (∀ z, T z = -z) := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := circle_character T ct
    have hu : k = 1 ∨ k = -1 := by
      apply (every_clock k).mp
      intro m hm a b hab
      apply (clockMark_eq m a b hm).mp
      apply h m hm a b
      rw [hk, hk, clockMark_smul, clockMark_smul]
      exact (clockMark_eq _ _ _ hm).mpr hab
    rcases hu with rfl | rfl
    · exact Or.inl fun z => by rw [hk, one_zsmul]
    · exact Or.inr fun z => by rw [hk, neg_one_zsmul]
  · rintro (h | h) m _ a b e
    · rwa [h, h] at e
    · rwa [h, h, neg_inj] at e

end R2D195
