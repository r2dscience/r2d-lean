import Mathlib.Topology.Instances.AddCircle
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Explicit unordered collections of reference extensions

Angles are measured in turns. On the real covering coordinate x, choose r
ordered entries (x+i)/k modulo one. Increasing x by one cyclically permutes
those entries whenever the signed nonzero winding k divides r.
-/

namespace R2D195

/-- The index orders the entries only on the real covering coordinate. -/
noncomputable def rootMark (k : ℤ) (r : ℕ) (x : ℝ) (i : Fin r) : AddCircle (1 : ℝ) :=
  (((x + i.val) / (k : ℝ) : ℝ) : AddCircle (1 : ℝ))

/-- Each entry is an actual preimage under the signed winding map. -/
theorem rootMark_value (k : ℤ) (r : ℕ) (hk : k ≠ 0) (x : ℝ) (i : Fin r) :
    k • rootMark k r x i = (x : AddCircle (1 : ℝ)) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hi : ((i.val : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨i.val, by simp [zsmul_eq_mul]⟩
  unfold rootMark
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ hk', AddCircle.coe_add,
    hi, add_zero]

/-- On increasing the record by one turn, the last entry wraps to the first. -/
theorem rootMark_turn (k : ℤ) (r : ℕ) (hk : k ≠ 0) (div : k ∣ (r : ℤ))
    (x : ℝ) (i : Fin r) :
    rootMark k r (x+1) i = rootMark k r x (finRotate r i) := by
  cases r with
  | zero => exact Fin.elim0 i
  | succ n =>
    unfold rootMark
    by_cases h : i = Fin.last n
    · subst i
      obtain ⟨m, hm⟩ := div
      have hmn : (n : ℝ) + 1 = (k : ℝ) * m := by exact_mod_cast hm
      have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      have wrap : ((m : ℝ) : AddCircle (1 : ℝ)) = 0 :=
        (AddCircle.coe_eq_zero_iff _).mpr ⟨m, by simp [zsmul_eq_mul]⟩
      have hlast : (x + 1 + (n : ℝ)) / (k : ℝ) = x / (k : ℝ) + m := by
        rw [show x + 1 + (n : ℝ) = x + (k : ℝ) * m by rw [← hmn]; ring]
        rw [add_div, mul_div_cancel_left₀ _ hk']
      rw [finRotate_last, Fin.val_last, Fin.val_zero, Nat.cast_zero, add_zero,
        hlast, AddCircle.coe_add, wrap, add_zero]
    · rw [coe_finRotate_of_ne_last h, Nat.cast_add, Nat.cast_one,
        show x + 1 + (i.val : ℝ) = x + ((i.val : ℝ) + 1) by ring]

/-- Transport of the record by k times the delay translates each full mark by the delay. -/
theorem rootMark_translate (k : ℤ) (r : ℕ) (hk : k ≠ 0) (d x : ℝ) (i : Fin r) :
    rootMark k r (x+(k:ℝ)*d) i = rootMark k r x i + (d : AddCircle (1 : ℝ)) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  unfold rootMark
  rw [← AddCircle.coe_add]
  congr 1
  field_simp
  ring

/-- The ordered formulas are continuous on the covering line. Their multisets
are periodic and transform by the required common shift on the overlap. -/
theorem root_collection (k : ℤ) (r : ℕ) (hk : k ≠ 0) (div : k ∣ (r:ℤ)) :
    ∃ f : ℝ → Fin r → AddCircle (1:ℝ), Continuous f ∧
      (∀ x : ℝ, (Finset.univ.val.map (f (x+1))) = Finset.univ.val.map (f x)) ∧
      (∀ d x : ℝ, (Finset.univ.val.map (f (x+(k:ℝ)*d))) =
        (Finset.univ.val.map (f x)).map (fun a => a + (d : AddCircle (1:ℝ)))) := by
  refine ⟨rootMark k r, ?_, ?_, ?_⟩
  · apply continuous_pi
    intro i
    exact QuotientAddGroup.continuous_mk.comp
      ((continuous_id'.add (continuous_const (y := (i.val : ℝ)))).div_const (k : ℝ))
  · intro x
    have h : rootMark k r (x+1) = rootMark k r x ∘ (finRotate r) :=
      funext (rootMark_turn k r hk div x)
    rw [h, ← Multiset.map_map, Multiset.map_univ_val_equiv]
  · intro d x
    rw [Multiset.map_map]
    exact congrArg (fun f => Finset.univ.val.map f) (funext (rootMark_translate k r hk d x))

/-- For a target winding l, take the r equally spaced roots of the phase m*x.
The identity k*m = r*l suffices for transport, including when k or l vanishes. -/
theorem regular_collection (k l m : ℤ) (r : ℕ) (hr : 0 < r) (eq : k*m = (r:ℤ)*l) :
    ∃ f : ℝ → Fin r → AddCircle (1:ℝ), Continuous f ∧
      (∀ x : ℝ, (Finset.univ.val.map (f (x+1))) = Finset.univ.val.map (f x)) ∧
      (∀ d x : ℝ, (Finset.univ.val.map (f (x+(k:ℝ)*d))) =
        (Finset.univ.val.map (f x)).map (fun a => a + (((l:ℝ)*d : ℝ) : AddCircle (1:ℝ)))) := by
  have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  obtain ⟨f, cont, period, shift⟩ := root_collection (r:ℤ) r hr' (dvd_refl _)
  refine ⟨fun x => f ((m : ℝ)*x), cont.comp (continuous_const.mul continuous_id'), ?_, ?_⟩
  · intro x
    have h : Function.Periodic (fun y => Finset.univ.val.map (f y)) 1 := period
    simpa only [mul_add, zsmul_eq_mul, mul_one] using h.zsmul m ((m : ℝ)*x)
  · intro d x
    have eq' : (k : ℝ) * m = ((r : ℤ) : ℝ) * l := by exact_mod_cast eq
    have h : (m : ℝ) * (x + (k:ℝ)*d) =
        (m : ℝ) * x + ((r : ℤ) : ℝ) * ((l : ℝ) * d) := by
      rw [← mul_assoc ((r : ℤ) : ℝ), ← eq']
      ring
    simpa only [h] using shift ((l:ℝ)*d) ((m:ℝ)*x)

end R2D195
