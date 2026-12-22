import R2DPartI.Limits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Which responses can distinguish a proposed substitution?

These tests assume a common comparison and exact readings. In the occupancy
test the transition must be the one whose oriented interval d is at issue.
Part I Definitions 22–25 and Postulate 2 give ΔR = c d and g = b − c d
for c = C_out, g = ΔG and b = Δτ + ΔP. The offset b is unrelated to the
background count. A spectrum alone need not supply this g.

For the directed test use Part I Postulate 4 with B = C_(H+1) λ_(H+1)
and r = ρ_(H+1|H). The retained λ_H and the thermal reference are separate.
This law is used only for that directed comparison.

A pair of settings refers to two responses on the same admitted record.
The target d or r is held fixed between settings. Neither the availability
of an intervention nor its calibration is inferred from replacement.
-/

set_option autoImplicit false
noncomputable section
namespace R2D.Proofs.ResponseProbe
open R2D.PartI.Carry

def retention (c d : ℝ) := c * d
def occupancy (b c d : ℝ) := b - retention c d
def directed (B r : ℝ) := B * r

variable {b b' c c' d d' B B' r r' s : ℝ}

/-! ## Equality at one setting and the exact inverses -/

/-- A change of offset can compensate a change of retention. -/
theorem occupancy_iff :
    occupancy b c d = occupancy b' c' d' ↔ b - b' = c*d - c'*d' := by
  unfold occupancy retention
  rw [← sub_eq_zero, show b - c*d - (b' - c'*d') = b - b' - (c*d - c'*d') by ring, sub_eq_zero]

theorem fixed_offset :
    occupancy b c d = occupancy b c' d' ↔ retention c d = retention c' d' :=
  sub_right_inj

theorem retention_inverse (hc : c ≠ 0) : retention c d / c = d := by
  exact (div_eq_iff hc).mpr (mul_comm c d)

theorem occupancy_inverse (hc : c ≠ 0) :
    (b - occupancy b c d) / c = d := by
  rw [occupancy, sub_sub_cancel, retention_inverse hc]

theorem directed_inverse (hB : B ≠ 0) : directed B r / B = r :=
  (div_eq_iff hB).mpr (mul_comm B r)

/-- All replacements of an interval at fixed offset, for a proposed
nonzero new productive constraint. -/
theorem occupancy_exchange (hc : c' ≠ 0) :
    occupancy b c d = occupancy b c' d' ↔ d' = c*d / c' := by
  rw [fixed_offset, eq_div_iff hc, mul_comm d' c']
  exact eq_comm

/-- All replacements of the directed recurrence at nonzero new weight. -/
theorem directed_exchange (hB : B' ≠ 0) :
    directed B r = directed B' r' ↔ r' = B*r / B' := by
  rw [eq_div_iff hB, mul_comm r' B']
  exact eq_comm

/-! ## Calibrated changes and the role of drift -/

/-- The absolute constraint and offset can both be unknown. Even a
change of offset is harmless if its difference is independently known. -/
theorem occupancy_difference (h : c' - c ≠ 0) :
    ((b' - b) - (occupancy b' c' d - occupancy b c d)) / (c' - c) = d := by
  apply (div_eq_iff h).mpr
  unfold occupancy retention
  ring

theorem directed_difference (h : B' - B ≠ 0) :
    (directed B' r - directed B r) / (B' - B) = r := by
  apply (div_eq_iff h).mpr
  unfold directed
  ring

theorem occupancy_probe (hs : s ≠ 0) :
    (occupancy b c d - occupancy b (c+s) d) / s = d := by
  apply (div_eq_iff hs).mpr
  unfold occupancy retention
  ring

theorem directed_probe (hs : s ≠ 0) :
    (directed (B+s) r - directed B r) / s = r := by
  apply (div_eq_iff hs).mpr
  unfold directed
  ring

/-- On a baseline fiber an additive intervention splits precisely the
unequal intervals. Offsets may differ across records but stay fixed
during the intervention on each record. -/
theorem occupancy_after_add (e : occupancy b c d = occupancy b' c' d') :
    occupancy b (c+s) d = occupancy b' (c'+s) d' ↔ s = 0 ∨ d = d' := by
  have step (a k u : ℝ) : occupancy a (k+s) u = occupancy a k u - s*u := by
    unfold occupancy retention
    ring
  rw [step, step b' c' d', e, sub_right_inj, ← sub_eq_zero, ← mul_sub,
    mul_eq_zero, sub_eq_zero]

theorem directed_after_add (e : directed B r = directed B' r') :
    directed (B+s) r = directed (B'+s) r' ↔ s = 0 ∨ r = r' := by
  have step (k u : ℝ) : directed (k+s) u = directed k u + s*u := add_mul _ _ _
  rw [step, step B' r', e, add_right_inj, ← sub_eq_zero, ← mul_sub,
    mul_eq_zero, sub_eq_zero]

/-! ## Changing the scale of a concealed coefficient -/

/-- At a fixed offset every multiplicative setting together retains
exactly the original product. The family includes the baseline. -/
theorem occupancy_all_scales :
    (∀ t : ℝ, occupancy b (t*c) d = occupancy b (t*c') d') ↔
      retention c d = retention c' d' := by
  constructor
  · intro h
    simpa only [one_mul, fixed_offset] using h 1
  · intro h t
    change c*d = c'*d' at h
    rw [fixed_offset]
    unfold retention
    rw [mul_assoc, mul_assoc, h]

theorem directed_all_scales :
    (∀ t : ℝ, directed (t*B) r = directed (t*B') r') ↔ directed B r = directed B' r' := by
  constructor
  · intro h
    simpa only [one_mul] using h 1
  · intro h t
    unfold directed at h ⊢
    rw [mul_assoc, mul_assoc, h]

/-- If the offset differs across records it can itself be exposed by a
rescaling. The interval still need not be identified separately. -/
theorem occupancy_variable_offset :
    (∀ t : ℝ, occupancy b (t*c) d = occupancy b' (t*c') d') ↔
      b = b' ∧ retention c d = retention c' d' := by
  constructor
  · intro h
    have hb : b = b' := by simpa [occupancy, retention] using h 0
    subst b'
    exact ⟨rfl, occupancy_all_scales.mp h⟩
  · rintro ⟨rfl, h⟩
    exact occupancy_all_scales.mpr h

/-- A nonzero but branch-dependent uncalibrated increment is insufficient.
The two branches have distinct positive increments, identical responses
at both settings and different targets, even strictly between 0 and 1. -/
theorem unknown_increment :
    ∃ (k l u v i j : ℝ), 0 < k ∧ 0 < l ∧ 0 < i ∧ 0 < j ∧ i ≠ j ∧
      0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧ u ≠ v ∧
      directed k u = directed l v ∧ directed (k+i) u = directed (l+j) v ∧
      ∀ a, occupancy a k u = occupancy a l v ∧
        occupancy a (k+i) u = occupancy a (l+j) v := by
  refine ⟨2, 3, 1/2, 1/3, 2, 3, ?_⟩
  norm_num [directed, occupancy, retention]

/-! ## Consequences for any complete surviving label -/

variable {X Y : Type} {q : X → Y} {u v k l a a' : X → ℝ}

/-- The only calibrations required are the two differences. -/
theorem occupancy_determines
    (h₀ : Determines q (fun x => occupancy (a x) (k x) (u x)))
    (h₁ : Determines q (fun x => occupancy (a' x) (l x) (u x)))
    (ha : Determines q (fun x => a' x - a x))
    (hk : Determines q (fun x => l x - k x)) (hn : ∀ x, l x - k x ≠ 0) :
    Determines q u := by
  apply (determines_iff _ _).mpr
  intro x y eq
  calc
    u x = ((a' x - a x) - (occupancy (a' x) (l x) (u x) -
        occupancy (a x) (k x) (u x))) / (l x - k x) := (occupancy_difference (hn x)).symm
    _ = ((a' y - a y) - (occupancy (a' y) (l y) (u y) -
        occupancy (a y) (k y) (u y))) / (l y - k y) := by
          rw [(determines_iff _ _).mp ha x y eq, (determines_iff _ _).mp hk x y eq,
            (determines_iff _ _).mp h₀ x y eq, (determines_iff _ _).mp h₁ x y eq]
    _ = u y := occupancy_difference (hn y)

theorem directed_determines
    (h₀ : Determines q (fun x => directed (k x) (v x)))
    (h₁ : Determines q (fun x => directed (l x) (v x)))
    (hk : Determines q (fun x => l x - k x)) (hn : ∀ x, l x - k x ≠ 0) :
    Determines q v := by
  apply (determines_iff _ _).mpr
  intro x y eq
  calc
    v x = (directed (l x) (v x) - directed (k x) (v x)) / (l x - k x) :=
      (directed_difference (hn x)).symm
    _ = (directed (l y) (v y) - directed (k y) (v y)) / (l y - k y) := by
      rw [(determines_iff _ _).mp hk x y eq, (determines_iff _ _).mp h₀ x y eq,
        (determines_iff _ _).mp h₁ x y eq]
    _ = v y := directed_difference (hn y)

theorem occupancy_common (hs : s ≠ 0)
    (h₀ : Determines q (fun x => occupancy (a x) (k x) (u x)))
    (h₁ : Determines q (fun x => occupancy (a x) (k x+s) (u x))) :
    Determines q u := by
  apply (determines_iff _ _).mpr
  intro x y eq
  exact ((occupancy_after_add ((determines_iff _ _).mp h₀ x y eq)).mp
    ((determines_iff _ _).mp h₁ x y eq)).resolve_left hs

theorem directed_common (hs : s ≠ 0)
    (h₀ : Determines q (fun x => directed (k x) (v x)))
    (h₁ : Determines q (fun x => directed (k x+s) (v x))) :
    Determines q v := by
  apply (determines_iff _ _).mpr
  intro x y eq
  exact ((directed_after_add ((determines_iff _ _).mp h₀ x y eq)).mp
    ((determines_iff _ _).mp h₁ x y eq)).resolve_left hs

end R2D.Proofs.ResponseProbe
