import Resolution.Strips
import Resolution.Components
import R2DPartI.Carry
import Mathlib.Tactic.Ring

/-!
# Matching every finite area without matching point resolution

The two constructions have the same domain of addresses. Doubling the number
of horizontal slots in the second construction is a placement rule only.
The rotation denominator, admissible choices and label of each node stay fixed.
All geometric areas below are the products of the two coordinate spans of
actual closed rectangles. They are distinct from R²D's enclosing relation.
-/

noncomputable section
namespace Resolution.Planar
open R2D187 Strips Set Filter Topology

abbrev Plane := ℝ × ℝ

/-- An odd slot modulo 2d that reduces to the original label modulo d. -/
def slot {d : ℕ} (r : Rotation d) : Rotation (2*d) := by
  have hr := r.val.isLt
  by_cases h : Odd r.val.val
  · exact ⟨⟨r.val.val, by omega⟩, (Nat.coprime_two_right.mpr h).mul_right r.property⟩
  · have he : Even r.val.val := Nat.not_odd_iff_even.mp h
    have hd : Odd d := Nat.coprime_two_left.mp
      (Nat.Coprime.of_dvd_left (even_iff_two_dvd.mp he) r.property)
    exact ⟨⟨r.val.val + d, by omega⟩, (Nat.coprime_two_right.mpr (he.add_odd hd)).mul_right
      (Nat.coprime_add_self_left.mpr r.property)⟩

theorem slot_mod {d : ℕ} (r : Rotation d) : (slot r).val.val % d = r.val.val := by
  unfold slot
  split <;> simp [Nat.mod_eq_of_lt r.val.isLt]

theorem slot_injective (d : ℕ) : Function.Injective (@slot d) := by
  intro a b he
  apply Subtype.ext
  apply Fin.ext
  rw [← slot_mod a, ← slot_mod b, he]

variable {q : ℕ → ℕ} (hv : ∀ i, 2 ≤ q i)

def slots (q : ℕ → ℕ) (i : ℕ) := 2 * q i

include hv in
theorem slots_valid (i : ℕ) : 2 ≤ slots q i := by
  have := hv i
  unfold slots
  omega

def place (a : Address q) : Address (slots q) := fun i => slot (a i)

theorem place_agree {a b : Address q} {n : ℕ} :
    Agree n (place a) (place b) ↔ Agree n a b :=
  ⟨fun h i hi => slot_injective _ (h i hi), fun h i hi => congrArg slot (h i hi)⟩

/-- The first rectangle halves the height at every step. -/
def resolving (hv : ∀ i, 2 ≤ q i) := family hv thin

/-- The second halves the width once more instead. The labels are unchanged. -/
def residual (hv : ∀ i, 2 ≤ q i) : Family q Plane where
  cell := fun a n => (family (slots_valid hv) flat).cell (place a) n
  «prefix» := fun h => (family (slots_valid hv) flat).prefix (place_agree.mpr h)
  nested := fun a => (family (slots_valid hv) flat).nested (place a)
  compact := fun a => (family (slots_valid hv) flat).compact (place a)
  nonempty := fun a => (family (slots_valid hv) flat).nonempty (place a)
  apart := fun h => (family (slots_valid hv) flat).apart (mt place_agree.mp h)

theorem width_identity (q : ℕ → ℕ) (n : ℕ) :
    width (slots q) n = width q n * (1/2 : ℝ)^n := by
  induction n with
  | zero => simp [width]
  | succ n ih =>
    simp only [width, ih, pow_succ]
    simp only [slots, Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv, mul_inv_rev]
    ring

/-- Area for an axis-parallel rectangle, read from the set itself. -/
def area (s : Set Plane) : ℝ := Metric.diam (Prod.fst '' s) * Metric.diam (Prod.snd '' s)

theorem area_rect (x w h : ℝ) (hw : 0 < w) (hh : 0 < h) :
    area (Icc x (x+w) ×ˢ Icc 0 h) = w * h := by
  have ge := le_add_of_nonneg_right (a := x) hw.le
  have h₁ : Prod.fst '' (Icc x (x+w) ×ˢ Icc 0 h) = Icc x (x+w) :=
    Set.Subset.antisymm (by rintro _ ⟨p,hp,rfl⟩; exact hp.1)
      (fun y hy => ⟨(y,0), ⟨hy, le_rfl, hh.le⟩, rfl⟩)
  have h₂ : Prod.snd '' (Icc x (x+w) ×ˢ Icc 0 h) = Icc 0 h :=
    Set.Subset.antisymm (by rintro _ ⟨p,hp,rfl⟩; exact hp.2)
      (fun y hy => ⟨(x,y), ⟨⟨le_rfl,ge⟩,hy⟩, rfl⟩)
  rw [area, h₁, h₂, Real.diam_Icc ge, Real.diam_Icc hh.le, add_sub_cancel_left, sub_zero]

theorem area_cell (h : Height) (a : Address q) (n : ℕ) :
    area ((family hv h).cell a n) = width q n * h.value n :=
  area_rect _ _ _ (width_pos hv n) (h.pos n)

theorem equal_area (a : Address q) (n : ℕ) :
    area ((residual hv).cell a n) = area ((resolving hv).cell a n) := by
  change area ((family (slots_valid hv) flat).cell (place a) n) = area ((family hv thin).cell a n)
  rw [area_cell, area_cell, width_identity]
  exact mul_one _

theorem area_vanishes (a : Address q) :
    Tendsto (fun n => area ((residual hv).cell a n)) atTop (𝓝 0) := by
  change Tendsto (fun n => area ((family (slots_valid hv) flat).cell (place a) n)) _ _
  simpa only [area_cell, flat, mul_one] using width_tends_zero (slots_valid hv)

theorem residual_diameter (a : Address q) (n : ℕ) :
    Metric.diam ((residual hv).cell a n) = 1 := by
  change Metric.diam ((family (slots_valid hv) flat).cell (place a) n) = 1
  rw [diameter]
  exact max_eq_right ((width_bound (slots_valid hv) n).trans
    (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)))

theorem residual_fails : ¬ (residual hv).Shrinks := by
  intro hs
  obtain ⟨n, h⟩ := (residual hv).uniform_diam hs 1 zero_lt_one
  exact (h n le_rfl (fun i => unitRotation (hv i))).ne (residual_diameter hv _ n)

end Resolution.Planar
