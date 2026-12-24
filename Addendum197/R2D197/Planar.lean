import R2D197.Sweep
import Mathlib.Topology.Instances.Rat

/-!
# The planar correspondence in Proposition 197.4

The negative dot product is the part of (197.23) that determines the order,
once the common offset and positive factor have been removed. The result
compares two families of order relations without interpreting either as a clock.
-/

namespace R2D197.Planar

open Sweep

variable {ι : Type*} (p q : ι → ℚ)

/-- Negative dot product at the rational point labelled i. -/
def projection (z : ℝ × ℝ) (i : ι) : ℝ := -(z.1 * (p i : ℝ) + z.2 * (q i : ℝ))

/-- All strict rankings from coefficient pairs in the open disk of radius c. -/
def diskOrders (c : ℝ) : Set (Finset (ι × ι)) :=
  {R | ∃ a b : ℝ, a ^ 2 + b ^ 2 < c ^ 2 ∧ Function.Injective (projection p q (a, b)) ∧
    ∀ i j, (i, j) ∈ R ↔ projection p q (a, b) i < projection p q (a, b) j}

/-- Preserving every strict comparison preserves the entire ranking. -/
theorem transport_order {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : ι → α} {g : ι → β} {R : Finset (ι × ι)} (hf : Function.Injective f)
    (hr : ∀ i j, (i, j) ∈ R ↔ f i < f j) (h : ∀ i j, (i, j) ∈ R → g i < g j) :
    Function.Injective g ∧ ∀ i j, (i, j) ∈ R ↔ g i < g j := by
  have step (i j : ι) (hij : f i < f j) := h i j ((hr i j).mpr hij)
  constructor
  · intro i j he
    apply hf
    exact le_antisymm (le_of_not_gt fun hji => (step j i hji).ne he.symm)
      (le_of_not_gt fun hij => (step i j hij).ne he)
  · intro i j
    refine ⟨h i j, fun hij => (hr i j).mpr ?_⟩
    rcases lt_trichotomy (f i) (f j) with hlt | he | hgt
    · exact hlt
    · exact (hij.ne (congrArg g (hf he))).elim
    · exact (not_lt_of_gt hij (step j i hgt)).elim

/-- A positive rescaling fits any direction strictly inside the disk. -/
theorem small_scale (x y : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ t : ℝ, 0 < t ∧ (-t * x) ^ 2 + (-t * y) ^ 2 < c ^ 2 := by
  let d := x ^ 2 + y ^ 2 + 1
  have hd : 0 < d := by
    unfold d
    linarith [sq_nonneg x, sq_nonneg y]
  have hsq : x ^ 2 + y ^ 2 < d ^ 2 := by
    unfold d
    nlinarith [sq_nonneg (x ^ 2 + y ^ 2), sq_nonneg x, sq_nonneg y]
  let t := c / d
  have ht : 0 < t := div_pos hc hd
  refine ⟨t, ht, ?_⟩
  calc
    _ = t ^ 2 * (x ^ 2 + y ^ 2) := by ring
    _ < t ^ 2 * d ^ 2 := mul_lt_mul_of_pos_left hsq (sq_pos_of_pos ht)
    _ = c ^ 2 := by rw [← mul_pow, show t * d = c from div_mul_cancel₀ c hd.ne']

/-- Every finite family of strict comparisons persists at some rational pair. -/
theorem rational_witness (R : Finset (ι × ι)) (z : ℝ × ℝ)
    (hz : ∀ i j, (i, j) ∈ R → projection p q z i < projection p q z j) :
    ∃ x y : ℚ, ∀ i j, (i, j) ∈ R →
      projection p q (x, y) i < projection p q (x, y) j := by
  let U (e : ι × ι) := {w : ℝ × ℝ | projection p q w e.1 < projection p q w e.2}
  have cont (i : ι) : Continuous (fun w => projection p q w i) :=
    ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)).neg
  have ho : IsOpen (⋂ e ∈ R, U e) :=
    isOpen_biInter_finset fun e _ => isOpen_lt (cont e.1) (cont e.2)
  have hz' : z ∈ ⋂ e ∈ R, U e := Set.mem_iInter₂.mpr fun e he => hz e.1 e.2 he
  have hd : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  obtain ⟨⟨x, y⟩, hw⟩ := (hd.prodMap hd).exists_mem_open ho ⟨z, hz'⟩
  exact ⟨x, y, fun i j hij => Set.mem_iInter₂.mp hw (i, j) hij⟩

/-- Clearing both denominators multiplies the projection by a positive constant. -/
theorem cleared_score (x y : ℚ) (i : ι) :
    (score p q (-x.num * y.den) (-y.num * x.den) i : ℝ) =
      (x.den : ℝ) * y.den * projection p q (x, y) i := by
  have hx : (x.num : ℝ) = x * (x.den : ℝ) := by
    have hp : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
    exact (div_eq_iff hp.ne').mp (Rat.cast_def x).symm
  have hy : (y.num : ℝ) = y * (y.den : ℝ) := by
    have hp : (0 : ℝ) < y.den := by exact_mod_cast y.den_pos
    exact (div_eq_iff hp.ne').mp (Rat.cast_def y).symm
  unfold score projection
  push_cast
  rw [hx, hy]
  ring

/-- Proposition 197.4. Integer scores and bounded negative real projections
give exactly the same strict orders. Finiteness enters through the relation R. -/
theorem strictOrders_eq_diskOrders {c : ℝ} (hc : 0 < c) :
    strictOrders p q = diskOrders p q c := by
  ext R
  constructor
  · rintro ⟨u, v, hi, hr⟩
    obtain ⟨t, ht, hsmall⟩ := small_scale u v hc
    refine ⟨-t * u, -t * v, hsmall, transport_order hi hr ?_⟩
    have eq (i : ι) :
        projection p q (-t * u, -t * v) i = t * (score p q u v i : ℝ) := by
      unfold projection score
      push_cast
      ring
    intro i j hij
    rw [eq, eq, mul_lt_mul_iff_of_pos_left ht, Rat.cast_lt]
    exact (hr i j).mp hij
  · rintro ⟨a, b, _, hi, hr⟩
    obtain ⟨x, y, hxy⟩ := rational_witness p q R (a, b) fun i j => (hr i j).mp
    have hp : (0 : ℝ) < (x.den : ℝ) * y.den := by
      exact_mod_cast Nat.mul_pos x.den_pos y.den_pos
    refine ⟨-x.num * y.den, -y.num * x.den, transport_order hi hr ?_⟩
    intro i j hij
    apply (Rat.cast_lt (K := ℝ)).mp
    rw [cleared_score, cleared_score, mul_lt_mul_iff_of_pos_left hp]
    exact hxy i j hij

end R2D197.Planar
