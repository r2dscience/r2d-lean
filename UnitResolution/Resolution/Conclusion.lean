import Resolution.Comparison
import Resolution.Packing
import Resolution.Analytic
import R2D187.Satellites

/-!
# What counts as one in the satellite comparison

The three counts below use exactly the same compatible joint realizations.
The extra implication for individual parameters uses explicit analysis.
-/

namespace Resolution
open R2D187 Set Cardinal

variable {q : ℕ → ℕ} {X : Type} [MetricSpace X] (N : Family q X)

/-- Count one connected component of the fixed-schedule locus as one unit. -/
def componentUnit (p : Joint N) : Set X :=
  connectedComponentIn (limitLocus N) p.parameter

theorem component_count (hc : ∀ a n, IsConnected (N.cell a n)) (a : Address q) (j : ℕ) :
    Nat.card (units N (componentUnit N) a {j}) = (q j).totient := by
  have e : componentUnit N = whole N := funext fun p => (whole_is_component N hc p).symm
  rw [e, one_omission_wholes]

/-- The step from one component to one parameter. No uniform bound on
the number of potential parameters per record is required. -/
theorem one_of_countable (hc : ∀ a n, IsConnected (N.cell a n))
    (h : ∀ a, (units N Joint.parameter a ∅).Countable) :
    ∀ a, ∃! x, x ∈ units N Joint.parameter a ∅ := by
  rw [one_parameter_iff, shrinks_iff_countable_fibers N hc]
  simpa only [complete_parameters] using h

/-- One missing index is enough to test every branch if all remaining
turns range over all their legal values. -/
theorem point_count_iff (hc : ∀ a n, IsConnected (N.cell a n)) (j : ℕ) :
    (∀ a, #(units N Joint.parameter a {j}) = ((q j).totient : Cardinal)) ↔ N.Shrinks := by
  simp only [parameter_units]
  exact (shrinks_iff_corollary N hc j).symm

/-- Compare three counting conventions for a single set of allowed completions. -/
theorem three_counts (P : Family q ℂ) (hc : ∀ a n, IsConnected (P.cell a n))
    (a : Address q) (j : ℕ) :
    units P (periods P) a {j} = {period q} ∧
    Nat.card (units P (componentUnit P) a {j}) = (q j).totient ∧
    (#(units P Joint.parameter a {j}) = ((q j).totient : Cardinal) ∨
      #(units P Joint.parameter a {j}) = #ℝ) := by
  refine ⟨period_units P a _, component_count P hc a j, ?_⟩
  rw [parameter_units]
  exact planar_one_omission_dichotomy P a hc j

/-- Distinctness at genuine splits needs a geometric scale to bound what
a succession of replacements can leave unresolved. -/
theorem point_iff_splitLoss (hu : ∀ m, ∃ i, m < q i) :
    (∀ a, ∃! x, x ∈ units N Joint.parameter a ∅) ↔ SplitLoss N :=
  (one_parameter_iff N).trans
    (shrinks_iff_splitLoss N ((infinitely_many_signs hu 0).mono fun _ hi => hi.2))

namespace Application

open R2D187.Mandelbrot

variable (S : SatelliteData q) {θ C : ℝ} {p₀ : ℕ}

/-- For a nested family starting at the quadratic bounded-orbit locus,
the two analytic alternatives imply that identifying a whole and identifying
an individual parameter agree. The orbit bound follows from root membership. -/
theorem one_complex_parameter (hu : ∀ m, ∃ i, m < q i)
    (bounds : Analytic.JaswalBounds S.family θ C p₀) (a : Address q) :
    ∃! c : ℂ, (∀ n, ‖orbit c n‖ ≤ 2) ∧ c ∈ units S.family Joint.parameter a ∅ := by
  simp only [← Mandelbrot.mem_iff, complete_parameters, fiber, mem_iInter]
  exact S.unique_parameter hu (Analytic.record_estimate S.family bounds) a

theorem equal_counts (hu : ∀ m, ∃ i, m < q i)
    (bounds : Analytic.JaswalBounds S.family θ C p₀) (a : Address q) (j : ℕ) :
    Nat.card (units S.family Joint.parameter a {j}) =
    Nat.card (units S.family (whole S.family) a {j}) := by
  rw [parameter_units, one_omission_wholes]
  exact R2D187.corollary187_3 S.family a (Analytic.shrinks S.family hu bounds) j

end Application

end Resolution
