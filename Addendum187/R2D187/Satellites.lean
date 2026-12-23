import R2D187.Mandelbrot
import R2D187.Wakes
import R2D187.Records
import R2D187.Topology
import R2D187.Omissions

/-!
# Application to the quadratic parameter plane

This file lists the geometric inputs for a family of satellite copies.
It derives compactness of the copies from tuning, disjointness from wakes,
and the conclusions of Addendum 187 from these facts and a diameter estimate.
No construction of the tuning maps, rays or diameter estimate is assumed
by the Lean environment. They are hypotheses of the application theorems.
-/

namespace R2D187.Mandelbrot

open Cardinal

variable {q : ℕ → ℕ}

/-- Geometric input for a prescribed schedule. The map at depth zero can
be the subtype inclusion. At positive depths it is supplied by tuning.
Sibling wake data are required only for the first differing choice. -/
structure SatelliteData (q : ℕ → ℕ) where
  cell : Address q → ℕ → Set ℂ
  root : ∀ a, cell a 0 = locus
  byPrefix : ∀ {a b n}, Agree n a b → cell a n = cell b n
  nested : ∀ a n, cell a (n+1) ⊆ cell a n
  tuning : ∀ a n, ∃ f : locus → ℂ, Continuous f ∧ Function.Injective f ∧ cell a n = Set.range f
  wakes : ∀ {a b n}, Agree n a b → a n ≠ b n →
    ∃ H U V p r, Wake locus H (cell a (n+1)) U p ∧
      Wake locus H (cell b (n+1)) V r ∧ p ≠ r

namespace SatelliteData

variable (S : SatelliteData q)

/-- A finite copy still has the cardinality of the entire locus. -/
theorem copy_card (a : Address q) (n : ℕ) : #(S.cell a n) = #ℝ := by
  obtain ⟨f, _, hi, eq⟩ := S.tuning a n
  rw [eq, mk_range_eq f hi, locus_card]

theorem copy_compact (a : Address q) (n : ℕ) : IsCompact (S.cell a n) := by
  obtain ⟨f, hc, _, eq⟩ := S.tuning a n
  letI : CompactSpace locus := isCompact_iff_compactSpace.mp locus_compact
  rw [eq]
  exact isCompact_range hc

theorem copy_nonempty (a : Address q) (n : ℕ) : (S.cell a n).Nonempty := by
  obtain ⟨f, _, _, eq⟩ := S.tuning a n
  obtain ⟨z, hz⟩ := locus_nonempty
  exact ⟨f ⟨z,hz⟩, eq.symm ▸ Set.mem_range_self (⟨z,hz⟩ : locus)⟩

/-- No shrinking input occurs in this construction. -/
noncomputable def family : Family q ℂ :=
  Nest.ofWakes locus S.cell S.byPrefix S.nested S.copy_compact S.copy_nonempty S.wakes

/-- The planar cardinality conclusion precedes the diameter estimate. -/
theorem continuum_before_shrinking (hu : ∀ m, ∃ i, m < q i) (a : Address q) (k : ℕ) :
    #(AtPrefix S.family a k) = #ℝ :=
  planar_continuum a S.family hu k

/-- Under the external record estimate this parameter lies in the actual
bounded-orbit locus and is uniquely specified by all the cells. -/
theorem unique_parameter (hu : ∀ m, ∃ i, m < q i) (h : RecordEstimate S.family)
    (a : Address q) : ∃! c : ℂ, c ∈ locus ∧ ∀ n, c ∈ S.cell a n := by
  have hs := shrinks_of_records S.family hu h
  have hx : ∀ n, S.family.point a ∈ S.cell a n := S.family.point_mem a
  exact ⟨S.family.point a, ⟨S.root a ▸ hx 0, hx⟩,
    fun _ hm => S.family.unique hs a hm.2⟩

/-- Concrete form of Corollary 187.3. Count complex parameters with bounded
critical orbit realizing every retained choice, including the infinite tail. -/
theorem corollary187_3 (hu : ∀ m, ∃ i, m < q i) (h : RecordEstimate S.family)
    (a : Address q) (j : ℕ) :
    Nat.card {c : ℂ | c ∈ locus ∧ ∃ b : Address q, (∀ i, i ≠ j → b i = a i) ∧
      ∀ n, c ∈ S.cell b n} = Nat.totient (q j) := by
  have eq : {c : ℂ | c ∈ locus ∧ ∃ b : Address q, (∀ i, i ≠ j → b i = a i) ∧
      ∀ n, c ∈ S.cell b n} = Candidates S.family a {j} := by
    ext c
    constructor
    · exact fun h' => h'.2
    · rintro ⟨b, hb, hx⟩
      have hc : c ∈ S.cell b 0 := hx 0
      exact ⟨S.root b ▸ hc, b, hb, hx⟩
  rw [eq]
  exact R2D187.corollary187_3 S.family a (shrinks_of_records S.family hu h) j

end SatelliteData
end R2D187.Mandelbrot
