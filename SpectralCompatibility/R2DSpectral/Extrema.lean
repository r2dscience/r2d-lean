import R2DSpectral.Bounds

/-!
# The two operational formulae

Each certificate consists solely of an exact comparison in one finite
enclosure, and a price calculated from its reference labels. A separate
global system witnesses each endpoint. No assertion that all prices in
the interval occur is needed, nor is agreement between systems assumed.
-/

namespace R2DSpectral.Extrema
open Whole Bounds Penalty Extension

noncomputable section
variable {ι T : Type*} [Preorder ι] [Fintype T]
    {L Ω : ι → Type*} [∀ i, Fintype (L i)] [∀ i, TopologicalSpace (Ω i)]
    {A : ∀ i, Stage T (L i) (Ω i)} (D : Tower A)

/-- Project a coherent family onto one target without discarding any
compatibility condition on the underlying points. -/
def scalar (t : T) : System (fun i => (A i).fiber) ℝ where
  restrict := D.restrict
  restrict_cont := D.restrict_cont
  restrict_id := D.restrict_id
  restrict_comp := D.restrict_comp
  value i x := (A i).price x t
  value_cont i := (continuous_apply t).comp (A i).price_cont
  preserve h x := congrFun (D.preserve h x) t

/-- Net cost per copy of producing the target with an independently
credited output consisting only of shared labels. -/
def production (A : ∀ i, Stage T (L i) (Ω i)) (t : T) : Set ℝ :=
  {u | ∃ i, certificate (A i) t true u}

/-- Net value per copy recovered in shared labels, after deducting the
other references supplied alongside the target. -/
def recovery (A : ∀ i, Stage T (L i) (Ω i)) (t : T) : Set ℝ :=
  {v | ∃ i, certificate (A i) t false (-v)}

variable [Nonempty ι] [IsDirected ι (· ≤ ·)] [∀ i, T2Space (Ω i)]
  [∀ i, CompactSpace (Ω i)] [∀ i, Nonempty (A i).fiber] [∀ i, Nonempty (L i)]

local instance compactFiber (i : ι) : CompactSpace (A i).fiber :=
  (A i).fiber_compact

/-- Strict bounds above the global maximum are certified at finite cost. -/
theorem above (t : T) {R : ℝ} :
    sSup (scalar D t).values < R ↔ ∃ u ∈ production A t, u < R := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (scalar D t).upper_strict.mp h
    obtain ⟨u,hu,hc⟩ := sharp (A i) t true R hi
    exact ⟨u, ⟨i,hc⟩, hu⟩
  · rintro ⟨u,⟨i,hc⟩,hu⟩
    apply (scalar D t).upper_strict.mpr
    exact ⟨i, fun x => (sound _ hc x).trans_lt hu⟩

/-- Strict bounds below the global minimum have the reverse certificates. -/
theorem below (t : T) {R : ℝ} :
    R < sInf (scalar D t).values ↔ ∃ v ∈ recovery A t, R < v := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (scalar D t).lower_strict.mp h
    obtain ⟨u,hu,hc⟩ := sharp (A i) t false (-R) fun x => neg_lt_neg (hi x)
    exact ⟨-u, ⟨i,by simpa using hc⟩, by linarith⟩
  · rintro ⟨v,⟨i,hc⟩,hv⟩
    apply (scalar D t).lower_strict.mpr
    exact ⟨i, fun x => hv.trans_le (neg_le_neg_iff.mp (sound _ hc x))⟩

/-- Theorem 2, upper formula. The greatest compatible price equals the
infimum of production costs over all finite enclosures. -/
theorem upper_formula (t : T) :
    sSup (scalar D t).values = sInf (production A t) := by
  let M := sSup (scalar D t).values
  have hb : M ∈ lowerBounds (production A t) := by
    intro u hu
    exact le_of_not_gt fun h => (lt_irrefl M) ((above D t).mpr ⟨u,hu,h⟩)
  obtain ⟨u,hu,_⟩ := (above D t).mp (show M < M + 1 by linarith)
  refine le_antisymm (le_csInf ⟨u,hu⟩ hb) (le_of_forall_gt_imp_ge_of_dense ?_)
  intro r hr
  obtain ⟨v,hv,hle⟩ := (above D t).mp hr
  exact (csInf_le ⟨M,hb⟩ hv).trans hle.le

/-- Theorem 2, lower formula. The least compatible price equals the
supremum of recovery values over all finite enclosures. -/
theorem lower_formula (t : T) :
    sInf (scalar D t).values = sSup (recovery A t) := by
  let m := sInf (scalar D t).values
  have hb : m ∈ upperBounds (recovery A t) := by
    intro v hv
    exact le_of_not_gt fun h => (lt_irrefl m) ((below D t).mpr ⟨v,hv,h⟩)
  obtain ⟨v,hv,_⟩ := (below D t).mp (show m - 1 < m by linarith)
  refine le_antisymm (le_of_forall_lt_imp_le_of_dense ?_) (csSup_le ⟨v,hv⟩ hb)
  intro r hr
  obtain ⟨w,hw,hle⟩ := (below D t).mp hr
  exact hle.le.trans (le_csSup ⟨m,hb⟩ hw)

/-- The exact uniqueness test, expressed entirely in terms of comparison
costs. It does not postulate that the two limits coincide. -/
theorem unique_iff (t : T) :
    (scalar D t).values.Subsingleton ↔ sInf (production A t) = sSup (recovery A t) := by
  rw [← upper_formula D, ← lower_formula D, (scalar D t).unique_iff]

end
end R2DSpectral.Extrema
