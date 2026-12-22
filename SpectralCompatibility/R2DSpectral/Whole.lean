import R2DSpectral.Joint
import R2DSpectral.Extension
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Whole-system projection of joint spectral prices

For each enclosure the target coordinates and the binary label coordinates
belong to the *same* joint image. Calibration cuts out a closed subspace
of the local spectrum. The logarithmic prices are invariant under the
power normalization used when restricting to smaller enclosures.

The inputs specify local spectra, exact conversion permissions, scale,
and the restriction maps. Existence of a global system realizing the
proposed values is not assumed. The projection theorem obtains it from
the simultaneous finite tests.
-/

namespace R2DSpectral.Whole

open Joint

noncomputable section

universe u v w z

/-- One enclosure before calibration. The finite list of targets has index type
T, the reference labels have index type L, and Ω indexes the local spectral
points. A comparison has its input on the left. -/
structure Stage (T : Type u) (L : Type v) (Ω : Type w)
    [Fintype T] [Fintype L] [TopologicalSpace Ω] where
  scale : ℝ
  scale_pos : 0 < scale
  width : L → ℝ
  point : Ω → T ⊕ L → ℝ
  point_cont : Continuous point
  point_pos : ∀ x j, 0 < point x j
  arrow : Expr (T ⊕ L) → Expr (T ⊕ L) → Prop
  sound : ∀ p q, arrow p q → ∀ x, q.eval (point x) ≤ p.eval (point x)
  strict : ∀ p q, (∀ x, 0 < q.eval (point x) ∧ q.eval (point x) < p.eval (point x)) →
    ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, 0 < n → arrow (.mul (.lit k) (.pow p n)) (.pow q n)

namespace Stage

variable {T : Type u} {L : Type v} {Ω : Type w}
    [Fintype T] [Fintype L] [TopologicalSpace Ω] (A : Stage T L Ω)

/-- The proposed expression values use a common scale for the entire list.
The target prices are proposed and the label widths are prescribed. -/
def proposed (h : T → ℝ) : T ⊕ L → ℝ
  | .inl t => (2 : ℝ) ^ (h t / A.scale)
  | .inr l => (2 : ℝ) ^ (A.width l / A.scale)

/-- Local points satisfying all reference comparisons at once. -/
def fiber : Set Ω :=
  {x | ∀ l, A.point x (.inr l) = (2 : ℝ) ^ (A.width l / A.scale)}

theorem fiber_closed : IsClosed A.fiber := by
  rw [fiber, Set.setOf_forall]
  exact isClosed_iInter fun l =>
    isClosed_eq ((continuous_apply (Sum.inr l)).comp A.point_cont) continuous_const

theorem fiber_compact [CompactSpace Ω] : CompactSpace A.fiber :=
  isCompact_iff_compactSpace.mp A.fiber_closed.isCompact

/-- A point in the calibrated fiber supplies a list of logarithmic prices. -/
def price (x : A.fiber) (t : T) : ℝ := A.scale * Real.logb 2 (A.point x.val (.inl t))

theorem price_cont : Continuous A.price := by
  refine continuous_pi fun t => continuous_const.mul ?_
  have hc : Continuous (fun x : A.fiber => A.point x.val (.inl t)) :=
    (continuous_apply (Sum.inl t)).comp (A.point_cont.comp continuous_subtype_val)
  exact Real.continuous_logb'.comp (hc.subtype_mk fun x => A.point_pos x.val (.inl t))

/-- Passing back to the exponential coordinate recovers every target and
every reference label at this very same point. -/
theorem proposed_price (x : A.fiber) : A.proposed (A.price x) = A.point x.val := by
  funext j
  cases j with
  | inl t =>
    rw [proposed, price, mul_div_cancel_left₀ _ A.scale_pos.ne']
    exact Real.rpow_logb (by norm_num) (by norm_num) (A.point_pos _ _)
  | inr l => exact (x.property l).symm

/-- The uncalibrated joint image already encodes the exact calibration test. -/
theorem price_iff (h : T → ℝ) :
    (∃ x : A.fiber, A.price x = h) ↔ A.proposed h ∈ Set.range A.point := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, (A.proposed_price x).symm⟩
  · rintro ⟨x, hx⟩
    have hx' : x ∈ A.fiber := fun l => congrFun hx (.inr l)
    refine ⟨⟨x, hx'⟩, ?_⟩
    funext t
    change A.scale * Real.logb 2 (A.point x (.inl t)) = h t
    rw [hx, proposed, Real.logb_rpow (by norm_num) (by norm_num),
      mul_div_cancel₀ _ A.scale_pos.ne']

/-- Every comparison must be evaluated with the proposed target and
reference values together. -/
def passes (h : T → ℝ) : Prop :=
  ∀ p q, A.arrow p q → q.eval (A.proposed h) ≤ p.eval (A.proposed h)

/-- Application of the polynomial test to a calibrated logarithmic tuple. -/
theorem local_projection [CompactSpace Ω] (h : T → ℝ) :
    (∃ x : A.fiber, A.price x = h) ↔ A.passes h := by
  rw [A.price_iff]
  refine Joint.finite_projection (isCompact_range A.point_cont) ?_ A.arrow ?_ ?_ _ ?_
  · rintro _ ⟨x, rfl⟩ j
    exact (A.point_pos x j).le
  · rintro p q hcomp _ ⟨x, rfl⟩
    exact A.sound p q hcomp x
  · intro p q hlt
    exact A.strict p q fun x => hlt _ ⟨x, rfl⟩
  · rintro (t | l) <;> exact (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le

end Stage

/-- A directed system of enclosures, with restrictions between the calibrated
fibers. Normalization concerns the ordinary spectral values, before taking
logarithms. The maps need not be surjective. -/
structure Tower {ι : Type z} [Preorder ι] {T : Type u} [Fintype T]
    {L : ι → Type v} [∀ i, Fintype (L i)] {Ω : ι → Type w}
    [∀ i, TopologicalSpace (Ω i)] (A : ∀ i, Stage T (L i) (Ω i)) where
  restrict : ∀ {i j : ι}, i ≤ j → (A j).fiber → (A i).fiber
  restrict_cont : ∀ {i j : ι} (h : i ≤ j), Continuous (restrict h)
  restrict_id : ∀ {i : ι} (x : (A i).fiber), restrict (le_refl i) x = x
  restrict_comp : ∀ {i j k : ι} (h : i ≤ j) (g : j ≤ k) (x : (A k).fiber),
    restrict h (restrict g x) = restrict (h.trans g) x
  normalize : ∀ {i j : ι} (h : i ≤ j) (x : (A j).fiber) (t : T),
    (A i).point (restrict h x).val (.inl t) =
      (A j).point x.val (.inl t) ^ ((A j).scale / (A i).scale)

namespace Tower

variable {ι : Type z} [Preorder ι] {T : Type u} [Fintype T]
    {L : ι → Type v} [∀ i, Fintype (L i)] {Ω : ι → Type w}
    [∀ i, TopologicalSpace (Ω i)] {A : ∀ i, Stage T (L i) (Ω i)} (D : Tower A)

theorem preserve {i j : ι} (h : i ≤ j) (x : (A j).fiber) :
    (A i).price (D.restrict h x) = (A j).price x := by
  funext t
  rw [Stage.price, Stage.price, D.normalize h x t,
    Real.logb_rpow_eq_mul_logb_of_pos ((A j).point_pos x.val _), ← mul_assoc,
    mul_div_cancel₀ _ (A i).scale_pos.ne']

/-- Price system with continuity and invariance derived from the raw readings. -/
def system : Extension.System (fun i => (A i).fiber) (T → ℝ) where
  restrict := D.restrict
  restrict_cont := D.restrict_cont
  restrict_id := D.restrict_id
  restrict_comp := D.restrict_comp
  value i := (A i).price
  value_cont i := (A i).price_cont
  preserve := D.preserve

variable [Nonempty ι] [IsDirected ι (· ≤ ·)] [∀ i, T2Space (Ω i)]
    [∀ i, CompactSpace (Ω i)]

/-- Theorem 1. One coherent family realizes all the proposed prices exactly
when every permitted finite comparison in every enclosure respects them. -/
theorem projection (h : T → ℝ) :
    h ∈ D.system.values ↔ ∀ i, (A i).passes h := by
  letI : ∀ i, CompactSpace (A i).fiber := fun i => (A i).fiber_compact
  rw [D.system.mem_values_iff]
  exact forall_congr' fun i => (A i).local_projection h

/-- A single violated comparison in one enclosure witnesses failure of
global compatibility. The witness can involve several target prices. -/
theorem exclusion (h : T → ℝ) :
    h ∉ D.system.values ↔
      ∃ i p q, (A i).arrow p q ∧
        p.eval ((A i).proposed h) < q.eval ((A i).proposed h) := by
  rw [D.projection h]
  simp only [Stage.passes, not_forall, not_le, exists_prop]

end Tower

end

end R2DSpectral.Whole
