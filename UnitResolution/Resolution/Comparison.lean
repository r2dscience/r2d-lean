import Resolution.EqualArea
import Resolution.Counts
import Resolution.Reading
import Resolution.Dichotomy

/-!
# The same replacement counts, two different answers about individual points

Both constructions start from the same square. They agree on all labeled
cell incidences, projections onto earlier labels and all finite rectangular
areas. The full vertical side of one survives at every depth.
-/

noncomputable section
namespace Resolution.Planar

open R2D187 Strips Set Filter Topology Cardinal
variable {q : ℕ → ℕ} {X : Type} [MetricSpace X]

/-- Two cells have a common realization precisely when their shared
initial choices agree. This includes comparisons across unequal depths. -/
theorem overlap_iff (N : Family q X) (a b : Address q) (n m : ℕ) :
    (N.cell a n ∩ N.cell b m).Nonempty ↔ Agree (min n m) a b := by
  constructor
  · rintro ⟨x,hx,hy⟩
    exact N.agree_of_mem (antitone_nat_of_succ_le (N.nested a) (min_le_left n m) hx)
      (antitone_nat_of_succ_le (N.nested b) (min_le_right n m) hy)
  · intro h
    rcases le_total n m with le | le
    · rw [min_eq_left le] at h
      rw [N.prefix h]
      exact ⟨N.point b,N.point_mem b n,N.point_mem b m⟩
    · rw [min_eq_right le] at h
      rw [← N.prefix h]
      exact ⟨N.point a,N.point_mem a n,N.point_mem a m⟩

/-- Same tree of finite tests, including their joint compatibility across
depths and the area of every labeled rectangle. -/
def data (N : Family q Plane) :=
  ((fun (a b : Address q) (n m : ℕ) => (N.cell a n ∩ N.cell b m).Nonempty),
   fun (a : Address q) (n : ℕ) => area (N.cell a n))

/-- A geometric strengthening of the abstract compact nest. -/
def Rectangular (N : Family q Plane) : Prop :=
  (∀ a, N.cell a 0 = square) ∧
  ∀ a n, IsConnected (N.cell a n) ∧ Convex ℝ (N.cell a n) ∧
    N.cell a (n+1) ⊂ N.cell a n ∧
    (∃ f : square → Plane, Continuous f ∧ Function.Injective f ∧ N.cell a n = range f) ∧
    ∃ x w h : ℝ, 0 < w ∧ 0 < h ∧ N.cell a n = Icc x (x+w) ×ˢ Icc 0 h

variable (hv : ∀ i, 2 ≤ q i)

theorem resolving_rectangles : Rectangular (resolving hv) :=
  ⟨root hv thin, fun a n => ⟨connected hv thin a n, convex hv thin a n,
    strict hv thin a n, tuning hv thin a n, left a n, width q n, thin.value n,
    width_pos hv n, thin.pos n, rfl⟩⟩

theorem residual_rectangles : Rectangular (residual hv) :=
  ⟨fun a => root (slots_valid hv) flat (place a), fun a n =>
    ⟨connected (slots_valid hv) flat (place a) n, convex (slots_valid hv) flat (place a) n,
      strict (slots_valid hv) flat (place a) n, tuning (slots_valid hv) flat (place a) n,
      left (place a) n, width (slots q) n, flat.value n, width_pos (slots_valid hv) n,
      flat.pos n, rfl⟩⟩

theorem same_data : data (residual hv) = data (resolving hv) := by
  apply Prod.ext
  · funext a b n m
    exact propext ((overlap_iff _ a b n m).trans (overlap_iff _ a b n m).symm)
  · funext a n
    exact equal_area hv a n

/-- Every retained record in this second family leaves an entire vertical interval. -/
theorem residual_segment (a : Address q) :
    ∃ x : ℝ, units (residual hv) Joint.parameter a ∅ = {x} ×ˢ Icc 0 1 := by
  rw [complete_parameters]
  exact ⟨_, Strips.intersection (slots_valid hv) flat (place a)
    (show Tendsto flat.value atTop (𝓝 1) from tendsto_const_nhds)⟩

theorem residual_continuum (a : Address q) :
    #(units (residual hv) Joint.parameter a ∅) = #ℝ := by
  obtain ⟨x,hx⟩ := residual_segment hv a
  rw [hx, mk_congr (Equiv.Set.prod {x} (Icc (0:ℝ) 1)), mk_prod]
  simp only [lift_id, mk_singleton, one_mul, mk_Icc_real (by norm_num : (0:ℝ) < 1), mk_real]

/-- The horizontal reading is an exact unit of the record. -/
theorem horizontal_resolves : Resolves (residual hv) Prod.fst := by
  apply (resolves_iff_one _ _ continuous_fst).mpr
  intro a
  obtain ⟨x,hx⟩ := residual_segment hv a
  rw [complete_parameters] at hx
  rw [reading_eq, hx]
  refine ⟨x, ⟨(x,0), ⟨rfl,le_rfl,zero_le_one⟩,rfl⟩, ?_⟩
  rintro y ⟨p, hp, rfl⟩
  exact hp.1

/-- With the same cells and the same record the vertical reading is unresolved. -/
theorem vertical_unresolved : ¬ Resolves (residual hv) Prod.snd := by
  intro h
  let a := fun i => unitRotation (hv i)
  obtain ⟨x,hx⟩ := residual_segment hv a
  rw [complete_parameters] at hx
  have eq := (determines_reading _ _).mp (determines_of_resolves _ _ h) a
  rw [hx] at eq
  exact zero_ne_one (eq (x,0) ⟨rfl, le_rfl, zero_le_one⟩ (x,1) ⟨rfl, zero_le_one, le_rfl⟩)

include hv in
/-- Identical schedules, replacement incidence and finite areas. Opposite
answers for the demand that every record determine one individual point. -/
theorem independent :
    ∃ N M : Family q Plane, Rectangular N ∧ Rectangular M ∧ data N = data M ∧
      (∀ a, Tendsto (fun n => area (N.cell a n)) atTop (𝓝 0)) ∧
      ¬ N.Shrinks ∧ M.Shrinks :=
  ⟨residual hv, resolving hv, residual_rectangles hv, resolving_rectangles hv, same_data hv,
    area_vanishes hv, residual_fails hv, thin_shrinks hv⟩

include hv in
/-- There is no criterion on this data alone for geometric shrinking,
even with all of the indicated geometric regularity. -/
theorem no_decision :
    ¬ ∃ P : ((Address q → Address q → ℕ → ℕ → Prop) × (Address q → ℕ → ℝ)) → Prop,
      ∀ N : Family q Plane, Rectangular N → (P (data N) ↔ N.Shrinks) := by
  rintro ⟨P, spec⟩
  obtain ⟨N,M,hN,hM,e,_,no,yes⟩ := independent hv
  exact no ((spec _ hN).mp (e.symm ▸ (spec _ hM).mpr yes))

end Resolution.Planar
