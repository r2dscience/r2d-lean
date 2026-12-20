import R2DPartI.Realization
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Occupancy profiles determined by a calibrated set of comparisons

The edge data are a common occurrence log ratio and a common asymmetry.
P2 for one positive reference profile is a hypothesis throughout the
transfer argument. The results constrain other profiles under those same
data. They do not establish P2 independently. Connectivity is undirected
because equality of two local scale factors can be used both ways.
-/

set_option autoImplicit false
noncomputable section
namespace R2D.PartI.ProfileLaw
open Realization

variable {I : Type} {E : I → I → Prop} {τ A : I → I → ℝ} {c d : I → ℝ}

def Connected (E : I → I → Prop) : Prop :=
  ∀ i k, Relation.EqvGen E i k

/-- The transition data are fixed separately on each readable edge. -/
def P2 (E : I → I → Prop) (τ A : I → I → ℝ) (c : I → ℝ) : Prop :=
  ∀ i k, E i k → BiasedOccupancy (Real.log (c k / c i)) (τ i k) (A i k)

def Invariant (E : I → I → Prop) (c d : I → ℝ) : Prop :=
  ∀ i k, E i k → c k / c i = d k / d i

/-- Transfer from a calibrated reference in either direction. -/
theorem transfer_iff (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i)
    (ref : P2 E τ A c) : P2 E τ A d ↔ Invariant E c d := by
  constructor
  · intro h i k e
    apply Real.log_injOn_pos (div_pos (hc k) (hc i)) (div_pos (hd k) (hd i))
    exact (ref i k e).trans (h i k e).symm
  · intro h i k e
    rw [← h i k e]
    exact ref i k e

private theorem edge_iff (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i) (i k : I) :
    c k / c i = d k / d i ↔ d i / c i = d k / c k := by
  rw [div_eq_div_iff (hc i).ne' (hd i).ne', div_eq_div_iff (hc i).ne' (hc k).ne',
    mul_comm (c k)]

/-- An invariant ratio fixes the scale within each entire component. -/
theorem component_iff (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i) :
    Invariant E c d ↔ ∀ i k, Relation.EqvGen E i k → d i / c i = d k / c k := by
  constructor
  · intro h i k path
    induction path with
    | rel i k e => exact (edge_iff hc hd i k).mp (h i k e)
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · intro h i k e
    exact (edge_iff hc hd i k).mpr (h i k (.rel i k e))

/-- Fixing any one readable class calibrates every other class connected to it. -/
theorem anchor (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i)
    (ref : P2 E τ A c) (other : P2 E τ A d)
    {i k : I} (path : Relation.EqvGen E i k) :
    d k = (d i / c i) * c k := by
  have h := (component_iff hc hd).mp ((transfer_iff hc hd ref).mp other) i k path
  rw [h, div_mul_cancel₀ _ (hc k).ne']

/-- On a connected graph the admissible positive profiles are precisely
the positive scalar multiples of one calibrated reference. -/
theorem scale_iff (conn : Connected E) (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i)
    (ref : P2 E τ A c) :
    P2 E τ A d ↔ ∃ r : ℝ, 0 < r ∧ ∀ k, d k = r * c k := by
  constructor
  · intro other
    cases isEmpty_or_nonempty I with
    | inl h => exact ⟨1, one_pos, fun i => (h.false i).elim⟩
    | inr h =>
      obtain ⟨i⟩ := h
      exact ⟨d i / c i, div_pos (hd i) (hc i), fun k => anchor hc hd ref other (conn i k)⟩
  · rintro ⟨r, hr, h⟩
    apply (transfer_iff hc hd ref).mpr
    intro i k _
    rw [h i, h k, mul_div_mul_left _ _ hr.ne']

/-- At fixed total occupancy even the common scale is determined. -/
theorem fixed_total [Fintype I] (conn : Connected E) (hc : ∀ i, 0 < c i)
    (hd : ∀ i, 0 < d i) (ref : P2 E τ A c) (other : P2 E τ A d)
    (same : ∑ i, c i = ∑ i, d i) : c = d := by
  obtain ⟨r, _, h⟩ := (scale_iff conn hc hd ref).mp other
  funext k
  have pos : 0 < ∑ i, c i := Finset.sum_pos (fun i _ => hc i) ⟨k, Finset.mem_univ k⟩
  have eq : 1 * ∑ i, c i = r * ∑ i, c i := by
    rw [one_mul, Finset.mul_sum]
    exact same.trans (Finset.sum_congr rfl (fun i _ => h i))
  rw [h k, ← mul_right_cancel₀ pos.ne' eq, one_mul]

/-- Specialization to finite counts with no rounding of the ratios. -/
theorem fixed_counts [Fintype I] (conn : Connected E) {u v : I → ℕ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (ref : P2 E τ A (fun i => (u i : ℝ))) (other : P2 E τ A (fun i => (v i : ℝ)))
    (same : ∑ i, u i = ∑ i, v i) : u = v := by
  have h := fixed_total conn (fun i => Nat.cast_pos.mpr (hu i))
    (fun i => Nat.cast_pos.mpr (hv i)) ref other (by exact_mod_cast same)
  funext k
  exact Nat.cast_injective (R := ℝ) (congrFun h k)

/-! A pair of disconnected two-class comparisons. Each has occurrence
ratio one and asymmetry ln 2. Their occupied counts change from
(2,4),(2,4) to (1,2),(3,6), both totalling twelve. -/

def edges (i k : Bool × Bool) : Prop := i.1 = k.1 ∧ i.2 = false ∧ k.2 = true

def first (i : Bool × Bool) : ℝ := if i.2 then 4 else 2

def second (i : Bool × Bool) : ℝ :=
  if i.1 then (if i.2 then 6 else 3) else (if i.2 then 2 else 1)

theorem disconnected :
    ¬ Connected edges ∧ (∀ i, 0 < first i) ∧ (∀ i, 0 < second i) ∧
    P2 edges (fun _ _ => 0) (fun _ _ => Real.log 2) first ∧
    P2 edges (fun _ _ => 0) (fun _ _ => Real.log 2) second ∧
    (∑ i, first i) = 12 ∧ (∑ i, second i) = 12 ∧
    ¬ ∃ r : ℝ, ∀ i, second i = r * first i := by
  have separate : ∀ i k, Relation.EqvGen edges i k → i.1 = k.1 := by
    intro i k path
    induction path with
    | rel _ _ e => exact e.1
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  refine ⟨fun conn => Bool.false_ne_true (separate _ _ (conn (false,false) (true,false))),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a,b⟩
    cases b <;> norm_num [first]
  · rintro ⟨a,b⟩
    cases a <;> cases b <;> norm_num [second]
  · intro i k e
    norm_num [BiasedOccupancy, first, e.2.1, e.2.2]
  · intro i k e
    cases h : k.1 <;> norm_num [BiasedOccupancy, second, e.1, e.2.1, e.2.2, h]
  · norm_num [Fintype.sum_prod_type, Fintype.sum_bool, first]
  · norm_num [Fintype.sum_prod_type, Fintype.sum_bool, second]
  · rintro ⟨r, h⟩
    have a := h (false,false)
    have b := h (true,false)
    norm_num [first, second] at a b
    linarith

end R2D.PartI.ProfileLaw
