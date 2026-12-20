import R2DPartI.Boundary
import R2DPartI.Carry
import R2DPartI.Realization

/-!
# Part I, Definitions 22–30 and §3.8.5

Local paths contain readable macrostate labels. A completed return is
tested against the joint family selected by the enclosing occurrence.
-/

set_option autoImplicit false

noncomputable section
namespace R2D.PartI.Returns

variable {M E I : Type}

/-- D22. Direction is part of the interval. -/
structure Interval (M : Type) where
  value : M → M → ℝ
  reverse : ∀ i k, value k i = -value i k

/-- D23. The productive and background components are kept separate. -/
structure Constraint where
  productive : ℝ
  background : ℝ
  nonneg : 0 ≤ productive + background

/-- D24. Only the productive component enters retention. -/
def retained (d : Interval M) (c : Constraint) (i k : M) : ℝ :=
  c.productive * d.value i k

theorem reversal (d : Interval M) (h l : Constraint) (i k : M)
    (same : l.productive = h.productive) :
    retained d l k i = -retained d h i k := by
  unfold retained
  rw [d.reverse i k, same, mul_neg]

/-- D28. Compare both the compatibility relations and the constraints
on the opposed legs of a two-leg closure. -/
def Asymmetric {R : Type} (high low : R) (h l : Constraint) : Prop :=
  high ≠ low ∨ h ≠ l

/-- A change in productive constraint can survive a local return. -/
theorem opposed_retention (d : Interval M) (h l : Constraint) (i k : M) :
    retained d h i k + retained d l k i =
      (h.productive - l.productive) * d.value i k := by
  unfold retained
  rw [d.reverse i k, mul_neg, sub_mul, sub_eq_add_neg]

theorem cancellation_iff (d : Interval M) (h l : Constraint) (i k : M)
    (distinguishable : d.value i k ≠ 0) :
    retained d h i k + retained d l k i = 0 ↔ h.productive = l.productive := by
  rw [opposed_retention, mul_eq_zero, or_iff_left distinguishable, sub_eq_zero]

/-- Failure of retention to cancel certifies different conditions. The
converse is not required, since the background component may vary alone. -/
theorem unequal_retention {R : Type} (high low : R) (d : Interval M)
    (h l : Constraint) (i k : M)
    (hne : retained d l k i ≠ -retained d h i k) :
    Asymmetric high low h l := by
  right
  rintro rfl
  exact hne (reversal d h h i k rfl)

/-- D26. The positions of the path are indexed from zero through length.
Readable steps distinguish adjacent labels. -/
structure Path (M : Type) where
  length : ℕ
  state : Fin (length + 1) → M
  readable : ∀ j : Fin length, state j.castSucc ≠ state j.succ

abbrev Return (M : Type) := {p : Path M // p.state (Fin.last p.length) = p.state 0}

variable {S : I → Type}

/-- D27. The enclosing family admits tuples of peer returns. -/
def IsClosure (D : Carry.Family E I (fun a => Return (S a)))
    (a : I) (r : Return (S a)) : Prop :=
  ∃ e, Carry.Permits D e ⟨a, r⟩

theorem closure_iff (D : Carry.Family E I (fun a => Return (S a)))
    (a : I) (r : Return (S a)) :
    IsClosure D a r ↔ ∃ e w, D e w ∧ w a = r := Iff.rfl

/-- The very same local return is admissible for one enclosing relation
and excluded by another. Both relations have compatible tuples. -/
def roundTrip (b : Bool) : Return Bool :=
  ⟨⟨2, fun j => if j.val = 1 then !b else b, by cases b <;> decide⟩, by cases b <;> rfl⟩

def startsAt (b : Bool) : Carry.Family Unit Bool (fun _ => Return Bool) :=
  fun _ w => ∀ a, (w a).val.state 0 = b

theorem closure_depends_on_relation :
    IsClosure (S := fun _ => Bool) (startsAt false) false (roundTrip false) ∧
    ¬ IsClosure (S := fun _ => Bool) (startsAt true) false (roundTrip false) ∧
    IsClosure (S := fun _ => Bool) (startsAt true) false (roundTrip true) := by
  refine ⟨⟨(), fun _ => roundTrip false, fun _ => rfl, rfl⟩, ?_,
    ⟨(), fun _ => roundTrip true, fun _ => rfl, rfl⟩⟩
  rintro ⟨e, w, hw, heq⟩
  have hu := hw false
  change w false = roundTrip false at heq
  have hproj := congrArg (fun r : Return Bool => r.val.state 0) heq
  exact Bool.false_ne_true (hproj.symm.trans hu)

/-- D25 and D29. Each occurrence of a directed step contributes separately,
including repeated visits to the same pair of states. -/
theorem accumulated_asymmetry (r : Return M) (d : Interval M)
    (c : Fin r.val.length → Constraint) (p : Fin r.val.length → ℝ) :
    (∑ j, Realization.asymmetry (p j)
      (retained d (c j) (r.val.state j.castSucc) (r.val.state j.succ))) =
    Realization.asymmetry (∑ j, p j)
      (∑ j, retained d (c j) (r.val.state j.castSucc) (r.val.state j.succ)) :=
  Finset.sum_sub_distrib

theorem complete_retention (p r : ℝ) :
    Realization.asymmetry p r = 0 ↔ r = p :=
  sub_eq_zero.trans eq_comm

/-- D30. Each slot of the finite domain records a completed closure class.
There is no count of constituent steps here. -/
abbrev Closure (D : Carry.Family E I (fun a => Return (S a))) (a : I) :=
  {r : Return (S a) // IsClosure D a r}

def recurrence {T : Type} [Fintype T]
    {D : Carry.Family E I (fun a => Return (S a))} {a : I}
    (completed : T → Closure D a) (r : Closure D a) : ℕ :=
  fiberCount completed r

theorem recurrence_partition {T : Type} [Fintype T]
    {D : Carry.Family E I (fun a => Return (S a))} {a : I}
    [Fintype (Closure D a)] (completed : T → Closure D a) :
    Fintype.card T = ∑ r, recurrence completed r :=
  partition_count completed

/-- §3.8.5. A count of continuations descends to a carry label exactly
when each alternative has the same count throughout its fiber. -/
theorem continuation_counts {C : I → Type} {A : Type} (D : Carry.Family E I C)
    (ways : Sigma C → A → ℕ) :
    Carry.Determines (Carry.kappa (D := D)) (fun r => ways r.peerEntry) ↔
      ∀ e x y, Carry.Permits D e x → Carry.Permits D e y →
        ∀ a, ways x a = ways y a := by
  rw [Carry.retained_iff]
  exact ⟨fun h e x y hx hy a => congrFun (h e x y hx hy) a,
    fun h e x y hx hy => funext (h e x y hx hy)⟩

end R2D.PartI.Returns
