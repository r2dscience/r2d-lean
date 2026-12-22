import R2DPartI.Carry
import R2DPartI.Readings

/-!
# Across-boundary coherence, readability and finite endpoints

Definition 39 has a factorization test independent of dynamics.
The horizon test in A.5 C10 is formalized with loss of resolution at
the limiting reading. The limit of a sequence of count comparisons and
the choice of a readable label are separate inputs. The terminal postulate
concerns a presently realized hierarchy, not an infinite sequence of realized
boundaries. The endpoint model below keeps these domains separate.
-/

set_option autoImplicit false
noncomputable section
open Filter
namespace R2D.PartI.Limits

/-- The subordinate relation is readable from a carried label exactly
when it has the same truth value everywhere in each label's fiber. -/
theorem coherent_iff {X Y : Type} (κ : X → Y) (R : X → Prop) :
    (∃ S : Y → Prop, ∀ x, R x ↔ S (κ x)) ↔
      ∀ x y, κ x = κ y → (R x ↔ R y) := by
  constructor
  · rintro ⟨S, h⟩ x y eq
    rw [h x, h y, eq]
  · intro h
    refine ⟨fun z => ∃ y, κ y = z ∧ R y, ?_⟩
    intro x
    exact ⟨fun hx => ⟨x, rfl, hx⟩, fun ⟨y, hy, hr⟩ => (h y x hy).mp hr⟩

/-- Two readings of the same underlying realizations. -/
structure Resolution (X Y D R : Type) where
  label : X → Y
  distinction : X → D
  recurrence : X → R

namespace Resolution
variable {X Y D R : Type} (q : Resolution X Y D R) (H : ℕ → ℝ)

def distinctionHorizon : Prop :=
  Tendsto H atTop atTop ∧ Carry.Determines q.label q.distinction ∧
    ¬ Carry.Determines q.label q.recurrence

def recurrenceHorizon : Prop :=
  Tendsto H atTop atBot ∧ Carry.Determines q.label q.recurrence ∧
    ¬ Carry.Determines q.label q.distinction

theorem incompatible :
    ¬ (q.distinctionHorizon H ∧ q.recurrenceHorizon H) :=
  fun h => h.1.2.2 h.2.2.1

end Resolution

/-- A family of m-edge comparisons with unit recurrence ratios and
endpoint magnitude exp(f m) realizes exactly the imbalance f m.
This is a family of separate comparisons, with no shared physical scale. -/
theorem imbalance_family (f : ℕ → ℝ) (m : ℕ) :
    Readings.imbalance 1 (Real.exp (f m)) m (fun _ => 1) = f m := by
  simp [Readings.imbalance, abs_of_pos (Real.exp_pos _)]

def both : Resolution (Bool × Bool) (Bool × Bool) Bool Bool :=
  ⟨id, Prod.fst, Prod.snd⟩
def first : Resolution (Bool × Bool) Bool Bool Bool :=
  ⟨Prod.fst, Prod.fst, Prod.snd⟩
def second : Resolution (Bool × Bool) Bool Bool Bool :=
  ⟨Prod.snd, Prod.fst, Prod.snd⟩

/-- Same divergence in each pair of models. A complete label retains
both readings, and the appropriate projection loses exactly one. -/
theorem divergence_insufficient :
    (first.distinctionHorizon (fun n => (n : ℝ)) ∧
      ¬ both.distinctionHorizon (fun n => (n : ℝ))) ∧
    (second.recurrenceHorizon (fun n => -(n : ℝ)) ∧
      ¬ both.recurrenceHorizon (fun n => -(n : ℝ))) := by
  have known (f : Bool × Bool → Bool) : Carry.Determines id f :=
    (Carry.determines_iff _ _).mpr (fun _ _ h => congrArg f h)
  have itself (f : Bool × Bool → Bool) : Carry.Determines f f :=
    (Carry.determines_iff _ _).mpr (fun _ _ h => h)
  refine ⟨⟨⟨tendsto_natCast_atTop_atTop, itself Prod.fst, ?_⟩,
    fun h => h.2.2 (known Prod.snd)⟩,
    ⟨⟨tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop,
      itself Prod.snd, ?_⟩, fun h => h.2.2 (known Prod.fst)⟩⟩
  · intro h
    exact Bool.false_ne_true ((Carry.determines_iff first.label first.recurrence).mp h
      (false, false) (false, true) rfl)
  · intro h
    exact Bool.false_ne_true ((Carry.determines_iff second.label second.distinction).mp h
      (false, false) (true, false) rfl)

/-! ## Definitions 40–41 and the order-theoretic part of Postulate 6 -/

/-- A finite chain is a specific model of the postulated realized limits. -/
def topLevel (height : ℕ) : Fin (height + 1) := Fin.last height

theorem adjacent_above_iff (h : ℕ) (i : Fin (h + 1)) :
    (∃ j : Fin (h + 1), j.val = i.val + 1) ↔ i ≠ topLevel h := by
  simp only [topLevel, Ne, Fin.ext_iff, Fin.val_last]
  constructor
  · rintro ⟨j, hj⟩
    omega
  · intro hi
    exact ⟨⟨i.val + 1, by omega⟩, rfl⟩

theorem no_lower (h : ℕ) : ¬ ∃ i : Fin (h + 1), i.val < (0 : Fin (h + 1)).val :=
  fun ⟨_, hi⟩ => Nat.not_lt_zero _ hi

/-- Openness is an explicit assumption. No claim of physical causal
orientation is inferred from the order of levels or endpoint inequality. -/
theorem open_has_no_closed_reading {M E : Type} (path : ℕ → M) (m : ℕ)
    (openEnd : path m ≠ path 0) (fits : E → Prop) :
    ¬ ∃ e, path m = path 0 ∧ fits e :=
  fun ⟨_, h, _⟩ => openEnd h

end R2D.PartI.Limits
