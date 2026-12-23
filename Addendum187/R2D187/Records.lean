import R2D187.Recovery

/-!
# Two roles of the denominator record

Reading ratios recovers the schedule. Large new maxima also provide a
subsequence along which an external geometric bound suffices for resolution.
-/

namespace R2D187

variable {q : ℕ → ℕ} {X : Type} [MetricSpace X]

/-- The first crossing of any threshold is a strict new maximum. -/
theorem large_record (hu : ∀ m, ∃ i, m < q i) (m : ℕ) :
    ∃ j, m < q j ∧ ∀ i < j, q i < q j := by
  let j := Nat.find (hu m)
  have hj : m < q j := Nat.find_spec (hu m)
  exact ⟨j, hj, fun i hi => lt_of_le_of_lt (le_of_not_gt (Nat.find_min (hu m) hi)) hj⟩

/-- A geometric bound along record denominators only. The threshold may depend
on both the branch and the precision. A turn at index j selects depth j+1. -/
def RecordEstimate (N : Family q X) : Prop :=
  ∀ a, ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ j, B < q j → (∀ i < j, q i < q j) →
    Metric.diam (N.cell a (j + 1)) < ε

theorem shrinks_of_records (N : Family q X) (hu : ∀ m, ∃ i, m < q i)
    (h : RecordEstimate N) : N.Shrinks := by
  intro a ε hε
  obtain ⟨B, hB⟩ := h a ε hε
  obtain ⟨j, hj, hmax⟩ := large_record hu B
  exact ⟨j + 1, fun _ hx _ hy =>
    (Metric.dist_le_diam_of_mem (N.compact a (j+1)).isBounded hx hy).trans_lt (hB j hj hmax)⟩

/-- Start with the periods P and observed numerators, allowing all valid
schedules. No separation or compactness is required of the other schedules. -/
def FromPeriods (cell : (r : ℕ → ℕ) → Address r → ℕ → Set X)
    (P digits : ℕ → ℕ) (U : Set ℕ) : Set X :=
  {x | ∃ r : ℕ → ℕ, (∀ i, 2 ≤ r i) ∧ period r = P ∧
    ∃ b : Address r, (∀ i, i ∉ U → (b i).val.val = digits i) ∧ ∀ n, x ∈ cell r b n}

/-- Recovering the schedule by period ratios gives precisely the fixed-schedule
candidate set. The equality of numerators then gives equality of turns. -/
theorem fromPeriods_eq (cell : (r : ℕ → ℕ) → Address r → ℕ → Set X)
    (N : Family q X) (hc : cell q = N.cell) (hv : ∀ i, 2 ≤ q i)
    (a : Address q) (U : Set ℕ) :
    FromPeriods cell (period q) (fun i => (a i).val.val) U = Candidates N a U := by
  ext x
  constructor
  · rintro ⟨r, hr, he, b, hb, hx⟩
    have e := period_injective hr hv he
    subst r
    rw [hc] at hx
    exact ⟨b, fun i hi => Subtype.ext (Fin.ext (hb i hi)), hx⟩
  · rintro ⟨b, hb, hx⟩
    refine ⟨q, hv, rfl, b, fun i hi => ?_, hc.symm ▸ hx⟩
    rw [hb i hi]

/-- Corollary 187.3 phrased directly in terms of the observed period sequence.
The erased denominator can itself be read as the quotient of successive periods. -/
theorem corollary187_3_periods (cell : (r : ℕ → ℕ) → Address r → ℕ → Set X)
    (N : Family q X) (hc : cell q = N.cell) (hv : ∀ i, 2 ≤ q i)
    (hs : N.Shrinks) (a : Address q) (j : ℕ) :
    Nat.card (FromPeriods cell (period q) (fun i => (a i).val.val) {j}) =
      Nat.totient (period q (j+1) / period q j) := by
  rw [fromPeriods_eq cell N hc hv a, period_quotient hv]
  exact corollary187_3 N a hs j

end R2D187
