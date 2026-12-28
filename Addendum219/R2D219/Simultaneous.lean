import R2D219.Bound
import R2D219.Profiles

/-!
# The simultaneous bound for actual profiles
Copyright © 2026 Josh E. Baker. All rights reserved.

The finite label comparison supplies both constraints in the abstract
record lemma. No disjointness or balance hypothesis enters the inequality.
-/
namespace R2D219.Simultaneous
open R2D219.Bound R2D219.Profiles

variable {α : Type}

def records (is : List α) (vs : List (α → Nat)) :=
  vs.map fun v => (agree is v v, agree is v (whole vs))

theorem admissible (is : List α) (vs : List (α → Nat)) (ha : Active is vs) :
    ∀ p ∈ records is vs, 0 < p.1 ∧ p.1 ≤ p.2 := by
  intro p hp
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
  exact ⟨self_positive is v (ha v hv), within_le is vs v hv⟩

theorem total (is : List α) (vs : List (α → Nat)) :
    pairTotal (records is vs) = agree is (whole vs) (whole vs) := by
  unfold pairTotal records
  rw [List.map_map]
  exact total_agreement is vs

theorem record_length (is : List α) (vs : List (α → Nat)) :
    (records is vs).length = vs.length := by simp [records]

theorem records_nonempty (is : List α) (vs : List (α → Nat)) (hne : vs ≠ []) :
    records is vs ≠ [] := by
  simpa [records] using hne

theorem total_positive (is : List α) (vs : List (α → Nat))
    (hne : vs ≠ []) (ha : Active is vs) : 0 < agree is (whole vs) (whole vs) := by
  rw [← total]
  exact pairTotal_pos _ (records_nonempty is vs hne) (admissible is vs ha)

/-- At least one squared part-to-whole cosine is at least 1/n. -/
theorem simultaneous_bound (is : List α) (vs : List (α → Nat))
    (hne : vs ≠ []) (ha : Active is vs) :
    ∃ v ∈ vs, agree is (whole vs) (whole vs) * agree is v v ≤
        vs.length * agree is v (whole vs) ^ 2 := by
  obtain ⟨p, hp, h⟩ := count_bound _ (records_nonempty is vs hne) (admissible is vs ha)
  rw [record_length, total] at h
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
  exact ⟨v, hv, h⟩

/-- The equality test is a condition on all label supports and their
within-part agreement counts. -/
theorem extremal_iff (is : List α) (vs : List (α → Nat)) (ha : Active is vs) :
    (∀ v ∈ vs, vs.length * agree is v (whole vs) ^ 2 ≤
        agree is (whole vs) (whole vs) * agree is v v) ↔
    Separate is vs ∧ ∀ v ∈ vs, vs.length * agree is v v = agree is (whole vs) (whole vs) := by
  have h := count_bound_eq_iff _ (admissible is vs ha)
  rw [record_length, total] at h
  simp only [records, List.forall_mem_map] at h
  rw [h, ← no_gain_iff]
  constructor
  · intro hh
    exact ⟨fun v hv => (hh v hv).1, fun v hv => by rw [← (hh v hv).1, (hh v hv).2]⟩
  · rintro ⟨hz, he⟩ v hv
    exact ⟨hz v hv, by rw [hz v hv, he v hv]⟩

theorem equal_projections_iff (is : List α) (vs : List (α → Nat)) (ha : Active is vs) :
    (∀ v ∈ vs, vs.length * agree is v (whole vs) ^ 2 =
        agree is (whole vs) (whole vs) * agree is v v) ↔
    Separate is vs ∧ ∀ v ∈ vs, vs.length * agree is v v = agree is (whole vs) (whole vs) := by
  constructor
  · intro h
    exact (extremal_iff is vs ha).mp (fun v hv => Nat.le_of_eq (h v hv))
  · rintro ⟨hs, hq⟩ v hv
    have hz := (no_gain_iff is vs).mpr hs v hv
    rw [hz, Nat.pow_two, ← Nat.mul_assoc, hq v hv]

theorem three_parts (is : List α) (vs : List (α → Nat))
    (hn : vs.length = 3) (ha : Active is vs) :
    (∀ v ∈ vs, 3 * agree is v (whole vs) ^ 2 =
        agree is (whole vs) (whole vs) * agree is v v) ↔
    Separate is vs ∧ ∀ v ∈ vs, 3 * agree is v v = agree is (whole vs) (whole vs) := by
  simpa only [hn] using equal_projections_iff is vs ha

end R2D219.Simultaneous
