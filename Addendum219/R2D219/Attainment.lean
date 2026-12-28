import R2D219.Simultaneous

/-!
# A catalogue attaining the simultaneous bound for every positive n
Copyright © 2026 Josh E. Baker. All rights reserved.

Choose n distinct labels and put one entry of its own label in each part.
-/
namespace R2D219.Attainment
open R2D219.Profiles R2D219.Simultaneous

def point (i a : Nat) : Nat := if i = a then 1 else 0

theorem one_match (is : List Nat) (i : Nat) (hd : is.Nodup) (hi : i ∈ is) :
    agree is (point i) (point i) = 1 := by
  induction is with
  | nil => simp at hi
  | cons a is ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    rw [agree_cons]
    by_cases e : i = a
    · subst a
      have hz : agree is (point i) (point i) = 0 := by
        apply (agrees_zero _ _ _).mpr
        intro j hj
        have hne : i ≠ j := by intro p; subst j; exact hn hj
        simp [point, hne]
      simp [hz,point]
    · rw [ih ht ((List.mem_cons.mp hi).resolve_left e)]
      simp [point,e]

theorem separate_points (is : List Nat) (hd : is.Nodup) :
    Separate is (is.map point) := by
  unfold Separate
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ hd
  intro i j h a _
  by_cases e : i = a
  · subst a; simp [point, Ne.symm h]
  · simp [point,e]

theorem active_points (is : List Nat) : Active is (is.map point) := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  exact ⟨i,hi,by simp [point]⟩

theorem total_points (is : List Nat) (hd : is.Nodup) :
    agree is (whole (is.map point)) (whole (is.map point)) = is.length := by
  rw [← total_agreement]
  have hh : ∀ v ∈ is.map point, agree is v (whole (is.map point)) = 1 := by
    intro v hv
    rw [(no_gain_iff _ _).mpr (separate_points is hd) v hv]
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    exact one_match is i hd hi
  rw [List.map_eq_replicate_iff.mpr hh, List.sum_replicate_nat, List.length_map, Nat.mul_one]

theorem sharp_for_every_size (n : Nat) (hn : 0 < n) :
    ∃ (is : List Nat) (vs : List (Nat → Nat)), is.length = n ∧ vs.length = n ∧
      vs ≠ [] ∧ Active is vs ∧
      ∀ v ∈ vs, n * agree is v (whole vs) ^ 2 =
      agree is (whole vs) (whole vs) * agree is v v := by
  let is := List.range n
  have hd : is.Nodup := List.nodup_range
  have hl : is.length = n := List.length_range
  have hv : (is.map point).length = n := by rw [List.length_map, hl]
  refine ⟨is, is.map point, hl, hv, ?_, active_points is, ?_⟩
  · intro h
    rw [h, List.length_nil] at hv
    omega
  · have he := equal_projections_iff is (is.map point) (active_points is)
    rw [hv] at he
    apply he.mpr
    refine ⟨separate_points is hd, ?_⟩
    intro v h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    rw [one_match is i hd hi, total_points is hd, hl, Nat.mul_one]

end R2D219.Attainment
