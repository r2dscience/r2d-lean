import R2D214.Joint

/-! Even all four joint counts can agree with the paired counts.
The order within each return supplies an additional test. -/
namespace R2D214
open Wholes
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

def ss : Block := [root,rightOnly,(true,true),leftOnly,(true,true),rightOnly,root,leftOnly]

theorem s_types : ∀ s ∈ states,
    verified s (cut ss s) = true ∧ delta (cut ss s) = 0 ∧
    ∀ u ∈ states, (cut ss s).count u = 2 := by decide +kernel

/-- No rotation at any prescribed start matches any of the chosen rows. -/
theorem s_exclusion : ∀ s ∈ states, ∀ t ∈ states, ∀ j ∈ List.range 8,
    cut ss t ≠ shift (opposite (cut ss s)) j := by decide +kernel

theorem s_row (ms : Marks) :
    Fits ms (ms.map (cut ss)) ∧ drift (ms.map (cut ss)) = 0 ∧
    ∀ u : State, visits (ms.map (cut ss)) u = 2 * ms.length := by
  induction ms with
  | nil => exact ⟨trivial,rfl,fun _ => rfl⟩
  | cons s ms ih =>
    obtain ⟨cert,z,w⟩ := s_types s (all_states s)
    rw [List.map_cons,Fits]
    refine ⟨⟨certified cert,ih.1⟩,?_,?_⟩
    · have h := ih.2.1
      simp only [drift,List.map_cons,List.sum_cons,z] at h ⊢
      omega
    · intro u
      have a := ih.2.2 u
      simp only [visits,List.map_cons,List.sum_cons,w u (all_states u),List.length_cons] at a ⊢
      omega

theorem s_no_match {ms : Marks} (h : ms.length > 0) : ¬ Paired (ms.map (cut ss)) := by
  rintro ⟨ys,p,b⟩
  cases b with
  | nil =>
    have a := p.length_eq
    rw [List.length_map,List.length_nil] at a
    omega
  | @step x y zs hxy _ =>
    have a : x ∈ ms.map (cut ss) := p.mem_iff.mpr (by simp)
    have b : y ∈ ms.map (cut ss) := p.mem_iff.mpr (by simp)
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp a
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp b
    obtain ⟨j,hj,eq⟩ := hxy
    exact s_exclusion s (all_states s) t (all_states t) j (List.mem_range.mpr hj) eq

theorem uniform_without_pairing :
    ∃ xs, Fits marks xs ∧ tally (catalogue ++ xs) = (928,1856,928) ∧
      (∀ u : State, visits (catalogue ++ xs) u = 928) ∧ ¬ Paired xs := by
  obtain ⟨hf,hd,hu⟩ := s_row marks
  refine ⟨_,hf,(zero_iff hf).mpr hd,?_,s_no_match (by rw [marks_size]; decide)⟩
  intro u
  rw [visits_append,joint_fixed,hu,marks_size]

end R2D214
