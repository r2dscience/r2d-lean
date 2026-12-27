import R2D216.Transfer

/-! The control accepts at every width on an even row. -/
namespace R2D216
open R2D214 R2D214.Wholes
set_option autoImplicit false

theorem p_pairs : ∀ s ∈ states, ∀ t ∈ states, ∃ j ∈ List.range 8,
    cut pp t = shift (opposite (cut pp s)) j := by decide +kernel

theorem p_whole (ms : Marks) (even : ms.length % 2 = 0) :
    Fits ms (ms.map (cut pp)) ∧ Packed (ms.map (cut pp)) := by
  match ms with
  | [] => exact ⟨trivial,.nil⟩
  | [_] => simp at even
  | s::t::us =>
    obtain ⟨j,hj,e⟩ := p_pairs s (all_states s) t (all_states t)
    have partner : Partners (cut pp s) (cut pp t) := ⟨j,List.mem_range.mp hj,e⟩
    have ev : us.length % 2 = 0 := by simp only [List.length_cons] at even; omega
    obtain ⟨h,p⟩ := p_whole us ev
    exact ⟨⟨certified (witnesses s (all_states s)).2.1.1,
      certified (witnesses t (all_states t)).2.1.1,h⟩,.step partner p⟩

open scoped Classical
theorem control {ms : Marks} {k : Nat} {mask : List Bool}
    (len : mask.length = ms.length) (even : ms.length % 2 = 0) (width : mask.count true ≤ k) :
    ∃ q : Request ms k, q.mask = mask ∧ q.xs = (chooseSlots true mask ms).map (cut pp) ∧
      equalTotals ms k q = true ∧ paired ms k q = true := by
  have legal : ∀ ss : Marks, Fits ss (ss.map (cut pp)) := by
    intro ss
    induction ss with
    | nil => exact trivial
    | cons s ss ih => exact ⟨certified (witnesses s (all_states s)).2.1.1,ih⟩
  have selection : ∀ bs : List Bool, ∀ ss : Marks,
      chooseSlots true bs (ss.map (cut pp)) = (chooseSlots true bs ss).map (cut pp) := by
    intro bs
    induction bs with
    | nil => exact fun _ => rfl
    | cons b bs ih =>
      intro ss
      cases ss with
      | nil => rfl
      | cons s ss => cases b <;> simp [chooseSlots,ih]
  obtain ⟨hf,hp⟩ := p_whole ms even
  have pair : Paired (ms.map (cut pp)) := ⟨_,List.Perm.refl _,hp⟩
  refine ⟨⟨mask,_,len,width,legal _⟩,rfl,rfl,?_,?_⟩
  · exact decide_eq_true ⟨_,hf,selection mask ms,paired_joint hf pair⟩
  · exact decide_eq_true ⟨_,hf,selection mask ms,pair⟩

end R2D216
