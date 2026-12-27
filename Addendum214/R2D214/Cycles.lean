import R2D214.Records

/-! Marked eight-change returns. A certificate rebuilds each re-marked
partner from its changes. Only the enumeration in Wholes is used. -/
namespace R2D214
open Wholes
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

theorem all_states (s : State) : s ∈ states := by
  obtain ⟨b,c⟩ := s
  cases b <;> cases c <;> decide

theorem catalogue_size : catalogue.length = 232 := by
  have h : (hist catalogue).length = 232 := congrArg Prod.fst counts
  simpa [hist] using h

theorem marks_size : marks.length = 232 := by
  rw [marks,List.length_map,catalogue_size]

theorem by_start :
    states.map (fun s => summary (records s)) =
      [(58,8,26,24), (58,16,26,16), (58,16,26,16), (58,24,26,8)] := by
  decide +kernel

theorem carried :
    (∀ s ∈ states, (marks ++ marks).count s = 116) ∧
    size (marks ++ marks) = (116,232,116) := by decide +kernel

theorem shift_perm (x : Block) (j : Nat) : (shift x j).Perm x := by
  have h : (x.drop j ++ x.take j).Perm (x.take j ++ x.drop j) := List.perm_append_comm
  rw [List.take_append_drop] at h
  exact h

theorem shift_size (x : Block) (j : Nat) : size (shift x j) = size x := by
  have h := (shift_perm x j).map read
  simp only [size,h.count_eq]

theorem forced {s : State} {x : Block} (h : AtMark s x) :
    (size x).2.1 = 4 ∧ (size x).1 + (size x).2.2 = 4 ∧
    0 < (size x).1 ∧ 0 < (size x).2.2 :=
  restrictions (size x) (List.mem_map_of_mem h.1)

theorem bounded {s : State} {x : Block} (h : AtMark s x) :
    -1 ≤ delta x ∧ delta x ≤ 1 := by
  have := forced h
  unfold delta
  omega

theorem inverted : ∀ x ∈ catalogue,
    size (opposite x) = ((size x).2.2, (size x).2.1, (size x).1) := by
  decide +kernel

theorem cancels {s : State} {x y : Block} (hx : AtMark s x) (p : Partners x y) :
    delta x + delta y = 0 := by
  obtain ⟨j,_,rfl⟩ := p
  have := forced hx
  simp only [delta,shift_size,inverted x hx.1]
  omega

/-- A left bit change is true. Check a proposed word by regenerating it. -/
def moves (x : Block) := x.zipWith (fun a b => a.1 != b.1) (x.drop 1 ++ x.take 1)
def verified (s : State) (x : Block) : Bool :=
  let t := moves x
  admit s t && (path s t).take 8 == x && mark x == s

theorem certified {s : State} {x : Block} (h : verified s x = true) : AtMark s x := by
  simp only [verified,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨ha,he⟩,hm⟩ := h
  refine ⟨List.mem_flatMap.mpr ⟨s,all_states s,?_⟩,hm⟩
  refine List.mem_map.mpr ⟨moves x,List.mem_filter.mpr ⟨?_,ha⟩,he⟩
  simp only [admit,Bool.and_eq_true,beq_iff_eq] at ha
  have q := exhaustive (moves x)
  rw [ha.1.1.1] at q
  exact List.mem_filter.mpr ⟨q,beq_iff_eq.mpr ha.1.1.2⟩

def cut (x : Block) (s : State) := shift x (x.idxOf s)

theorem cut_check : ∀ x ∈ catalogue, ∀ s ∈ states,
    (opposite x).idxOf s < 8 ∧ verified s (cut (opposite x) s) = true := by
  decide +kernel

theorem available_partner {s : State} {x : Block} (hx : AtMark s x) (t : State) :
    ∃ y : Block, AtMark t y ∧ Partners x y := by
  have h := cut_check x hx.1 t (all_states t)
  exact ⟨cut (opposite x) t,certified h.2,(opposite x).idxOf t,h.1,rfl⟩

theorem witnesses : ∀ s ∈ states,
    (verified s (cut (opposite qq) s) = true ∧ delta (cut (opposite qq) s) = -1) ∧
    (verified s (cut pp s) = true ∧ delta (cut pp s) = 0) ∧
    (verified s (cut qq s) = true ∧ delta (cut qq s) = 1) := by decide +kernel

theorem any_value (s : State) (d : Int) (l : -1 ≤ d) (u : d ≤ 1) :
    ∃ x : Block, AtMark s x ∧ delta x = d := by
  obtain ⟨⟨a,b⟩,⟨c,e⟩,f,g⟩ := witnesses s (all_states s)
  have h : d = -1 ∨ d = 0 ∨ d = 1 := by omega
  rcases h with rfl|rfl|rfl
  · exact ⟨_,certified a,b⟩
  · exact ⟨_,certified c,e⟩
  · exact ⟨_,certified f,g⟩

theorem plus_one (s : State) : ∃ x : Block, AtMark s x ∧ delta x = 1 :=
  any_value s 1 (by decide) (by decide)

theorem no_duplicates : catalogue.Nodup := by decide +kernel
end R2D214
