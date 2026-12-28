/-
  R²D Addenda 233–235. A single comparison before and after realization.
  Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Priority
import Replacement
import Realization
import Recurrence

namespace R2D.Synthesis

open A233 A234 A235

variable {H X Z A : Type}

theorem overlap_realization (P : H → Z → A) (r : H → X) :
    Determines (fun h x => r h = x) P ↔ Realizes P r := by
  rw [overlap_criterion, decoder_iff]
  constructor
  · exact fun h a b e => h a b _ e rfl
  · exact fun h a b _ ha hb => h _ _ (ha.trans hb.symm)

theorem carries_realization (P : H → Z → A) (r : H → X) :
    Carries r P ↔ Realizes P r := (decoder_iff P r).symm

/-- The trigger of failure can be found among the original tests on
actual beginnings, independent of any proposed decoding algorithm. -/
theorem failure_iff (P : H → Z → A) (r : H → X) :
    ¬ Realizes P r ↔ ∃ h k z, r h = r k ∧ P h z ≠ P k z := by
  classical
  constructor
  · intro fail
    apply Classical.byContradiction
    intro none
    apply fail
    apply (decoder_iff _ _).mpr
    intro h k e
    funext z
    exact Classical.byContradiction (fun d => none ⟨h,k,z,e,d⟩)
  · rintro ⟨h,k,z,e,d⟩ good
    exact forced_distinction _ _ good h k z d e

/-- Distinct histories may use different substrates while preserving the
same answers. On the attained states, the common row map is unique. -/
theorem common_rows {Y : Type} (P : H → Z → A) (r : H → X) (s : H → Y)
    (hr : Realizes P r) (hs : Realizes P s) :
    ∃ f : Attained r → Z → A, ∃ g : Attained s → Z → A,
      ∀ h, f (atCut r h) = P h ∧ g (atCut s h) = P h := by
  obtain ⟨f,hf,_⟩ := unique_row_map _ _ ((decoder_iff _ _).mp hr)
  obtain ⟨g,hg,_⟩ := unique_row_map _ _ ((decoder_iff _ _).mp hs)
  exact ⟨f,g,fun h => ⟨hf h,hg h⟩⟩

abbrev Passage (m p : Nat) := {x : Vec // Hidden m p x}
def required (m p r : Nat) (x t : Passage m p) : Prop :=
  depth m p r (add x.val t.val)

theorem passage_rows {m p r : Nat} (x y : Passage m p) :
    required m p r x = required m p r y ↔ sameRow m p r x.val y.val := by
  constructor
  · intro he t ht
    exact Iff.of_eq (congrFun he ⟨t,ht⟩)
  · intro h
    funext t
    exact propext (h t.val t.property)

/-- A realization is an encoding and a decoder for every permitted test.
Here a state is just one of N mathematical alternatives, with no assumed
physical mechanism. The domain is precisely the permitted passages. -/
theorem realized_capacity {m p : Nat} (hm : 0 < m) (hp : 0 < p) (r N : Nat) :
    (∃ read : Passage m p → Fin N, Realizes (required m p r) read) ↔ p^r ≤ N := by
  classical
  rw [← capacity_iff hm hp]
  constructor
  · rintro ⟨read,hr⟩
    let zero : Passage m p := ⟨_,hidden_zero m p⟩
    let wrap : Vec → Passage m p := fun x => if h : Hidden m p x then ⟨x,h⟩ else zero
    refine ⟨fun x => read (wrap x),?_⟩
    intro x y hx hy e
    have eq : read ⟨x,hx⟩ = read ⟨y,hy⟩ := by simpa [wrap,hx,hy] using e
    exact (passage_rows _ _).mp ((decoder_iff _ _).mp hr _ _ eq)
  · rintro ⟨read,hread⟩
    refine ⟨fun x => read x.val,(decoder_iff _ _).mpr ?_⟩
    intro x y e
    exact (passage_rows _ _).mpr (hread _ _ x.property y.property e)

/-- Fewer states force a particular pair and common ending with
contradictory required outcomes. -/
theorem undersized_collision {m p r N : Nat} (hm : 0 < m) (hp : 0 < p)
    (small : N < p^r) (read : Passage m p → Fin N) :
    ∃ h k z, read h = read k ∧ required m p r h z ≠ required m p r k z := by
  apply (failure_iff _ _).mp
  intro good
  exact Nat.not_le.mpr small ((realized_capacity hm hp r N).mp ⟨read,good⟩)

end R2D.Synthesis
