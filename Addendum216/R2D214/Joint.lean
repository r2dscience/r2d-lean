import R2D214.Cycles
import R2D214.Matching
import R2D214.Spectrum

/-! The attached count and the identities of the two attached places.
The class with one attachment has two distinct members. -/
namespace R2D214
open Wholes
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- Count the actual visits to state u in a row. -/
def visits (xs : Row) (u : State) : Nat := (xs.map (fun x => x.count u)).sum

theorem joint_pair : ∀ x ∈ catalogue, ∀ u ∈ states,
    x.count u + (opposite x).count u = 4 := by decide +kernel

theorem joint_fixed (u : State) : visits catalogue u = 464 := by
  have h : ∀ v ∈ states, visits catalogue v = 464 := by decide +kernel
  exact h u (all_states u)

def relative (u : State) (x : Block) : Int := (x.count u : Int) - 2

theorem paired_joint {ms : Marks} {xs : Row} (hf : Fits ms xs) (hp : Paired xs)
    (u : State) : visits xs u = 2 * ms.length := by
  have c : ∀ {s : State} {x y : Block}, AtMark s x → Partners x y →
      relative u x + relative u y = 0 := by
    intro s x y h p
    obtain ⟨j,_,rfl⟩ := p
    unfold relative
    have eq : (shift (opposite x) j).count u = (opposite x).count u := by
      have k := congrArg (List.count u) (List.take_append_drop j (opposite x))
      rw [shift,List.count_append,Nat.add_comm,← List.count_append]
      exact k
    rw [eq]
    have := joint_pair x h.1 u (all_states u)
    omega
  have z := paired_sum (relative u) c hf hp
  have e : ((visits xs u) : Int) =
      (xs.map (relative u)).sum + 2 * (ms.length : Int) := by
    clear hp z
    induction ms generalizing xs with
    | nil =>
      cases xs with
      | nil => rfl
      | cons => exact False.elim hf
    | cons s ms ih =>
      cases xs with
      | nil => exact False.elim hf
      | cons x xs =>
        rw [Fits] at hf
        have a := ih hf.2
        rw [visits] at a
        simp only [visits,List.map_cons,List.sum_cons,List.length_cons,relative] at *
        omega
  omega

theorem visits_append (xs ys : Row) (u : State) :
    visits (xs ++ ys) u = visits xs u + visits ys u := by
  induction xs with
  | nil => simp [visits]
  | cons x xs ih =>
    unfold visits at *
    simp only [List.cons_append,List.map_cons,List.sum_cons,ih,Nat.add_assoc]

theorem uniform {xs : Row} (h : Fits marks xs) (p : Paired xs) (u : State) :
    visits (catalogue ++ xs) u = 928 := by
  rw [visits_append,joint_fixed,paired_joint h p,marks_size]

def leftOnly : State := (true,false)
def rightOnly : State := (false,true)
def rr : Block := [root,rightOnly,root,rightOnly,(true,true),rightOnly,(true,true),leftOnly]
def repeatedR (ms : Marks) : Row := ms.map (cut rr)

theorem r_types : ∀ s ∈ states, verified s (cut rr s) = true ∧
    delta (cut rr s) = 0 ∧ (cut rr s).count rightOnly = 3 ∧
    (cut rr s).count leftOnly = 1 := by decide +kernel

theorem r_row (ms : Marks) :
    Fits ms (repeatedR ms) ∧ drift (repeatedR ms) = 0 ∧
    visits (repeatedR ms) rightOnly = 3 * ms.length ∧
    visits (repeatedR ms) leftOnly = ms.length := by
  induction ms with
  | nil => exact ⟨trivial,rfl,rfl,rfl⟩
  | cons s ms ih =>
    obtain ⟨hs,z,r,l⟩ := r_types s (all_states s)
    have a : repeatedR (s::ms) = cut rr s :: repeatedR ms := rfl
    rw [a,Fits]
    refine ⟨⟨certified hs,ih.1⟩,?_,?_,?_⟩
    · have h := ih.2.1
      simp only [drift,List.map_cons,List.sum_cons,z] at h ⊢
      omega
    · have h := ih.2.2.1
      simp only [visits,List.map_cons,List.sum_cons,r,List.length_cons] at h ⊢
      omega
    · have h := ih.2.2.2
      simp only [visits,List.map_cons,List.sum_cons,l,List.length_cons] at h ⊢
      omega

theorem balance_without_pairing :
    ∃ xs, Fits marks xs ∧ tally (catalogue ++ xs) = (928,1856,928) ∧
      visits (catalogue ++ xs) rightOnly = 1160 ∧
      visits (catalogue ++ xs) leftOnly = 696 ∧ ¬ Paired xs := by
  obtain ⟨h,z,r,l⟩ := r_row marks
  rw [marks_size] at r l
  refine ⟨_,h,(zero_iff h).mpr z,?_,?_,?_⟩
  · rw [visits_append,joint_fixed,r]
  · rw [visits_append,joint_fixed,l]
  · intro p
    have q := paired_joint h p rightOnly
    rw [marks_size] at q
    omega

end R2D214
