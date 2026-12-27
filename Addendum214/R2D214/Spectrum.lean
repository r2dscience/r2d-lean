import R2D214.Records

/-!
# The spectrum of free assignments

The same ordered starting marks are imposed on every assignment. Freedom
means that the block for one mark may be selected independently of the
blocks chosen for the other marks. The first row is always the catalogue.
-/

namespace R2D214
open Wholes
set_option autoImplicit false

variable (choices : ∀ (s : State) (d : Int), -1 ≤ d → d ≤ 1 →
    ∃ x : Block, AtMark s x ∧ delta x = d)
variable (bound : ∀ {s : State} {x : Block}, AtMark s x →
    -1 ≤ delta x ∧ delta x ≤ 1)

private theorem drift_step (x : Block) (xs : Row) :
    drift (x :: xs) = delta x + drift xs := by
  simp [drift]

include choices bound in
/-- Every integer in the interval is realized at the prescribed marks. -/
theorem drift_spectrum (ms : Marks) (d : Int) :
    (∃ xs, Fits ms xs ∧ drift xs = d) ↔
      -(ms.length : Int) ≤ d ∧ d ≤ (ms.length : Int) := by
  induction ms generalizing d with
  | nil =>
    constructor
    · rintro ⟨xs,h,rfl⟩
      cases xs with
      | nil => simp [drift]
      | cons x xs => exact False.elim h
    · intro h
      have hd : d = 0 := by simp only [List.length_nil] at h; omega
      exact ⟨[], True.intro, hd.symm⟩
  | cons s ms ih =>
    rw [List.length_cons]
    constructor
    · rintro ⟨xs,h,rfl⟩
      cases xs with
      | nil => exact False.elim h
      | cons x xs =>
        rw [Fits] at h
        have h₁ := bound h.1
        have h₂ := (ih (drift xs)).mp ⟨xs,h.2,rfl⟩
        rw [drift_step]
        omega
    · intro h
      let z : Int := if d < 0 then -1 else if d > 0 then 1 else 0
      have hz : -1 ≤ z ∧ z ≤ 1 ∧ -(ms.length : Int) ≤ d-z ∧ d-z ≤ (ms.length : Int) := by
        unfold z
        split
        · omega
        · split <;> omega
      obtain ⟨x,hx,e⟩ := choices s z hz.1 hz.2.1
      obtain ⟨xs,hxs,e'⟩ := (ih (d-z)).mpr hz.2.2
      refine ⟨x::xs,⟨hx,hxs⟩,?_⟩
      rw [drift_step,e,e']
      omega

private theorem sum_concat (l r : List Nat) :
    (l ++ r).sum = l.sum + r.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,Nat.add_assoc]

theorem tally_concat (u v : Row) :
    tally (u ++ v) = ((tally u).1 + (tally v).1,
      (tally u).2.1 + (tally v).2.1, (tally u).2.2 + (tally v).2.2) := by
  simp [tally,hist,sum_concat]

private theorem row_formula {ms : Marks} {xs : Row} (h : Fits ms xs) :
    ((tally xs).1 : Int) = 2 * (ms.length : Int) - drift xs ∧
    (tally xs).2.1 = 4 * ms.length ∧
    ((tally xs).2.2 : Int) = 2 * (ms.length : Int) + drift xs := by
  induction ms generalizing xs with
  | nil =>
    cases xs with
    | nil => simp [tally,hist,drift]
    | cons a xs => exact False.elim h
  | cons s ms ih =>
    cases xs with
    | nil => exact False.elim h
    | cons x xs =>
      rw [Fits] at h
      have a := restrictions (size x) (List.mem_map_of_mem h.1.1)
      have b := ih h.2
      have c : tally (x::xs) =
          ((size x).1 + (tally xs).1, (size x).2.1 + (tally xs).2.1,
           (size x).2.2 + (tally xs).2.2) := by
        simp [tally,hist]
      rw [c,drift_step,delta,List.length_cons]
      dsimp only
      omega

/-- The catalogue contributes (464,928,464). The free row adds
(2m - d, 4m, 2m + d) for m prescribed marks and drift d. -/
theorem total_formula {ms : Marks} {xs : Row} (h : Fits ms xs) :
    ((tally (catalogue ++ xs)).1 : Int) = 464 + 2 * (ms.length : Int) - drift xs ∧
    (tally (catalogue ++ xs)).2.1 = 928 + 4 * ms.length ∧
    ((tally (catalogue ++ xs)).2.2 : Int) = 464 + 2 * (ms.length : Int) + drift xs := by
  have a := row_formula h
  rw [tally_concat,all_possibilities]
  dsimp only
  omega

private theorem count_marks : marks.length = 232 := by
  have h : (hist catalogue).length = 232 := congrArg Prod.fst counts
  simpa [hist,marks] using h

private theorem fixed_formula {xs : Row} (h : Fits marks xs) :
    ((tally (catalogue ++ xs)).1 : Int) = 928 - drift xs ∧
    (tally (catalogue ++ xs)).2.1 = 1856 ∧
    ((tally (catalogue ++ xs)).2.2 : Int) = 928 + drift xs := by
  have a := total_formula h
  rw [count_marks] at a
  omega

theorem total_232 {xs : Row} (h : Fits marks xs) :
    tally (catalogue ++ xs) =
      ((928 - drift xs).toNat,1856,(928 + drift xs).toNat) := by
  have a := fixed_formula h
  rw [← a.1,← a.2.2]
  simp only [Int.toNat_ofNat]
  exact Prod.ext rfl (Prod.ext a.2.1 rfl)

theorem zero_iff {xs : Row} (h : Fits marks xs) :
    tally (catalogue ++ xs) = (928,1856,928) ↔ drift xs = 0 := by
  constructor
  · intro ht
    have a := fixed_formula h
    rw [ht] at a
    omega
  · intro hd
    rw [total_232 h,hd]
    rfl

/-- Indices 0 to 464 correspond to drifts -232 to 232. -/
def profile (i : Fin 465) : Counts := (1160 - i.val,1856,696 + i.val)

theorem profile_injective {i j : Fin 465} (h : profile i = profile j) : i = j := by
  have a : 696 + i.val = 696 + j.val := congrArg (fun x => x.2.2) h
  exact Fin.ext (Nat.add_left_cancel a)

include choices bound in
/-- Exact image of the tally at the fixed list of marked positions.
Together with profile_injective this proves the count of 465. -/
theorem all_profiles (v : Counts) :
    (∃ xs, Fits marks xs ∧ tally (catalogue ++ xs) = v) ↔
      ∃ i : Fin 465, profile i = v := by
  constructor
  · rintro ⟨xs,h,rfl⟩
    have a := (drift_spectrum choices bound marks (drift xs)).mp ⟨xs,h,rfl⟩
    rw [count_marks] at a
    refine ⟨⟨(drift xs + 232).toNat,by omega⟩,?_⟩
    rw [total_232 h]
    simp only [profile,Prod.mk.injEq,true_and]
    omega
  · rintro ⟨i,rfl⟩
    have hi := i.isLt
    obtain ⟨xs,h,e⟩ := (drift_spectrum choices bound marks ((i.val : Int) - 232)).mpr
      (by rw [count_marks]; omega)
    refine ⟨xs,h,?_⟩
    rw [total_232 h,e]
    simp only [profile,Prod.mk.injEq,true_and]
    omega

end R2D214
