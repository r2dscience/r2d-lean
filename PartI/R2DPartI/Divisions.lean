import R2DPartI.Boundary

/-!
# Cyclic five-cut divisions of Addendum 171 §171.5

The 15 cuts are numbered from 0 just before A. A cyclic division is
written once, starting at its least cut and proceeding in passage order.
The last group crosses the origin to the least cut in the next copy.
-/

set_option autoImplicit false
namespace R2D.PartI.Divisions

/-- One bit per mark in absolute colors, with A, B, C, D, E represented
by 1, 2, 4, 8, 16. In particular, reversing E is distinct from
reversing the other four marks together. -/
def passage : List ℕ :=
  [1,4,1, 2,8,2, 4,16,4, 8,1,8, 16,2,16]

/-- Exactly one mark changes on the half-open interval [i,j).
XOR cancels the even reversals of each of the five marks. -/
def oneMark (i j : ℕ) : Bool :=
  let changes := ((passage ++ passage).drop i).take (j-i)
  [1,2,4,8,16].contains (changes.foldl Nat.xor 0)

/-- All possible later cuts within the same copy, discarding any
interval which does not constitute one replacement. -/
def later (i : ℕ) : List ℕ :=
  (List.range' (i+1) (15-(i+1))).filter (oneMark i)

/-- Keep just those five groups which close in one traversal. -/
def enumerate : List (List ℕ) :=
  (List.range 15).flatMap fun a =>
  (later a).flatMap fun b =>
  (later b).flatMap fun c =>
  (later c).flatMap fun d =>
  ((later d).filter fun e => oneMark e (a+15)).map fun e => [a,b,c,d,e]

def divisions : List (List ℕ) :=
  [[0,1,2,11,12], [0,1,2,13,14], [0,3,4,5,14], [0,3,6,9,12],
   [0,3,6,13,14], [0,3,10,11,12], [0,7,8,9,12], [1,2,3,4,5],
   [1,2,3,6,9], [2,3,6,7,8], [4,5,6,7,8], [4,5,6,9,12],
   [5,6,9,10,11], [7,8,9,10,11], [8,9,12,13,14], [10,11,12,13,14]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem enumeration : enumerate = divisions := by decide +kernel

theorem later_iff (i j : ℕ) :
    j ∈ later i ↔ i < j ∧ j < 15 ∧ oneMark i j = true := by
  simp only [later, List.mem_filter, List.mem_range', one_mul]
  constructor
  · rintro ⟨⟨u,hu,rfl⟩,h⟩
    exact ⟨by omega, by omega, h⟩
  · rintro ⟨hi,hj,h⟩
    exact ⟨⟨j-(i+1), by omega, by omega⟩,h⟩

/-- A list is in the table exactly when its five cuts form a sorted
division and each of the five nonempty groups reverses one mark. -/
theorem exhaustive (x : List ℕ) :
    x ∈ divisions ↔ ∃ a b c d e : ℕ, x = [a,b,c,d,e] ∧
      a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < 15 ∧
      oneMark a b ∧ oneMark b c ∧ oneMark c d ∧ oneMark d e ∧ oneMark e (a+15) := by
  rw [← enumeration]
  simp only [enumerate, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, later_iff]
  constructor
  · rintro ⟨a,_,b,⟨hb,_,hab⟩,c,⟨hc,_,hbc⟩,d,⟨hd,_,hcd⟩,e,⟨⟨he,he',hde⟩,hea⟩,rfl⟩
    exact ⟨a,b,c,d,e,rfl,hb,hc,hd,he,he',hab,hbc,hcd,hde,hea⟩
  · rintro ⟨a,b,c,d,e,rfl,hb,hc,hd,he,he',hab,hbc,hcd,hde,hea⟩
    exact ⟨a, by omega, b, ⟨hb,by omega,hab⟩, c, ⟨hc,by omega,hbc⟩,
      d, ⟨hd,by omega,hcd⟩, e, ⟨⟨he,he',hde⟩,hea⟩, rfl⟩

theorem sixteen : divisions.length = 16 ∧ divisions.Nodup := by decide +kernel

end R2D.PartI.Divisions
