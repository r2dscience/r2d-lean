import R2DPartI.NetMarks

/-!
# A second passage with the same enclosing endpoint

ABACDCAEDCEBDBE obeys the absolute and relative comparison rules of
Addendum 171. Its five-place divisions give the same net counts as the
worked passage. Its distinct local words have unequal class sizes.

A word alone and a word with its enclosing division are two different
choices of native alternative. The results below compare their exact
count ratios. Neither choice is silently identified with W(q) of §171.3.
-/

set_option autoImplicit false
namespace R2D.PartI.OtherPassage
open NetMarks (marks net)

def passage : List ℕ := [1,2,1,4,8,4,1,16,8,4,16,2,8,2,16]

/-- Agreement with E records four relative bits. Reversing E
complements all four, while each other mark toggles just its own. -/
def pattern (i : ℕ) : ℕ :=
  ((passage.take i).map (fun m => if m = 16 then 15 else m)).foldl Nat.xor 0

theorem admissible :
    passage.length = 15 ∧ passage.all (fun m => marks.contains m) = true ∧
    marks.map passage.count = [3,3,3,3,3] ∧
    ((List.range 15).map pattern).Nodup ∧ pattern 15 = pattern 0 ∧ net passage = 31 := by
  decide +kernel

def block (i j : ℕ) := ((passage ++ passage).drop i).take (j-i)

def blocks : List ℕ → List (List ℕ)
  | [a,b,c,d,e] => [block a b, block b c, block c d, block d e, block e (a+15)]
  | _ => []

def oneMark (i j : ℕ) : Bool := marks.contains (net (block i j))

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
  [[0,1,2,7,8],
   [0,1,2,7,14],
   [0,1,2,9,10],
   [0,1,2,11,14],
   [0,1,12,13,14],
   [0,3,4,5,14],
   [0,3,4,11,14],
   [0,3,6,7,8],
   [0,3,6,7,14],
   [1,2,3,4,5],
   [3,4,11,12,13],
   [4,5,6,7,8],
   [5,6,7,8,9],
   [6,7,8,9,10],
   [8,9,10,11,12],
   [9,10,11,12,13]]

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

/-- Retain the division and position of each readable block. -/
def tagged := divisions.flatMap blocks

/-- Identify matching strings of elementary changes across divisions. -/
def localWords := tagged.dedup

def counts (xs : List (List ℕ)) := marks.map (xs.map net).count

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem profiles :
    localWords.length = 24 ∧ counts localWords = [5,5,5,5,4] ∧
    tagged.length = 80 ∧ counts tagged = [16,16,16,16,16] := by
  decide +kernel

/-- On every allowed division each label occurs exactly once. -/
def Complete (label : List ℕ → ℕ) : Prop :=
  ∀ d ∈ divisions, ((blocks d).map label).Perm marks

/-- ACDCAED has net E and EBDBE has net D. Exchange the *labels*
of these particular words while leaving every other word alone. -/
def alternate (w : List ℕ) : ℕ :=
  if w = [1,4,8,4,1,16,8] then 8 else if w = [16,2,8,2,16] then 16 else net w

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem both_complete : Complete net ∧ Complete alternate := by
  have check : divisions.all (fun d =>
      decide (((blocks d).map net).Perm marks) &&
      decide (((blocks d).map alternate).Perm marks)) = true := by decide +kernel
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at check
  exact ⟨fun d hd => (check d hd).1, fun d hd => (check d hd).2⟩

/-- The five distinct places of one division require at least five names. -/
theorem minimum {Y : Type} [Fintype Y] {f : List ℕ → Y}
    (sep : ∀ d ∈ divisions, ((blocks d).map f).Nodup) :
    5 ≤ Fintype.card Y := by
  have h := (sep [0,1,2,9,10] (by decide)).length_le_card
  rw [List.length_map] at h
  exact h

/-- ACDCAED and E share one net label and receive different alternate
labels. No global renaming, even a noninjective one, produces the second. -/
theorem different :
    ¬ ∃ rename : ℕ → ℕ, ∀ w ∈ localWords, alternate w = rename (net w) := by
  rintro ⟨f,h⟩
  have a : 8 = f 16 := h [1,4,8,4,1,16,8] (by decide +kernel)
  have b : 16 = f 16 := h [16] (by decide +kernel)
  omega

def occ (ds : List (List ℕ)) (m : ℕ) :=
  (ds.flatMap (fun d => (blocks d).map net)).count m

theorem per_mark (ds : List (List ℕ)) (h : ∀ d ∈ ds, d ∈ divisions)
    {m : ℕ} (hm : m ∈ marks) : occ ds m = ds.length := by
  have e := NetMarks.class_count (fun d => (blocks d).map net) marks ds
    (fun d hd => both_complete.1 d (h d hd)) (fun x => x == m)
  simp only [← List.count_eq_countP] at e
  have once : marks.count m = 1 := by
    simp [marks] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [once, Nat.mul_one] at e
  exact e

def agrees (ds : List (List ℕ)) (xs : List (List ℕ)) : Prop :=
  occ ds 1 * (xs.map net).count 16 = occ ds 16 * (xs.map net).count 1

/-- The A:E comparison separates the two boundaries for every nonempty
selection of complete divisions, regardless of repetitions. -/
theorem boundary_matters (ds : List (List ℕ)) (h : ∀ d ∈ ds, d ∈ divisions)
    (ne : ds ≠ []) : agrees ds tagged ∧ ¬ agrees ds localWords := by
  have w : (localWords.map net).count 1 = 5 ∧ (localWords.map net).count 16 = 4 ∧
      (tagged.map net).count 1 = 16 ∧ (tagged.map net).count 16 = 16 := by decide +kernel
  have l := List.length_pos_iff.mpr ne
  simp only [agrees, per_mark ds h (show 1 ∈ marks by decide),
    per_mark ds h (show 16 ∈ marks by decide), w.1, w.2.1, w.2.2.1, w.2.2.2]
  exact ⟨trivial, by omega⟩

end R2D.PartI.OtherPassage
