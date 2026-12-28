/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import GroupBounds

/-!
Two references, four sites in each. Pairs have order 13,12,24,14,34,23.
Sites and pair indices start at zero in the code. Entries are realized
case counts. Component certificates are checked on all positive entries.
-/
namespace R2D230.Switches

abbrev Row := Fin 36
abbrev Col := Fin 16
abbrev Table := Row → Col → Nat

def U (p s : Nat) : Nat :=
  match p with
  | 0 => if s = 0 ∨ s = 2 then 1 else 0
  | 1 => if s = 0 ∨ s = 1 then 1 else 0
  | 2 => if s = 1 ∨ s = 3 then 1 else 0
  | 3 => if s = 0 ∨ s = 3 then 1 else 0
  | 4 => if s = 2 ∨ s = 3 then 1 else 0
  | 5 => if s = 1 ∨ s = 2 then 1 else 0
  | _ => 0

def V (p s : Nat) : Nat :=
  match p with
  | 0 => if s = 0 then 2 else 0
  | 1 => U 1 s
  | 2 => if s = 1 then 2 else 0
  | 3 => if s = 3 then 2 else 0
  | 4 => U 4 s
  | 5 => if s = 2 then 2 else 0
  | _ => 0

def product (X Y : Nat → Nat → Nat) (r : Row) (c : Col) :=
  X (r.val / 6) (c.val / 4) * Y (r.val % 6) (c.val % 4)

def linked (r : Row) (c : Col) :=
  V (r.val / 6) (c.val / 4) *
    (if c.val / 4 < 2 then V else U) (r.val % 6) (c.val % 4)

def rows := List.finRange 36
def cols := List.finRange 16

def Margins (M : Table) : Prop :=
  (∀ i, total cols (M i) = 4) ∧
  (∀ j, total rows (fun i => M i j) = 9)

def Sizes {d : Nat} (f : Row → Fin d) (g : Col → Fin d) (h l : List Nat) :=
  List.ofFn (groupSize rows f) = h ∧ List.ofFn (groupSize cols g) = l

theorem one_reference :
    (∀ i : Fin 6, ∀ j : Fin 4, 0 < V i.val j.val → 0 < U i.val j.val) ∧
    (∀ i : Fin 6, total (List.range 4) (U i.val) = 2 ∧
                   total (List.range 4) (V i.val) = 2) ∧
    (∀ j : Fin 4, total (List.range 6) (fun i => U i j.val) = 3 ∧
                   total (List.range 6) (fun i => V i j.val) = 3) := by
  decide

def fUU (_ : Row) : Fin 1 := 0
def gUU (_ : Col) : Fin 1 := 0
def hubUU (_ : Fin 1) : Col := 0

def fVU (r : Row) : Fin 2 := Fin.ofNat' _ (r.val / 18)
def gVU (c : Col) : Fin 2 := Fin.ofNat' _ (c.val / 8)
def hubVU (a : Fin 2) : Col := Fin.ofNat' _ (8*a.val)

def fUV (r : Row) : Fin 2 := Fin.ofNat' _ (r.val % 6 / 3)
def gUV (c : Col) : Fin 2 := Fin.ofNat' _ (c.val % 4 / 2)
def hubUV (a : Fin 2) : Col := Fin.ofNat' _ (2*a.val)

def fLink (r : Row) : Fin 3 :=
  if r.val < 18 then Fin.ofNat' _ (r.val % 6 / 3) else 2
def gLink (c : Col) : Fin 3 :=
  if c.val < 8 then Fin.ofNat' _ (c.val % 4 / 2) else 2
def hubLink (a : Fin 3) : Col := if a.val < 2 then Fin.ofNat' _ (2*a.val) else 8

def fVV (r : Row) : Fin 4 := Fin.ofNat' _ (2*(r.val / 18) + r.val % 6 / 3)
def gVV (c : Col) : Fin 4 := Fin.ofNat' _ (2*(c.val / 8) + c.val % 4 / 2)
def hubVV (a : Fin 4) : Col := Fin.ofNat' _ (8*(a.val / 2) + 2*(a.val % 2))

theorem certified {d : Nat} {M : Table} {label : Row → Fin d} {tag : Col → Fin d}
    (hub : Fin d → Col) (allLabels : ∀ a, ∃ i ∈ rows, label i = a)
    (used : ∀ i, ∃ j ∈ cols, 0 < M i j) (same : Agrees M label tag)
    (bridge : ∀ j, ∃ i ∈ rows, 0 < M i j ∧ 0 < M i (hub (tag j))) :
    Agrees M label tag ∧ (∀ i k, label i = label k ↔ Chain M i k) ∧
    MaximumAnswers M d := by
  have b : ∀ j, ∃ i, 0 < M i j ∧ 0 < M i (hub (tag j)) := by
    intro j
    obtain ⟨i,_,e⟩ := bridge j
    exact ⟨i,e⟩
  have surj : Onto label := by
    intro a
    obtain ⟨i,_,e⟩ := allLabels a
    exact ⟨i,e⟩
  have r : ∀ i, ∃ j, 0 < M i j := by
    intro i
    obtain ⟨j,_,e⟩ := used i
    exact ⟨j,e⟩
  exact ⟨same,chains_from_hubs hub r same b,maximum_from_hubs hub surj r same b⟩

theorem uu_table :
    Margins (product U U) ∧ Sizes fUU gUU [36] [16] ∧
    Agrees (product U U) fUU gUU ∧
    (∀ i k, fUU i = fUU k ↔ Chain (product U U) i k) ∧
    MaximumAnswers (product U U) 1 := by
  refine ⟨?_,?_,certified (label := fUU) (tag := gUU) hubUU ?_ ?_ ?_ ?_⟩
  · unfold Margins
    decide
  · unfold Sizes
    decide
  · decide
  · decide
  · unfold Agrees
    decide
  · decide

theorem vu_table :
    Margins (product V U) ∧ Sizes fVU gVU [18,18] [8,8] ∧
    Agrees (product V U) fVU gVU ∧
    (∀ i k, fVU i = fVU k ↔ Chain (product V U) i k) ∧
    MaximumAnswers (product V U) 2 := by
  refine ⟨?_,?_,certified (label := fVU) (tag := gVU) hubVU ?_ ?_ ?_ ?_⟩
  · unfold Margins
    decide
  · unfold Sizes
    decide
  · decide
  · decide
  · unfold Agrees
    decide
  · decide

theorem uv_table :
    Margins (product U V) ∧ Sizes fUV gUV [18,18] [8,8] ∧
    Agrees (product U V) fUV gUV ∧
    (∀ i k, fUV i = fUV k ↔ Chain (product U V) i k) ∧
    MaximumAnswers (product U V) 2 := by
  refine ⟨?_,?_,certified (label := fUV) (tag := gUV) hubUV ?_ ?_ ?_ ?_⟩
  · unfold Margins
    decide
  · unfold Sizes
    decide
  · decide
  · decide
  · unfold Agrees
    decide
  · decide

theorem linked_table :
    Margins linked ∧ Sizes fLink gLink [9,9,18] [4,4,8] ∧
    Agrees linked fLink gLink ∧
    (∀ i k, fLink i = fLink k ↔ Chain linked i k) ∧
    MaximumAnswers linked 3 := by
  refine ⟨?_,?_,certified (label := fLink) (tag := gLink) hubLink ?_ ?_ ?_ ?_⟩
  · unfold Margins
    decide
  · unfold Sizes
    decide
  · decide
  · decide
  · unfold Agrees
    decide
  · decide

theorem vv_table :
    Margins (product V V) ∧ Sizes fVV gVV [9,9,9,9] [4,4,4,4] ∧
    Agrees (product V V) fVV gVV ∧
    (∀ i k, fVV i = fVV k ↔ Chain (product V V) i k) ∧
    MaximumAnswers (product V V) 4 := by
  refine ⟨?_,?_,certified (label := fVV) (tag := gVV) hubVV ?_ ?_ ?_ ?_⟩
  · unfold Margins
    decide
  · unfold Sizes
    decide
  · decide
  · decide
  · unfold Agrees
    decide
  · decide

theorem all_maxima (d : Nat) :
    (∃ M : Table, Margins M ∧ MaximumAnswers M d) ↔ 1 ≤ d ∧ d ≤ 4 := by
  constructor
  · rintro ⟨M,margin,maximal⟩
    have h := finite_answer_bound (H := 36) (L := 16) (u := 4) (v := 9)
      (by decide) (by decide) (by decide) margin.1 margin.2 maximal.1
    rw [show Nat.gcd 36 16 = 4 by decide] at h
    exact h
  · intro h
    have cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases cases with rfl | rfl | rfl | rfl
    · exact ⟨_,uu_table.1,uu_table.2.2.2.2⟩
    · exact ⟨_,vu_table.1,vu_table.2.2.2.2⟩
    · exact ⟨_,linked_table.1,linked_table.2.2.2.2⟩
    · exact ⟨_,vv_table.1,vv_table.2.2.2.2⟩

theorem joint_count {M : Table} (margin : Margins M) :
    total rows (fun i => total cols (M i)) = 144 ∧
    total cols (fun j => total rows (fun i => M i j)) = 144 := by
  have e : total rows (fun i => total cols (M i)) = 144 := by
    rw [total_congr (fun i _ => margin.1 i),total_const]
    unfold rows
    rw [List.length_finRange]
  exact ⟨e,(total_swap rows cols M).symm.trans e⟩

end R2D230.Switches
