/-
R²D • A change invisible to the two separate answers
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

/-!
The four columns of a report are indexed by the joint answers 00, 01,
10, 11. Each joint answer has a single count. A binary measurement
on this domain gives one value, either zero or one, to each cell.
-/
namespace R2D.Square

structure Table where
  u : Nat
  v : Nat
  w : Nat
  z : Nat
  deriving DecidableEq, Repr

def total (x : Table) := x.u + x.v + x.w + x.z

def row (x : Table) := x.w + x.z

def col (x : Table) := x.v + x.z

/-- At fixed total, the two yes-counts determine all four margins. -/
structure Exchange (x y : Table) : Prop where
  sameTotal : total x = total y
  sameRow : row x = row y
  sameCol : col x = col y
  changed : x ≠ y

variable {x y : Table}

def step (x y : Table) : Int := (y.u : Int) - x.u

/-- No positivity of a cell in either single table is presumed. -/
theorem form (h : Exchange x y) :
    step x y ≠ 0 ∧
    (y.u : Int) = (x.u : Int) + step x y ∧
    (y.v : Int) = (x.v : Int) - step x y ∧
    (y.w : Int) = (x.w : Int) - step x y ∧
    (y.z : Int) = (x.z : Int) + step x y := by
  obtain ⟨ht,hr,hc,hd⟩ := h
  cases x
  cases y
  unfold Ne at hd
  simp only [total,row,col,Table.mk.injEq,step] at *
  omega

/-- One endpoint admits both diagonal cells, and the other admits
both off-diagonal cells. -/
theorem opposite_supports (h : Exchange x y) :
    (0 < x.u ∧ 0 < x.z ∧ 0 < y.v ∧ 0 < y.w) ∨
    (0 < y.u ∧ 0 < y.z ∧ 0 < x.v ∧ 0 < x.w) := by
  have hf := form h
  omega

/-- Every cell occurs in the union of the two supports. -/
theorem full_union (h : Exchange x y) :
    0 < x.u + y.u ∧ 0 < x.v + y.v ∧
    0 < x.w + y.w ∧ 0 < x.z + y.z := by
  have hs := opposite_supports h
  omega

theorem minimum_record (h : Exchange x y) :
    2 ≤ total x ∧ 2 ≤ total y := by
  have hs := opposite_supports h
  unfold total
  omega

/-- A witness at the least possible total. -/
theorem minimal_example : Exchange ⟨1,0,0,1⟩ ⟨0,1,1,0⟩ := by
  constructor <;> decide

/-- First allow arbitrary integral readings, then restrict to binary ones. -/
structure Answer where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

def Binary (q : Answer) : Prop :=
  (q.a = 0 ∨ q.a = 1) ∧ (q.b = 0 ∨ q.b = 1) ∧
  (q.c = 0 ∨ q.c = 1) ∧ (q.d = 0 ∨ q.d = 1)

def count (q : Answer) (x : Table) : Int :=
  q.a * x.u + q.b * x.v + q.c * x.w + q.d * x.z

def contrast (q : Answer) : Int := q.a - q.b - q.c + q.d

def first : Answer := ⟨0,0,1,1⟩
def second : Answer := ⟨0,1,0,1⟩
def agreement : Answer := ⟨1,0,0,1⟩
def complement (q : Answer) : Answer := ⟨1-q.a,1-q.b,1-q.c,1-q.d⟩

def Separate (q : Answer) : Prop :=
  q = ⟨0,0,0,0⟩ ∨ q = ⟨1,1,1,1⟩ ∨
  q = first ∨ q = complement first ∨ q = second ∨ q = complement second

theorem separate_totals (x : Table) :
    count first x = (row x : Int) ∧ count second x = (col x : Int) := by
  simp [count,first,second,row,col]

theorem change_of_count (h : Exchange x y) (q : Answer) :
    count q y - count q x = contrast q * step x y := by
  obtain ⟨_,hu,hv,hw,hz⟩ := form h
  unfold count contrast
  rw [hu,hv,hw,hz]
  simp only [Int.mul_add,Int.mul_sub,Int.add_mul,Int.sub_mul]
  omega

/-- This criterion applies to any nonzero exchange, regardless of size. -/
theorem unchanged_iff (h : Exchange x y) (q : Answer) :
    count q x = count q y ↔ q.a + q.d = q.b + q.c := by
  have he : count q x = count q y ↔ count q y - count q x = 0 := by omega
  rw [he,change_of_count h,Int.mul_eq_zero,or_iff_left (form h).1]
  unfold contrast
  omega

theorem binary_classification (q : Answer) (hb : Binary q) :
    q.a + q.d = q.b + q.c ↔ Separate q := by
  cases q with
  | mk a b c d =>
    simp only [Binary] at hb
    rcases hb with ⟨ha,hb,hc,hd⟩
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;>
      unfold Separate <;> decide

/-- No additional binary question on the joint answers has its total
preserved by a nonzero fixed-margin exchange. -/
theorem binary_unchanged_iff (h : Exchange x y) (q : Answer) (hb : Binary q) :
    count q x = count q y ↔ Separate q := by
  rw [unchanged_iff h,binary_classification q hb]

theorem agreement_changes (h : Exchange x y) :
    count agreement y - count agreement x = 2 * step x y ∧
    count agreement x ≠ count agreement y := by
  unfold Ne
  rw [change_of_count h,show contrast agreement = 2 by decide,unchanged_iff h]
  exact ⟨rfl,by decide⟩

end R2D.Square
