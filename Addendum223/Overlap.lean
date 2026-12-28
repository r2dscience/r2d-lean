/-
R²D • Which comparisons reveal a change of correspondence?
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

/-!
For a positive reference ratio a/b the two entries to be compared are
b²p and a²q. Their minimum is the overlap in cleared units. The finite
identities hold for arbitrary integer lists and specialize to positive
count pairs. No real integration or limiting theorem is used.
-/
namespace R2D.Overlap

variable {α : Type}

def total (f : α → Int) (xs : List α) : Int := (xs.map f).sum
def common (f g : α → Int) (xs : List α) : Int :=
  total (fun u => min (f u) (g u)) xs
def excess (f g : α → Int) (xs : List α) : Int :=
  total (fun u => max 0 (f u - g u)) xs

theorem decomposition (f g : α → Int) (xs : List α) :
    total f xs = common f g xs + excess f g xs := by
  induction xs with
  | nil => simp [total,common,excess]
  | cons u xs ih =>
    simp only [common,excess,total,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem reverse_decomposition (f g : α → Int) (xs : List α) :
    total g xs = common f g xs + excess g f xs := by
  have h := decomposition g f xs
  have e : common g f xs = common f g xs := by
    unfold common
    simp only [Int.min_comm]
  rw [e] at h
  exact h

theorem excess_nonnegative (f g : α → Int) (xs : List α) :
    0 ≤ excess f g xs := by
  induction xs with
  | nil => simp [excess,total]
  | cons u xs ih =>
    simp only [excess,total,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem excess_zero (f g : α → Int) (xs : List α) :
    excess f g xs = 0 ↔ ∀ u ∈ xs, f u ≤ g u := by
  induction xs with
  | nil => simp [excess,total]
  | cons u xs ih =>
    have h := excess_nonnegative f g xs
    rw [List.forall_mem_cons, ← ih]
    simp only [excess,total,List.map_cons,List.sum_cons] at h ⊢
    omega

theorem defect (f g : α → Int) (xs : List α) :
    min (total f xs) (total g xs) - common f g xs =
      min (excess f g xs) (excess g f xs) := by
  rw [decomposition f g xs,reverse_decomposition f g xs]
  omega

theorem common_iff (f g : α → Int) (xs : List α) :
    common f g xs = min (total f xs) (total g xs) ↔
      (∀ u ∈ xs, f u ≤ g u) ∨ (∀ u ∈ xs, g u ≤ f u) := by
  rw [← excess_zero,← excess_zero]
  have := defect f g xs
  have := excess_nonnegative f g xs
  have := excess_nonnegative g f xs
  omega

theorem total_scale (k : Int) (f : α → Int) (xs : List α) :
    total (fun u => k*f u) xs = k*total f xs := by
  induction xs with
  | nil => simp [total]
  | cons u xs ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,Int.mul_add]

abbrev Pair := Int × Int
abbrev Record := List Pair

def left (b : Int) (u : Pair) := b*b*u.1
def right (a : Int) (u : Pair) := a*a*u.2
def read (a b : Int) (xs : Record) := common (left b) (right a) xs
def pooled (a b : Int) (xs : Record) :=
  min (b*b*total Prod.fst xs) (a*a*total Prod.snd xs)

theorem pooled_totals (a b : Int) (xs : Record) :
    pooled a b xs = min (total (left b) xs) (total (right a) xs) := by
  unfold pooled left right
  rw [total_scale,total_scale]

theorem loss (a b : Int) (xs : Record) :
    pooled a b xs - read a b xs =
      min (excess (left b) (right a) xs) (excess (right a) (left b) xs) := by
  rw [pooled_totals]
  exact defect _ _ _

theorem read_le_pooled (a b : Int) (xs : Record) :
    read a b xs ≤ pooled a b xs := by
  have := loss a b xs
  have := excess_nonnegative (left b) (right a) xs
  have := excess_nonnegative (right a) (left b) xs
  omega

theorem equality_iff (a b : Int) (xs : Record) :
    read a b xs = pooled a b xs ↔
      (∀ u ∈ xs, b*b*u.1 ≤ a*a*u.2) ∨ (∀ u ∈ xs, a*a*u.2 ≤ b*b*u.1) := by
  rw [pooled_totals]
  exact common_iff _ _ _

theorem opposite_sides_iff (a b : Int) (xs : Record) :
    read a b xs < pooled a b xs ↔
      (∃ u ∈ xs, b*b*u.1 < a*a*u.2) ∧ (∃ v ∈ xs, a*a*v.2 < b*b*v.1) := by
  have t := read_le_pooled a b xs
  rw [show read a b xs < pooled a b xs ↔ ¬read a b xs = pooled a b xs by omega,
      equality_iff]
  simp only [not_or,Classical.not_forall,Classical.not_imp,exists_prop,Int.not_le]
  exact and_comm

def A : Record := [(4,4),(1,1)]
def B : Record := [(4,1),(1,4)]

theorem same_margins :
    A.map Prod.fst = B.map Prod.fst ∧ (A.map Prod.snd).Perm (B.map Prod.snd) := by
  exact ⟨rfl,List.Perm.swap 1 4 []⟩

theorem outer_comparisons :
    read 1 2 A = 5 ∧ read 1 2 B = 5 ∧ read 2 1 A = 5 ∧ read 2 1 B = 5 := by decide

theorem central_comparison :
    read 1 1 A = 5 ∧ read 1 1 B = 2 ∧ pooled 1 1 A = 5 ∧ pooled 1 1 B = 5 := by decide

theorem pooled_example (a b : Int) :
    read a b A = pooled a b A ∧ pooled a b A = pooled a b B := by
  constructor
  · rw [equality_iff]
    simp [A]
    omega
  · rfl

theorem separating_interval (a b : Int) :
    read a b B < read a b A ↔ a*a < 4*(b*b) ∧ b*b < 4*(a*a) := by
  rw [(pooled_example a b).1,(pooled_example a b).2,opposite_sides_iff]
  have n (z : Int) : 0 ≤ z*z := by
    by_cases h : 0 ≤ z
    · exact Int.mul_nonneg h h
    · have hh : 0 ≤ -z := by omega
      simpa only [Int.neg_mul_neg] using Int.mul_nonneg hh hh
  have := n a
  have := n b
  simp [B]
  omega

theorem gap_identity (l c h : Int) :
    (h+l)*c - (l*h+c*c) = (c-l)*(h-c) := by
  simp only [Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_comm c h]
  omega

theorem gap_bound {l c h : Int} (hl : l ≤ c) (hh : c ≤ h) :
    l*h+c*c ≤ (h+l)*c := by
  have e := gap_identity l c h
  have := Int.mul_nonneg (show 0 ≤ c-l by omega) (show 0 ≤ h-c by omega)
  omega

theorem square_identity (l c h : Int) :
    (l*h+c*c)*(l*h+c*c) - 4*(l*h)*(c*c) = (l*h-c*c)*(l*h-c*c) := by
  generalize l*h = x
  generalize c*c = y
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm y x]
  omega

end R2D.Overlap
