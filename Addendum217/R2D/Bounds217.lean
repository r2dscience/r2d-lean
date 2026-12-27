/- Copyright (c) 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
# Addendum 217. Common and joint resolution

The entries are component sizes. Each reached row and each reached column
belongs to one component. Each admitted pair contributes one edge,
regardless of how many occurrences have that same pair of readings.
-/

namespace R2D.Addendum217

structure ComponentSize where
  rows : Nat
  cols : Nat
  edges : Nat
  deriving Repr, DecidableEq

/-- Individual component bounds, established separately from connectedness. -/
def ComponentSize.Valid (b : ComponentSize) : Prop :=
  0 < b.rows ∧ 0 < b.cols ∧ b.rows + b.cols - 1 ≤ b.edges ∧ b.edges ≤ b.rows * b.cols

def hTotal (bs : List ComponentSize) : Nat := (bs.map ComponentSize.rows).sum
def aTotal (bs : List ComponentSize) : Nat := (bs.map ComponentSize.cols).sum
def jTotal (bs : List ComponentSize) : Nat := (bs.map ComponentSize.edges).sum

private theorem rectangle_identity (x y : Nat) :
    (x + 1) * (y + 1) = x * y + x + y + 1 := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

/-- An edge in excess of the connected minimum uses one of the extra
row/column pairs. The cross terms in the product are nonnegative. -/
private theorem component_excess (b : ComponentSize) (hb : b.Valid) :
    b.edges + 1 ≤ (b.rows - 1) * (b.cols - 1) + b.rows + b.cols := by
  obtain ⟨hr, hs, _, he⟩ := hb
  have hid := rectangle_identity (b.rows - 1) (b.cols - 1)
  rw [Nat.sub_add_cancel hr, Nat.sub_add_cancel hs] at hid
  omega

/-- Sum the lower bound and bound the excess by the product of the two
total numbers of extra labels. This form also holds for the empty list. -/
theorem excess_bounds (bs : List ComponentSize) (hv : ∀ b ∈ bs, b.Valid) :
    bs.length ≤ hTotal bs ∧ bs.length ≤ aTotal bs ∧
    hTotal bs + aTotal bs ≤ jTotal bs + bs.length ∧
    jTotal bs + bs.length ≤
      (hTotal bs - bs.length) * (aTotal bs - bs.length) + hTotal bs + aTotal bs := by
  induction bs with
  | nil => simp [hTotal, aTotal, jTotal]
  | cons b bs ih =>
    have hb := hv b (by simp)
    obtain ⟨hH, hA, hL, hU⟩ := ih (fun x hx => hv x (List.mem_cons_of_mem b hx))
    have he := component_excess b hb
    obtain ⟨hr, hs, hl, _⟩ := hb
    have dH : b.rows + hTotal bs - (bs.length + 1) =
        (b.rows - 1) + (hTotal bs - bs.length) := by omega
    have dA : b.cols + aTotal bs - (bs.length + 1) =
        (b.cols - 1) + (aTotal bs - bs.length) := by omega
    rw [show hTotal (b :: bs) = b.rows + hTotal bs by simp [hTotal],
        show aTotal (b :: bs) = b.cols + aTotal bs by simp [aTotal],
        show jTotal (b :: bs) = b.edges + jTotal bs by simp [jTotal],
        List.length_cons, dH, dA, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega

/-- Sharp lower and upper bounds on the number of distinct joint readings.
The number of independently readable common classes is the component count. -/
theorem joint_bounds (bs : List ComponentSize) (hne : bs ≠ [])
    (hv : ∀ b ∈ bs, b.Valid) :
    hTotal bs + aTotal bs - bs.length ≤ jTotal bs ∧
    jTotal bs ≤ (hTotal bs - bs.length + 1) * (aTotal bs - bs.length + 1) +
      bs.length - 1 := by
  have hc : 0 < bs.length := by cases bs <;> simp_all
  obtain ⟨hh, ha, hl, hu⟩ := excess_bounds bs hv
  rw [rectangle_identity]
  omega

/-- Put every extra row and column in the first component and assign
one isolated pair to each remaining component. -/
def concentrated (h a c j : Nat) : List ComponentSize :=
  ⟨h - c + 1, a - c + 1, j - (c - 1)⟩ :: List.replicate (c - 1) ⟨1, 1, 1⟩

private theorem singletons (k : Nat) :
    let bs : List ComponentSize := List.replicate k ⟨1, 1, 1⟩
    hTotal bs = k ∧ aTotal bs = k ∧ jTotal bs = k ∧ ∀ b ∈ bs, b.Valid := by
  induction k with
  | zero => simp [hTotal, aTotal, jTotal]
  | succ k ih =>
    simp only [List.replicate_succ, List.mem_cons] at *
    obtain ⟨h, a, j, hv⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [hTotal, Nat.add_comm]
    · simp [aTotal, Nat.add_comm]
    · simp [jTotal, Nat.add_comm]
    · intro b hb
      rcases hb with rfl | hb
      · simp [ComponentSize.Valid]
      · exact hv b hb

/-- The same explicit profile achieves every integer in the interval.
At the lower endpoint the large component is a row and a column.
At the upper endpoint it is a complete rectangle. -/
theorem concentrated_valid (h a c j : Nat) (hc : 0 < c) (ch : c ≤ h) (ca : c ≤ a)
    (lo : h + a - c ≤ j) (hi : j ≤ (h - c + 1) * (a - c + 1) + c - 1) :
    let bs := concentrated h a c j
    bs.length = c ∧ hTotal bs = h ∧ aTotal bs = a ∧ jTotal bs = j ∧
      ∀ b ∈ bs, b.Valid := by
  obtain ⟨sh, sa, sj, sv⟩ := singletons (c - 1)
  simp only [concentrated, List.length_cons, List.length_replicate, List.mem_cons]
  unfold hTotal at sh
  unfold aTotal at sa
  unfold jTotal at sj
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · simp only [hTotal, List.map_cons, List.sum_cons, sh]
    omega
  · simp only [aTotal, List.map_cons, List.sum_cons, sa]
    omega
  · simp only [jTotal, List.map_cons, List.sum_cons, sj]
    omega
  · intro b hb
    rcases hb with rfl | hb
    · simp only [ComponentSize.Valid]
      omega
    · exact sv b hb

/-- Exact arithmetic characterization of the sizes of admissible profiles. -/
theorem profile_iff (h a c j : Nat) :
    (∃ bs : List ComponentSize,
      bs ≠ [] ∧ bs.length = c ∧ hTotal bs = h ∧ aTotal bs = a ∧
      jTotal bs = j ∧ ∀ b ∈ bs, b.Valid) ↔
    0 < c ∧ c ≤ h ∧ c ≤ a ∧ h + a - c ≤ j ∧
      j ≤ (h - c + 1) * (a - c + 1) + c - 1 := by
  constructor
  · rintro ⟨bs, hne, rfl, rfl, rfl, rfl, hv⟩
    obtain ⟨hh, ha, _, _⟩ := excess_bounds bs hv
    have hc : 0 < bs.length := by cases bs <;> simp_all
    exact ⟨hc, hh, ha, joint_bounds bs hne hv⟩
  · rintro ⟨hc, ch, ca, lo, hi⟩
    exact ⟨concentrated h a c j, List.cons_ne_nil _ _, concentrated_valid h a c j hc ch ca lo hi⟩

/-- The two endpoints differ by exactly the product of the two excesses. -/
theorem joint_interval_width (h a c : Nat) (hc : 0 < c) (ch : c ≤ h) (ca : c ≤ a) :
    (h - c + 1) * (a - c + 1) + c - 1 =
      (h + a - c) + (h - c) * (a - c) := by
  rw [rectangle_identity]
  omega

/-- Joint resolution strictly exceeds both separate resolutions exactly
when the common classification is strictly coarser than each. -/
theorem strict_joint_gain (bs : List ComponentSize) (hne : bs ≠ [])
    (hv : ∀ b ∈ bs, b.Valid) :
    (hTotal bs < jTotal bs ∧ aTotal bs < jTotal bs) ↔
    (bs.length < hTotal bs ∧ bs.length < aTotal bs) := by
  have hc : 0 < bs.length := by cases bs <;> simp_all
  obtain ⟨hh, ha, _, _⟩ := excess_bounds bs hv
  obtain ⟨lo, hi⟩ := joint_bounds bs hne hv
  rw [joint_interval_width _ _ _ hc hh ha] at hi
  constructor
  · intro hg
    constructor
    · apply Decidable.byContradiction
      intro he
      rw [show hTotal bs - bs.length = 0 by omega, Nat.zero_mul] at hi
      omega
    · apply Decidable.byContradiction
      intro he
      rw [show aTotal bs - bs.length = 0 by omega, Nat.mul_zero] at hi
      omega
  · intro hl
    omega

end R2D.Addendum217
