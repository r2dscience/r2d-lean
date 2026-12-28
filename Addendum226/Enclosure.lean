/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Order
import Shell

/-!
From the same set of extremal comparisons one can ask two different
questions. Can a report be supplied by a joint pair at some scale?
Does it give a nonnegative agreement with every extremal comparison?
For the full integer shell these two questions have identical answers.
-/
namespace R2D.Enclosure
open Directional Comparison

def read (u : Shell.Mark) : Change := ⟨u.time,u.vec⟩
def mark (p : Change) : Shell.Mark := ⟨p.t,p.v⟩

def supplied (p : Change) :=
  ∃ (k : Int) (u v : Shell.Mark), 0 < k ∧ Shell.Boundary u ∧ Shell.Boundary v ∧
    Shell.scale k (mark p) = Shell.join u v

def passes (p : Change) :=
  ∀ u : Shell.Mark, Shell.Boundary u → 0 ≤ pair p (read u)

theorem mark_read (u : Shell.Mark) : mark (read u) = u := rfl
theorem read_mark (p : Change) : read (mark p) = p := rfl

theorem boundary_forward {u : Shell.Mark} (h : Shell.Boundary u) :
    Forward (read u) := ⟨h.1,by change 0 ≤ Shell.Q u; rw [h.2]; omega⟩

theorem additive (p : Change) (u v : Shell.Mark) :
    pair p (read (Shell.join u v)) = pair p (read u) + pair p (read v) := by
  simp only [pair,read,Shell.join,dot,Int.mul_add]
  omega

theorem homogeneous (p q : Change) (k : Int) :
    pair p (read (Shell.scale k (mark q))) = k*pair p q := by
  simp only [pair,read,Shell.scale,mark,dot,Int.mul_add,Int.mul_assoc,Int.mul_left_comm,
    Int.mul_comm]

theorem represented {p : Change} (f : Forward p) : supplied p :=
  Shell.split (m:=mark p) f

theorem tests_extend {p q : Change} (h : passes p) (s : supplied q) :
    0 ≤ pair p q := by
  obtain ⟨k,u,v,hk,hu,hv,e⟩ := s
  apply Int.le_of_mul_le_mul_left _ hk
  rw [Int.mul_zero,←homogeneous,e,additive]
  exact Int.add_nonneg (h u hu) (h v hv)

theorem tests_iff (p : Change) : passes p ↔ Forward p := by
  constructor
  · intro h
    rw [Order.all_tests]
    exact fun _ g => tests_extend h (represented (Order.strict_forward g))
  · exact fun f _ h => future_pair f (boundary_forward h)

theorem pair_supplied {p : Change} (s : supplied p) : passes p := by
  intro u h
  rw [pair_symm]
  exact tests_extend ((tests_iff _).mpr (boundary_forward h)) s

theorem same_family (p : Change) : supplied p ↔ passes p :=
  ⟨pair_supplied,fun h => represented ((tests_iff p).mp h)⟩

theorem forced {K : Family} (lower : Inside supplied K) (upper : Inside K passes) :
    K = Forward := by
  funext p
  exact propext ⟨fun h => (tests_iff p).mp (upper _ h),fun h => lower _ (represented h)⟩

theorem joint_iff (p : Change) :
    supplied p ↔ 0 ≤ p.t ∧ ∀ n, n ≠ origin → 0 ≤ product p.t p.v n := by
  rw [same_family,tests_iff,directions]

theorem extremal_iff (p : Change) :
    passes p ↔ ∀ q, Strict q → 0 ≤ pair p q := by rw [tests_iff,Order.all_tests]

theorem pairing_on_shell (p : Change) (u : Shell.Mark) :
    pair p (read u) + pair p (Comparison.flip (read u)) = 2*u.time*p.t := by
  simp only [pair,read,Comparison.flip,dot,Int.mul_neg, Int.mul_assoc]
  rw [Int.mul_comm u.time p.t]
  omega

theorem agreeing_axes (p : Change) :
    pair p (read (Shell.north 1))=p.t+p.v.z ∧
    pair p (Comparison.flip (read (Shell.north 1)))=p.t-p.v.z := by
  simp [pair,read,Comparison.flip,Shell.north,dot,Int.mul_neg]
  omega

end R2D.Enclosure
