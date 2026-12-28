/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
# Reference symmetries of a quadratic cost

For an integer-valued homogeneous quadratic with integral symmetric matrix,
five comparisons suffice to verify invariance under cyclic exchange of
axes and reversal of any two signs. The quadratic hypothesis matters.
-/

namespace R2D.Reference

abbrev Cost := Int → Int → Int → Int

structure Coefficients where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int

def quadratic (k : Coefficients) (x y z : Int) : Int :=
  k.a * (x * x) + k.b * (y * y) + k.c * (z * z) +
    2 * (k.d * (x * y) + k.e * (y * z) + k.f * (z * x))

def scalarMatrix (k : Coefficients) : Prop :=
  k.a = k.b ∧ k.b = k.c ∧ k.d = 0 ∧ k.e = 0 ∧ k.f = 0

def normSq (x y z : Int) : Int := x * x + y * y + z * z

def symmetric (q : Cost) : Prop :=
  ∀ x y z, q x y z = q z x y ∧
    q x y z = q x (-y) (-z) ∧
    q x y z = q (-x) y (-z) ∧
    q x y z = q (-x) (-y) z

/-- Two comparisons of axes and three comparisons of signed triples. -/
def tests (q : Cost) : Prop :=
  q 1 0 0 = q 0 1 0 ∧
  q 0 1 0 = q 0 0 1 ∧
  q 1 1 1 = q 1 (-1) (-1) ∧
  q 1 1 1 = q (-1) 1 (-1) ∧
  q 1 1 1 = q (-1) (-1) 1

theorem symmetric_tests {q : Cost} (h : symmetric q) : tests q :=
  ⟨(h 1 0 0).1, (h 0 1 0).1, (h 1 1 1).2⟩

theorem tests_scalar {k : Coefficients} (h : tests (quadratic k)) :
    scalarMatrix k := by
  simp [tests, quadratic, Int.neg_mul, Int.mul_neg] at h
  unfold scalarMatrix
  omega

theorem scalar_form {k : Coefficients} (h : scalarMatrix k) (x y z : Int) :
    quadratic k x y z = k.a * normSq x y z := by
  obtain ⟨hab, hbc, hd, he, hf⟩ := h
  simp [quadratic, normSq, ← hbc, ← hab, hd, he, hf, Int.mul_add]

theorem scalar_symmetric {k : Coefficients} (h : scalarMatrix k) :
    symmetric (quadratic k) := by
  intro x y z
  simp only [scalar_form h, normSq, Int.neg_mul_neg]
  rw [show x * x + y * y + z * z = z * z + x * x + y * y by omega]
  simp

theorem tests_iff_scalar (k : Coefficients) :
    tests (quadratic k) ↔ scalarMatrix k :=
  ⟨tests_scalar, fun h => symmetric_tests (scalar_symmetric h)⟩

theorem tests_iff_symmetric (k : Coefficients) :
    tests (quadratic k) ↔ symmetric (quadratic k) :=
  ⟨fun h => scalar_symmetric (tests_scalar h), symmetric_tests⟩

theorem quadratic_form {k : Coefficients} (h : tests (quadratic k)) (x y z : Int) :
    quadratic k x y z = k.a * normSq x y z :=
  scalar_form (tests_scalar h) x y z

/-- One instance of the two-coordinate exchange in Addendum 206. -/
theorem quadratic_exchange_345 {k : Coefficients} (h : tests (quadratic k)) :
    quadratic k 5 0 0 = quadratic k 3 4 0 := by
  rw [quadratic_form h, quadratic_form h]
  rfl

def quartic (x y z : Int) : Int :=
  (x * x) * (x * x) + (y * y) * (y * y) + (z * z) * (z * z)

theorem quartic_symmetric : symmetric quartic := by
  intro x y z
  simp [quartic, Int.neg_mul_neg, Int.add_assoc, Int.add_comm, Int.add_left_comm]

theorem quartic_fails_exchange :
    quartic 5 0 0 = 625 ∧ quartic 3 4 0 = 337 ∧ quartic 5 0 0 ≠ quartic 3 4 0 := by
  decide

theorem quartic_not_quadratic : ¬ ∃ k, quartic = quadratic k := by
  rintro ⟨k, hk⟩
  have h := symmetric_tests quartic_symmetric
  have hne := quartic_fails_exchange.2.2
  rw [hk] at h hne
  exact hne (quadratic_exchange_345 h)

end R2D.Reference
