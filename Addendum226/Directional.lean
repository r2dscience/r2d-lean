/-
R²D • Common comparison of opposed directional products
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

/-!
Each nonzero integer triple n specifies a direction. The product of
the two opposed readings in that direction is represented with its
positive denominator n·n cleared. No normalization by a square root
or choice of a real-valued unit vector is needed. The hypotheses are
a common scale T and one dot product across the three contrasts.
This tests the squared comparison. Its orientation is a separate choice.
-/
namespace R2D.Directional

structure Triple where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def origin : Triple := ⟨0,0,0⟩
def first : Triple := ⟨1,0,0⟩
def second : Triple := ⟨0,1,0⟩
def third : Triple := ⟨0,0,1⟩

def sq (a : Int) := a*a
def dot (n X : Triple) := n.x*X.x + n.y*X.y + n.z*X.z
def cross (n X : Triple) : Triple :=
  ⟨n.y*X.z - n.z*X.y, n.z*X.x - n.x*X.z, n.x*X.y - n.y*X.x⟩

def area (T : Int) (X : Triple) : Int := sq T - dot X X
def product (T : Int) (X n : Triple) : Int :=
  dot n n * sq T - sq (dot n X)

theorem square_nonneg (a : Int) : 0 ≤ sq a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  have g : 0 ≤ -a := by omega
  simpa only [Int.neg_mul_neg, sq] using Int.mul_nonneg g g

theorem square_zero (a : Int) : sq a = 0 ↔ a = 0 := by
  simp [sq,Int.mul_eq_zero]

theorem norm_nonneg (X : Triple) : 0 ≤ dot X X :=
  Int.add_nonneg (Int.add_nonneg (square_nonneg _) (square_nonneg _)) (square_nonneg _)

theorem norm_zero (X : Triple) : dot X X = 0 ↔ X = origin := by
  cases X with
  | mk a b c =>
    change sq a + sq b + sq c = 0 ↔ _
    simp only [origin, Triple.mk.injEq, ← square_zero a, ← square_zero b, ← square_zero c]
    have ha := square_nonneg a
    have hb := square_nonneg b
    have hc := square_nonneg c
    omega

theorem denominator_pos {n : Triple} (h : n ≠ origin) : 0 < dot n n := by
  have s := norm_nonneg n
  have g := mt (norm_zero n).mp h
  omega

/-- Lagrange's identity in three signed counts. -/
theorem lagrange (n X : Triple) :
    dot n n * dot X X - sq (dot n X) =
    sq (n.y*X.z - n.z*X.y) + sq (n.z*X.x - n.x*X.z) + sq (n.x*X.y - n.y*X.x) := by
  simp only [dot,sq,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub]
  simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

/-- The excess over the full comparison is a sum of three squares. -/
theorem gap (T : Int) (X n : Triple) :
    product T X n - dot n n * area T X = dot (cross n X) (cross n X) := by
  change product T X n - dot n n * area T X =
    sq (n.y*X.z - n.z*X.y) + sq (n.z*X.x - n.x*X.z) + sq (n.x*X.y - n.y*X.x)
  rw [← lagrange, product, area, Int.mul_sub]
  omega

theorem lower (T : Int) (X n : Triple) :
    dot n n * area T X ≤ product T X n := by
  have e := gap T X n
  have s := norm_nonneg (cross n X)
  omega

theorem equality_iff (T : Int) (X n : Triple) :
    product T X n = dot n n * area T X ↔ cross n X = origin := by
  rw [← norm_zero, ← gap T X n]
  omega

theorem along (T : Int) (X : Triple) :
    product T X X = dot X X * area T X := by
  simp only [product,area,sq,Int.mul_sub]

theorem at_origin (T : Int) (n : Triple) :
    product T origin n = dot n n * area T origin := by
  simp [product, area, origin, sq, dot]

/-- One integer direction attains the bound, including zero displacement. -/
theorem attained (T : Int) (X : Triple) :
    ∃ n : Triple, n ≠ origin ∧ product T X n = dot n n * area T X := by
  by_cases h : X = origin
  · subst X
    exact ⟨first, by decide, at_origin T first⟩
  · exact ⟨X, h, along T X⟩

/-- Any proposed lower bound L on all normalized products holds
    exactly when it holds for the full comparison. -/
theorem least (T L : Int) (X : Triple) :
    (∀ n : Triple, n ≠ origin → dot n n * L ≤ product T X n) ↔ L ≤ area T X := by
  constructor
  · intro h
    obtain ⟨n,hn,e⟩ := attained T X
    have g := h n hn
    rw [e] at g
    exact Int.le_of_mul_le_mul_left g (denominator_pos hn)
  · intro h n hn
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left h (norm_nonneg n)) (lower T X n)

theorem all_nonnegative (T : Int) (X : Triple) :
    dot X X ≤ sq T ↔ ∀ n : Triple, n ≠ origin → 0 ≤ product T X n := by
  have g := least T 0 X
  simp only [Int.mul_zero,area] at g
  rw [g]
  omega

theorem all_positive (T : Int) (X : Triple) :
    dot X X < sq T ↔ ∀ n : Triple, n ≠ origin → 0 < product T X n := by
  constructor
  · intro h n hn
    have g : 0 < area T X := by unfold area; omega
    exact Int.lt_of_lt_of_le (Int.mul_pos (denominator_pos hn) g) (lower T X n)
  · intro h
    obtain ⟨n,hn,e⟩ := attained T X
    have g := h n hn
    rw [e] at g
    apply Classical.byContradiction
    intro u
    have w : area T X ≤ 0 := by unfold area; omega
    have z := Int.mul_le_mul_of_nonneg_left w (norm_nonneg n)
    rw [Int.mul_zero] at z
    omega

/-- All three axial products equal 64. The diagonal direction gives
    (3 × 100) − 18² = −24, or −8 when divided by 3. -/
theorem axes_fail :
    let X : Triple := ⟨6,6,6⟩
    product 10 X first = 64 ∧ product 10 X second = 64 ∧ product 10 X third = 64 ∧
    area 10 X = -8 ∧ product 10 X ⟨1,1,1⟩ = -24 := by decide

end R2D.Directional
