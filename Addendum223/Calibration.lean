/-
R²D • Which changes of clock labels preserve duration?
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

/-!
The domain is the integer lattice of a given repeatable comparison. A new
label map may change both origin and scale. Agreement on a displacement
means that the difference reported for it is independent of its starting
label. This is a test on all shifts of a given window. It says nothing
about whether a specific physical clock realizes a uniform comparison.
-/
namespace R2D.Calibration

abbrev Clock := Int → Int

def uniformAt (f : Clock) (t : Int) : Prop :=
  ∀ a b : Int, f (a+t) - f a = f (b+t) - f b

def uniform (f : Clock) : Prop := ∀ t : Int, uniformAt f t

def affine (f : Clock) (k : Int) : Prop :=
  ∀ n : Int, f n = f 0 + n*k

def increasing (f : Clock) : Prop :=
  ∀ ⦃a b : Int⦄, a < b → f a < f b

variable {f : Clock} {s t k : Int}

/-- The tested displacements form an additive subgroup. -/
theorem zero (f : Clock) : uniformAt f 0 := by
  intro a b
  simp

theorem add (hs : uniformAt f s) (ht : uniformAt f t) : uniformAt f (s+t) := by
  intro a b
  rw [← Int.add_assoc, ← Int.add_assoc]
  have := hs a b
  have := ht (a+s) (b+s)
  omega

theorem neg (ht : uniformAt f t) : uniformAt f (-t) := by
  intro a b
  have e := ht (a + -t) (b + -t)
  rw [show a + -t + t = a by omega, show b + -t + t = b by omega] at e
  omega

theorem multiple (ht : uniformAt f t) (n : Int) : uniformAt f (n*t) := by
  have nat (r : Nat) : uniformAt f ((r : Int)*t) := by
    induction r with
    | zero => simpa using zero f
    | succ r ih =>
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
      exact add ih ht
  cases n with
  | ofNat r => exact nat r
  | negSucc r =>
    rw [Int.negSucc_eq,Int.neg_mul]
    exact neg (nat (r+1))

/-- It suffices to test offsets whose integer combinations reach one. -/
theorem generate (hs : uniformAt f s) (ht : uniformAt f t)
    {u v : Int} (h : u*s + v*t = 1) : uniform f := by
  have h1 := add (multiple hs u) (multiple ht v)
  rw [h] at h1
  intro n
  simpa using multiple h1 n

theorem consecutive (ht : uniformAt f t) (hu : uniformAt f (t+1)) :
    uniform f :=
  generate (u := -1) (v := 1) ht hu (by omega)

theorem step_affine (h : uniformAt f 1) : affine f (f 1 - f 0) := by
  have nat (r : Nat) : f r = f 0 + (r : Int)*(f 1 - f 0) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
      have e := h r 0
      rw [Int.zero_add] at e
      omega
  intro n
  cases n with
  | ofNat r => exact nat r
  | negSucc r =>
    let i : Int := (r + 1 : Nat)
    have hi : f i = f 0 + i*(f 1 - f 0) := nat (r+1)
    have ht : uniformAt f i := by simpa using multiple h i
    have e := ht (-i) 0
    rw [show -i+i=0 by omega,Int.zero_add] at e
    change f (-i) = f 0 + (-i)*(f 1 - f 0)
    rw [Int.neg_mul]
    omega

theorem interval (h : affine f k) (a b : Int) :
    f b - f a = (b-a)*k := by
  rw [h b,h a,Int.sub_mul]
  omega

theorem affine_uniform (h : affine f k) : uniform f := by
  intro t a b
  rw [interval h,interval h b]
  rw [show a+t-a=t by omega,show b+t-b=t by omega]

theorem uniform_iff (f : Clock) : uniform f ↔ ∃ k, affine f k := by
  constructor
  · intro h
    exact ⟨_,step_affine (h 1)⟩
  · rintro ⟨_,h⟩
    exact affine_uniform h

theorem orientation (h : affine f k) : increasing f ↔ 0 < k := by
  constructor
  · intro hi
    have e := interval h 0 1
    rw [Int.sub_zero,Int.one_mul] at e
    have := hi (show (0:Int) < 1 by decide)
    omega
  · intro hk a b hab
    have e := interval h a b
    have := Int.mul_pos (show 0 < b-a by omega) hk
    omega

/-- Cleared equality of interval ratios in two clock labellings.
Interpret as a ratio when both reference intervals are nonzero. -/
theorem same_ratio (h : affine f k) (a b c d : Int) :
    (f b - f a)*(d-c) = (b-a)*(f d - f c) := by
  rw [interval h,interval h c]
  ac_rfl

/-- One nondegenerate interval can calibrate an affine clock. -/
theorem from_ratio {c d : Int} (hcd : c ≠ d)
    (h : ∀ a b : Int, (f b - f a)*(d-c) = (b-a)*(f d - f c)) :
    uniform f := by
  intro t a b
  apply Int.eq_of_mul_eq_mul_right (show d-c ≠ 0 by omega)
  rw [h,h b,show a+t-a=t by omega,show b+t-b=t by omega]

theorem same_unit_iff (f : Clock) :
    (∀ a b : Int, f b - f a = b-a) ↔ ∀ n, f n = f 0 + n := by
  constructor
  · intro h n
    have := h 0 n
    omega
  · intro h a b
    rw [h a,h b]
    omega

/-- A faster unit clock and a clock with alternating steps of three and one. -/
def evenClock (n : Int) := 2*n
def alternating (n : Int) := 2*n + n%2

theorem both_increasing : increasing evenClock ∧ increasing alternating := by
  constructor <;> intro a b hab <;> simp only [evenClock,alternating] <;> omega

theorem every_even_anchor (n : Int) : alternating (2*n) = evenClock (2*n) := by
  unfold alternating evenClock
  omega

theorem two_step (n : Int) : alternating (n+2) - alternating n = 4 := by
  unfold alternating
  omega

theorem odd_split :
    alternating 1 - alternating 0 = 3 ∧ alternating 2 - alternating 1 = 1 ∧
    evenClock 1 - evenClock 0 = 2 ∧ evenClock 2 - evenClock 1 = 2 := by decide

theorem one_window_insufficient :
    uniformAt alternating 2 ∧ ¬uniform alternating := by
  constructor
  · intro a b
    rw [two_step,two_step]
  · intro h
    have := h 1 0 1
    contradiction

end R2D.Calibration
