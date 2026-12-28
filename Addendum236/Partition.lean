/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std
namespace R2D.Addendum236.Partition

inductive Axis where
  | x | y | z
  deriving DecidableEq

open Axis

/-- One entry for each ordered pair with the same label. Repeated entries
of a list remain distinct occurrences. -/
def samePairs (xs ys : List Axis) :=
  (xs.flatMap fun a => ys.filter (· == a)).length

def dot (xs ys : List Axis) :=
  xs.count x * ys.count x + xs.count y * ys.count y + xs.count z * ys.count z

theorem samePairs_dot (xs ys : List Axis) : samePairs xs ys = dot xs ys := by
  induction xs with
  | nil => simp [samePairs, dot]
  | cons a xs ih =>
    have h : samePairs (a::xs) ys = ys.count a + samePairs xs ys := by
      simp [samePairs, List.filter_beq]
    rw [h,ih]
    cases a <;> simp [dot, List.count_cons, Nat.add_mul] <;> omega

theorem total (xs : List Axis) : xs.count x + xs.count y + xs.count z = xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases a <;> simp [List.count_cons] <;> omega

def sq (a : Int) := a*a
def mass (a b c : Int) := a+b+c
def agree (a b c : Int) := sq a + sq b + sq c

theorem ordered_agreement (xs : List Axis) :
    (samePairs xs xs : Int) = agree (xs.count x) (xs.count y) (xs.count z) := by
  rw [samePairs_dot]
  simp [dot, agree, sq]

/-- With total mass W > 0, axial4 and other4 use the denominator 4 W².
The three mixed products in mixed use the denominator W². -/
def axial4 (a b c : Int) := sq (2*a-b-c)
def other4 (b c : Int) := 3*sq (b-c)
def diag4 (a b c : Int) := axial4 a b c + other4 b c
def mixed (a b c : Int) := 3*(a*b+b*c+c*a)

theorem split (a b c : Int) :
    diag4 a b c + 4 * mixed a b c = 4 * sq (mass a b c) := by
  simp only [diag4, axial4, other4, mixed, sq, mass, Int.add_mul, Int.mul_add,
    Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  simp only [← Int.mul_assoc]
  omega


theorem excess (a b c : Int) :
    diag4 a b c = 2 * (3 * agree a b c - sq (mass a b c)) := by
  simp only [diag4, axial4, other4, agree, sq, mass, Int.add_mul, Int.mul_add,
    Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  simp only [← Int.mul_assoc]
  omega

theorem contrast (a b c : Int) :
    diag4 a b c = 2 * (sq (a-b) + sq (b-c) + sq (c-a)) := by
  simp only [diag4, axial4, other4, sq, Int.add_mul, Int.mul_add,
    Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  simp only [← Int.mul_assoc]
  omega

theorem sq_nonneg (a : Int) : 0 ≤ sq a := by
  unfold sq
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have m : 0 ≤ -a := by omega
    simpa only [Int.neg_mul_neg] using Int.mul_nonneg m m

theorem sq_zero (a : Int) : sq a = 0 ↔ a = 0 := by
  simp [sq, Int.mul_eq_zero]

theorem axial_zero (a b c : Int) :
    axial4 a b c = 0 ↔ 3*a = mass a b c := by
  rw [axial4, sq_zero, mass]
  omega

theorem both_zero (a b c : Int) :
    diag4 a b c = 0 ↔ a = b ∧ b = c := by
  rw [diag4, other4, axial4]
  have h₁ := sq_nonneg (2*a-b-c)
  have h₂ := sq_nonneg (b-c)
  have h₃ := sq_zero (2*a-b-c)
  have h₄ := sq_zero (b-c)
  omega

theorem minimum (a b c : Int) :
    sq (mass a b c) ≤ 3 * agree a b c ∧
    (sq (mass a b c) = 3 * agree a b c ↔ a = b ∧ b = c) := by
  have h := excess a b c
  have m := both_zero a b c
  have k : 0 ≤ diag4 a b c := by
    rw [diag4, axial4, other4]
    have p := sq_nonneg (2*a-b-c)
    have q := sq_nonneg (b-c)
    omega
  omega

theorem ordered_minimum (xs : List Axis) :
    sq xs.length ≤ 3 * (samePairs xs xs : Int) ∧
    (sq xs.length = 3 * (samePairs xs xs : Int) ↔
      xs.count x = xs.count y ∧ xs.count y = xs.count z) := by
  have countSum : mass (xs.count x) (xs.count y) (xs.count z) = xs.length := by
    simp only [mass, ← Int.natCast_add, total]
  rw [ordered_agreement, ← countSum]
  simpa only [Int.ofNat_inj] using minimum (xs.count x) (xs.count y) (xs.count z)

theorem mixed_thirds (a b c : Int) (h : diag4 a b c = 0) :
    9 * (a*b) = sq (mass a b c) ∧
    9 * (b*c) = sq (mass a b c) ∧
    9 * (c*a) = sq (mass a b c) := by
  obtain ⟨ab,bc⟩ := (both_zero a b c).mp h
  subst a c
  simp only [sq, mass, Int.add_mul, Int.mul_add]
  omega

/-- On the axial cone, E is at most one third. The gap from this
upper bound is exactly three times the product of the remaining shares. -/
theorem cone_gap (a b c : Int) (h : axial4 a b c = 0) :
    3 * diag4 a b c + 36 * (b*c) = 4 * sq (mass a b c) := by
  have hh : 2*a = b+c := by
    have hh := (axial_zero a b c).mp h
    rw [mass] at hh
    omega
  have scale : 2 * mass a b c = 3 * (b+c) := by
    rw [mass]
    omega
  have sc : 4 * sq (mass a b c) = sq (3*(b+c)) := by
    rw [← scale, sq, sq, show (4:Int) = 2*2 by decide]
    ac_rfl
  rw [sc,diag4,h,other4]
  simp only [sq, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  simp only [← Int.mul_assoc]
  omega

theorem cone_bound (a b c : Int) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : axial4 a b c = 0) :
    3 * diag4 a b c ≤ 4 * sq (mass a b c) ∧
    (3 * diag4 a b c = 4 * sq (mass a b c) ↔ b = 0 ∨ c = 0) := by
  have e := cone_gap a b c h
  have t := Int.mul_nonneg hb hc
  rw [← Int.mul_eq_zero]
  omega

/-- The two rays on the same cone. Denominators are 9 for agreement
and mixed intensities and 36 for the diagonal pair. -/
theorem two_rays :
    axial4 1 2 0 = 0 ∧ axial4 1 1 1 = 0 ∧
    agree 1 2 0 = 5 ∧ agree 1 1 1 = 3 ∧
    diag4 1 2 0 = 12 ∧ diag4 1 1 1 = 0 ∧
    mixed 1 2 0 = 6 ∧ mixed 1 1 1 = 9 := by decide


/-- Let s and t be cleared weights for q(1-q) and (1-2q)².
The two transverse p shares are 2s each and the axial share is t.
The common p denominator is t + 4s. -/
def pTotal (s t : Int) := t + 4*s
def d2 (s : Int) := 6*sq s
def d1 (s t : Int) := 6*(s*t)
def d0 (s t : Int) := sq (t-2*s)

/-- A cap of mass u and its complement v supply the p denominator
(u+v)². The signed axial contrast has the same count as the
alternating second-order sum v²−4uv+u². -/
theorem cap_projection (u v : Int) :
    pTotal (u*v) (sq (v-u)) = sq (u+v) ∧
    sq (v-u)-2*(u*v) = sq v - 4*(u*v) + sq u ∧
    sq (v-u)-2*(u*v) = sq (u+v) - 6*(u*v) ∧
    2*(sq (v-u)-2*(u*v)) = 3*sq (v-u) - sq (u+v) := by
  simp only [pTotal, sq, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  simp only [← Int.mul_assoc]
  omega

/-- The five complex d shares together have unit weight after
division by the square of the p denominator. -/
theorem five_sum (s t : Int) :
    d2 s + d1 s t + d0 s t + d1 s t + d2 s = sq (pTotal s t) := by
  simp only [d2, d1, d0, pTotal, sq, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  simp only [← Int.mul_assoc]
  omega

theorem axial_magic (s t : Int) :
    (d0 s t = 0 ↔ t = 2*s) ∧
    (d0 s t = 0 ↔ 3*t = pTotal s t) ∧
    (d0 s t = 0 ↔ 6*s = pTotal s t) := by
  simp only [d0, sq_zero, pTotal]
  omega

/-- Unlike a rational cap area, the squared shares at the node admit
an exact integral representation. In order m = -2 to 2 they are
(1/6, 1/3, 0, 1/3, 1/6). -/
theorem magic_five (s t : Int) (h : d0 s t = 0) :
    6*d2 s = sq (pTotal s t) ∧ 3*d1 s t = sq (pTotal s t) ∧
    d0 s t = 0 ∧ 3*d1 s t = sq (pTotal s t) ∧ 6*d2 s = sq (pTotal s t) := by
  have eq := (axial_magic s t).1.mp h
  subst t
  rw [Int.mul_comm 2 s] at h
  simp only [d2, d1, pTotal, sq, Int.add_mul, Int.mul_add,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  simp only [← Int.mul_assoc]
  omega

theorem magic_example :
    pTotal 1 2 = 6 ∧ d0 1 2 = 0 ∧ d1 1 2 = 12 ∧ d2 1 = 6 := by decide


/-- The two scans use a common squared polar share a/(a+b).
Their squared transverse shares are respectively (b,0) and (b/2,b/2)
before division by a+b. Clear the half using total 2(a+b). -/
theorem two_scans (a b : Int) :
    mass (2*a) (2*b) 0 = mass (2*a) b b ∧
    diag4 (2*a) (2*b) 0 = 16 * (sq (a+b) - 3*(a*b)) ∧
    diag4 (2*a) b b = 4 * sq (2*a-b) ∧
    diag4 (2*a) (2*b) 0 - diag4 (2*a) b b = 12 * sq b := by
  simp only [diag4, axial4, other4, sq, mass, Int.sub_zero, Int.add_zero,
    Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc,
    Int.mul_comm, Int.mul_left_comm]
  simp only [← Int.mul_assoc]
  omega

theorem cone_azimuth (u v : Int) :
    let a := u+v
    axial4 a (2*u) (2*v) = 0 ∧
    diag4 a (2*u) (2*v) = 12 * sq (u-v) := by
  intro a
  have h : axial4 a (2*u) (2*v) = 0 := by
    rw [axial_zero, mass]
    unfold a
    omega
  refine ⟨h, ?_⟩
  rw [diag4,h,Int.zero_add,other4, ← Int.mul_sub]
  simp only [sq, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  simp only [← Int.mul_assoc]
  omega

/-- The cap excess has denominator (u+v)³. Moving h units into the cap
leaves that denominator fixed. The coefficient of h in the exact
increment is twice the signed axial contrast from cap_projection. -/
def capExcess (u v : Int) := 2*(u*v)*(v-u)

theorem cap_increment (u v h : Int) :
    capExcess (u+h) (v-h) - capExcess u v =
      2*h*(sq (u+v) - 6*(u*v)) + 6*sq h*(u-v) + 4*(sq h*h) := by
  simp only [capExcess, sq, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  simp only [← Int.mul_assoc]
  omega

end R2D.Addendum236.Partition

