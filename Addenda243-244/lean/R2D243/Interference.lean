/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
# Addendum 243, §4. Coherent and recorded alternatives

An amplitude is a pair of scalar coordinates. The proofs are polynomial
identities. They need no trigonometric or analytic library. To interpret
`z` as a phase, take its coordinates to be cos(t) and ±sin(t). The unit
law and the spectral amplitudes are inputs to the application.

In the integer examples the pair (x,y) represents (x + i y)/d with
d > 0. The proofs clear denominators. In a scalar system containing
a half, the same calculations give the normalized probabilities directly.
-/
namespace R2D243.Interference

/-- The scalar operations used in the polynomial identities. -/
class Scalars (R : Type) [Add R] [Neg R] [Mul R] [OfNat R 0] [OfNat R 1] : Prop where
  addComm : ∀ a b : R, a + b = b + a
  addAssoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  addZero : ∀ a : R, a + 0 = a
  cancel : ∀ a : R, a + -a = 0
  mulComm : ∀ a b : R, a * b = b * a
  mulAssoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mulOne : ∀ a : R, a * 1 = a
  mulZero : ∀ a : R, a * 0 = 0
  mulNeg : ∀ a b : R, a * -b = -(a * b)
  mulAdd : ∀ a b c : R, a * (b + c) = a * b + a * c

instance : Scalars Int where
  addComm := Int.add_comm
  addAssoc := Int.add_assoc
  addZero := Int.add_zero
  cancel := Int.add_right_neg
  mulComm := Int.mul_comm
  mulAssoc := Int.mul_assoc
  mulOne := Int.mul_one
  mulZero := Int.mul_zero
  mulNeg := Int.mul_neg
  mulAdd := Int.mul_add

structure Amp (R : Type) where
  re : R
  im : R

variable {R : Type} [Add R] [Neg R] [Mul R] [OfNat R 0] [OfNat R 1]

def real (x : R) : Amp R := ⟨x, 0⟩
def plus (z w : Amp R) : Amp R := ⟨z.re + w.re, z.im + w.im⟩
def scale (x : R) (z : Amp R) : Amp R := ⟨x * z.re, x * z.im⟩
def times (z w : Amp R) : Amp R :=
  ⟨z.re * w.re + -(z.im * w.im), z.re * w.im + z.im * w.re⟩
def normSq (z : Amp R) : R := z.re * z.re + z.im * z.im
def power (z : Amp R) : Nat → Amp R
  | 0 => real 1
  | n + 1 => times (power z n) z

/-- Add the n copies of the diagonal entry z on a single level. -/
def levelTrace (z : Amp R) : Nat → Amp R
  | 0 => real 0
  | n + 1 => plus (levelTrace z n) z

def scalarCount (R : Type) [Add R] [OfNat R 0] [OfNat R 1] : Nat → R
  | 0 => 0
  | n + 1 => scalarCount R n + 1

variable [Scalars R]
open Scalars

local instance : Std.Commutative (α := R) (· + ·) := ⟨addComm⟩
local instance : Std.Associative (α := R) (· + ·) := ⟨addAssoc⟩
local instance : Std.Commutative (α := R) (· * ·) := ⟨mulComm⟩
local instance : Std.Associative (α := R) (· * ·) := ⟨mulAssoc⟩

theorem add_mul (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mulComm, mulAdd, mulComm c a, mulComm c b]

theorem zero_add (a : R) : 0 + a = a := by rw [addComm, addZero]

theorem one_mul (a : R) : 1 * a = a := by rw [mulComm, mulOne]

theorem zero_mul (a : R) : 0 * a = 0 := by rw [mulComm, mulZero]

theorem neg_neg (a : R) : -(-a) = a := by
  calc
    -(-a) = 0 + -(-a) := (zero_add _).symm
    _ = (a + -a) + -(-a) := by rw [cancel]
    _ = a := by rw [addAssoc, cancel, addZero]

theorem neg_mul (a b : R) : -a * b = -(a * b) := by
  rw [mulComm, mulNeg, mulComm b a]

theorem norm_real (x : R) : normSq (real x) = x * x := by
  simp only [normSq, real, mulZero, addZero]

theorem norm_scale (x : R) (z : Amp R) :
    normSq (scale x z) = (x * x) * normSq z := by
  simp only [normSq, scale, mulAdd]
  ac_rfl

theorem norm_product (z w : Amp R) :
    normSq (times z w) = normSq z * normSq w := by
  let b := z.re * z.im * w.re * w.im
  calc
    normSq (times z w) = normSq z * normSq w + ((b + -b) + (b + -b)) := by
      dsimp [b, normSq, times]
      simp only [add_mul, mulAdd]
      simp only [neg_mul, mulNeg, neg_neg]
      ac_rfl
    _ = normSq z * normSq w := by simp only [cancel, addZero]

/-- A trace counts every independent direction carrying a fixed diagonal
amplitude. In contrast, the next result concerns one eigenstate. -/
theorem trace_at_level (z : Amp R) (n : Nat) :
    levelTrace z n = scale (scalarCount R n) z := by
  induction n with
  | zero => simp only [levelTrace, scalarCount, real, scale, zero_mul]
  | succ n ih =>
    rw [levelTrace, scalarCount, ih]
    simp only [plus, scale, add_mul, one_mul]

theorem phase_power (z : Amp R) (hz : normSq z = 1) (n : Nat) :
    normSq (power z n) = 1 := by
  induction n with
  | zero => rw [power, norm_real, mulOne]
  | succ n ih => rw [power, norm_product, ih, hz, mulOne]

/-- Pull the common phase into the first factor, clearing a possible
denominator d for the phase coordinates. -/
theorem factor_adjacent (z : Amp R) (d : R) :
    plus (scale d z) (times z z) = times z (plus (real d) z) := by
  simp only [plus, scale, times, real, zero_add, mulAdd]
  rw [mulComm z.re d, mulComm z.im d]
  congr 1 <;> ac_rfl

/-- Equation (243.4) with numerator coordinates z and common amplitude
denominator 2d. After division by (2d)^2 the result is (1 + z.re/d)/2. -/
theorem coherent_cleared (z : Amp R) (d : R) (hz : normSq z = d * d) :
    normSq (plus (real d) z) = (d + d) * (d + z.re) := by
  calc
    normSq (plus (real d) z) =
        (d * d + normSq z) + (d * z.re + d * z.re) := by
      simp only [normSq, plus, real, zero_add, add_mul, mulAdd]
      ac_rfl
    _ = (d + d) * (d + z.re) := by
      rw [hz]
      simp only [add_mul, mulAdd]

/-- Equation (243.5) with common amplitude denominator 2d². -/
theorem adjacent_cleared (z : Amp R) (d : R) (hz : normSq z = d * d) :
    normSq (plus (scale d z) (times z z)) = (d*d) * ((d+d) * (d+z.re)) := by
  rw [factor_adjacent, norm_product, hz, coherent_cleared z d hz]

/-- Squaring the amplitudes separately removes the relative phase. -/
theorem recorded_cleared (z : Amp R) (d : R) (hz : normSq z = d * d) :
    normSq (real d) + normSq z = (d+d)*d := by
  rw [norm_real, hz, add_mul]

/-- A common phase of unit norm preserves the squared norm of any amplitude. -/
theorem common_phase (z w : Amp R) (hz : normSq z = 1) :
    normSq (times z w) = normSq w := by
  rw [norm_product, hz, one_mul]

/-- Equation (243.4). The scalar h satisfies h + h = 1. -/
theorem coherent_probability (z : Amp R) (hz : normSq z = 1)
    (h : R) (hh : h + h = 1) :
    normSq (scale h (plus (real 1) z)) = h * (1 + z.re) := by
  have hz' : normSq z = 1 * 1 := by rw [hz, mulOne]
  have hhalf : (h*h)*(1+1) = h := by
    rw [mulAdd, mulOne, ← mulAdd, hh, mulOne]
  rw [norm_scale, coherent_cleared z 1 hz', ← mulAssoc, hhalf]

/-- Equal weights with orthogonal route records. The recorded-channel
probability is defined by adding the individual squared norms. -/
theorem recorded_probability (z : Amp R) (hz : normSq z = 1)
    (h : R) (hh : h + h = 1) :
    normSq (scale h (real 1)) + normSq (scale h z) = h := by
  rw [norm_scale, norm_scale, norm_real, hz, mulOne, mulOne, ← mulAdd, hh, mulOne]

/-- Equation (243.5). Given spectral phases z and z², the equal-weight
return probability equals the expression from (243.4). -/
theorem two_level_return (z : Amp R) (hz : normSq z = 1)
    (h : R) (hh : h + h = 1) :
    normSq (scale h (plus z (times z z))) = h * (1 + z.re) := by
  have hs : scale 1 z = z := by simp only [scale, one_mul]
  have hf := factor_adjacent z 1
  rw [hs] at hf
  rw [hf, norm_scale, common_phase z _ hz, ← norm_scale]
  exact coherent_probability z hz h hh

/-- Factoring out the first of any two adjacent spectral phases leaves
the same relative phase z. -/
theorem adjacent_levels (z : Amp R) (hz : normSq z = 1)
    (h : R) (hh : h + h = 1) (n : Nat) :
    normSq (scale h (plus (power z n) (power z (n+1)))) = h * (1 + z.re) := by
  have hf (w : Amp R) : plus w (times w z) = times w (plus (real 1) z) := by
    simp only [plus, times, real, zero_add, mulAdd, mulOne]
    congr 1 <;> ac_rfl
  rw [power, hf, norm_scale, common_phase _ _ (phase_power z hz n), ← norm_scale]
  exact coherent_probability z hz h hh

/-- Equal and opposite choices of relative phase give unit and zero
probability under the same coherent detector rule. -/
theorem constructive_destructive (h : R) (hh : h + h = 1) :
    normSq (scale h (plus (real 1) (real 1))) = 1 ∧
    normSq (scale h (plus (real 1) (real (-1)))) = 0 := by
  have hp : normSq (real (1 : R)) = 1 := by rw [norm_real, mulOne]
  have hm : normSq (real (-(1 : R))) = 1 := by
    rw [norm_real, neg_mul, mulNeg, neg_neg, mulOne]
  rw [coherent_probability _ hp h hh, coherent_probability _ hm h hh]
  simp only [real, cancel, mulAdd, mulOne, hh, mulZero, and_self]

/-- With d positive the two amplitude denominators 2d and 2d² are nonzero.
The corresponding squared magnitudes are equal after normalization. -/
theorem normalized_integer_return (z : Amp Int) (d : Int)
    (hd : 0 < d) (hz : normSq z = d * d) :
    0 < d+d ∧ 0 < d*(d+d) ∧
    normSq (plus (real d) z) * ((d*(d+d)) * (d*(d+d))) =
    normSq (plus (scale d z) (times z z)) * ((d+d) * (d+d)) := by
  have h2 : 0 < d+d := by omega
  refine ⟨h2, Int.mul_pos hd h2, ?_⟩
  rw [adjacent_cleared z d hz, coherent_cleared z d hz]
  ac_rfl

/-- Integer numerators for the two extrema. All denominators are 4.
There is no function from the two separate intensities to the coherent
intensity, even with the first phase fixed. -/
theorem recorded_data_insufficient :
    ¬ ∃ f : Int → Int → Int, ∀ z : Amp Int, normSq z = 1 →
      f (normSq (real 1)) (normSq z) = normSq (plus (real 1) z) := by
  rintro ⟨f,hf⟩
  have hp := hf (real 1) (by decide)
  have hm := hf (real (-1)) (by decide)
  rw [show normSq (real (-1 : Int)) = normSq (real (1 : Int)) from by decide,
      show normSq (plus (real 1) (real (-1 : Int))) = 0 from by decide] at hm
  rw [show normSq (plus (real 1) (real (1 : Int))) = 4 from by decide] at hp
  exact (by decide : (4 : Int) ≠ 0) (hp.symm.trans hm)

/-- The scaled phase (3 + 4i)/5. Coherent and adjacent probabilities
are 80/100 and 2000/2500. The separate-record value is 50/100. -/
theorem three_four_five :
    let z : Amp Int := ⟨3, 4⟩
    normSq z = 5 * 5 ∧
    normSq (plus (real 5) z) = 80 ∧
    normSq (plus (scale 5 z) (times z z)) = 2000 ∧
    normSq (real 5) + normSq z = 50 := by decide

end R2D243.Interference
