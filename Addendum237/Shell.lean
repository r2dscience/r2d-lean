/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-! Integer moment calculation after the integrations by parts in Addendum 237.
    d = 2ℓ+2. P is the monic multiple of the generalized Laguerre
    polynomial. The finite functional below records the integral of x^m P.
    No integration or physical unit assignment is part of this module. -/
namespace R2D.Addendum237.Shell

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

def fall : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | m+1, k+1 => (m+1)*fall m k

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => rw [fact]; exact Nat.mul_pos (by omega) ih

theorem short (m k : Nat) (h : m < k) : fall m k = 0 := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    cases m with
    | zero => rfl
    | succ m => rw [fall, ih m (by omega), Nat.mul_zero]

theorem diagonal (k : Nat) : fall k k = fact k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fall, fact, ih]

theorem next (k : Nat) : fall (k+1) k = fact (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fall, ih]; rfl

def J (d k m : Nat) : Int := (↑(fall m k) : Int) * ↑(fact (d+m-1))

theorem lower (d k m : Nat) (h : m < k) : J d k m = 0 := by
  simp [J,short _ _ h]

theorem norm_pos (d k : Nat) : 0 < J d k k := by
  rw [J,diagonal]
  apply Int.mul_pos <;> exact Int.ofNat_pos.mpr (fact_pos _)

theorem successor (d k : Nat) (h : 0 < d) :
    J d k (k+1) = (((k:Int)+1)*((d:Int)+k))*J d k k := by
  have hf : fact (d+(k+1)-1) = (d+k)*fact (d+k-1) := by
    rw [show d+(k+1)-1 = (d+k-1)+1 by omega, fact,
        show d+k-1+1=d+k by omega]
  rw [J, J, next, diagonal, fact, hf]
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
  ac_rfl

def sumTo (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | n+1 => sumTo f n + f (n+1)

theorem last (f : Nat → Int) (n : Nat) (h : ∀ i, i < n → f i = 0) :
    sumTo f n = f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo, ih (fun i hi => h i (by omega)), h n (by omega), Int.zero_add]

/-- Moment of order r for a polynomial specified in ordinary powers. -/
def moment (d k : Nat) (a : Nat → Int) (r : Nat) :=
  sumTo (fun i => a i * J d k (i+r)) k

theorem normal (d k : Nat) (a : Nat → Int) (top : a k = 1) :
    moment d k a 0 = J d k k := by
  unfold moment
  rw [last]
  · simp [top]
  · intro i h
    rw [Nat.add_zero,lower _ _ _ h,Int.mul_zero]

/-- Penultimate coefficient of the monic solution, read from its recurrence. -/
def Monic (d k : Nat) (a : Nat → Int) : Prop :=
  a k = 1 ∧ ∀ i, k = i+1 → a i = -((k:Int)*((d:Int)+i))

theorem first_moment (d k : Nat) (a : Nat → Int) (hd : 0 < d) (h : Monic d k a) :
    moment d k a 1 = ((d:Int)+2*k)*moment d k a 0 := by
  rw [normal _ _ _ h.1]
  unfold moment
  cases k with
  | zero =>
    rw [sumTo, h.1, successor d 0 hd]
    simp
  | succ i =>
    rw [sumTo, last]
    · rw [h.1, h.2 i rfl, successor d (i+1) hd, Int.one_mul]
      have combine :
          -(((↑(i+1:Nat)):Int)*((d:Int)+i)) +
            (((↑(i+1:Nat)):Int)+1)*((d:Int)+↑(i+1:Nat)) =
            (d:Int)+2*↑(i+1:Nat) := by
        simp only [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.mul_add,
          Int.one_mul,Int.mul_one]
        omega
      rw [← Int.add_mul,combine]
    · intro j hj
      rw [lower _ _ _ (by omega), Int.mul_zero]

theorem shell_moment (l k n : Nat) (shell : n = k+l+1) (a : Nat → Int)
    (h : Monic (2*l+2) k a) :
    moment (2*l+2) k a 1 = (2*(n:Int))*moment (2*l+2) k a 0 ∧
    0 < moment (2*l+2) k a 0 := by
  constructor
  · rw [first_moment _ _ _ (by omega) h]
    congr 1
    omega
  · rw [normal _ _ _ h.1]
    exact norm_pos _ _

/-- Clear denominators in (2 / (a n)) I₀ / I₁ = 1 / (a n²). -/
theorem common_length (l k n : Nat) (shell : n = k+l+1) (a : Nat → Int)
    (h : Monic (2*l+2) k a) (unit : Int) :
    (unit*n)*moment (2*l+2) k a 1 =
    2*(unit*n*n)*moment (2*l+2) k a 0 := by
  rw [(shell_moment l k n shell a h).1]
  ac_rfl

theorem second_shell :
    (1+0+1 : Nat) = 2 ∧ (0+1+1 : Nat) = 2 ∧
    (J 2 1 1 = 2 ∧ J 4 0 0 = 6) := by decide

end R2D.Addendum237.Shell
