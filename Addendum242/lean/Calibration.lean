/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
# R²D Addendum 242 · Comparing elementary spacings

For one history the enclosing gap is N copies of a nonzero quantity u
and the local gap is L copies of the same u. A second history may have a
different scale v. The physical identification of the two gaps with the
specified cycles and their common calibration are hypotheses of the model.

No division is used. The interpretation of N/L and K/J as rates requires
positive denominators L and J. The algebraic identities also cover zero
counts. Equal pairs of readings suffice using addition alone. Comparison
of ratios without individual readings uses the product laws below.
-/

namespace R2D.A242.Calibration

variable {A : Type} [Zero A] [Add A]

/-- Repeated addition in the space of readings. -/
def times : Nat → A → A
  | 0, _ => 0
  | n+1, x => times n x + x

/-- Addition is cancellative and commutative. A positive number of
copies of a nonzero quantity cannot sum to zero. -/
structure AddLaws (A : Type) [Zero A] [Add A] : Prop where
  assoc (x y z : A) : (x+y)+z = x+(y+z)
  swap (x y : A) : x+y = y+x
  unit (x : A) : x+0 = x
  cancel (x y z : A) : x+y = x+z → y = z
  torsionFree (n : Nat) (x : A) : 0 < n → times n x = 0 → x = 0

variable (laws : AddLaws A)
include laws

theorem times_sum (i j : Nat) (x : A) :
    times (i+j) x = times i x + times j x := by
  induction j with
  | zero => exact (laws.unit _).symm
  | succ j ih => rw [Nat.add_succ, times, ih, times, laws.assoc]

theorem nested_copies (i j : Nat) (x : A) :
    times i (times j x) = times (i*j) x := by
  induction i with
  | zero => rw [Nat.zero_mul, times, times]
  | succ i ih => rw [times, ih, Nat.succ_mul, times_sum laws]

theorem times_nonzero {n : Nat} {u : A} (hn : 0 < n) (hu : u ≠ 0) :
    times n u ≠ 0 :=
  fun e => hu (laws.torsionFree n u hn e)

/-- Different natural counts of a nonzero unit produce different readings. -/
theorem distinct_counts {i j : Nat} {u : A} (hu : u ≠ 0)
    (eq : times i u = times j u) : i = j := by
  have strict : ∀ a b : Nat, a < b → times a u ≠ times b u := by
    intro a b lt e
    rw [show b = a + (b-a) by omega, times_sum laws] at e
    exact times_nonzero laws (by omega : 0 < b-a) hu
      (laws.cancel _ _ _ (e.symm.trans (laws.unit _).symm))
  exact Nat.le_antisymm
    (Nat.le_of_not_gt fun lt => strict j i lt eq.symm)
    (Nat.le_of_not_gt fun lt => strict i j lt eq)

/-- An occupation ladder with an arbitrary, fixed baseline. -/
def level (offset gap : A) (m : Nat) : A := offset + times m gap

theorem level_change (offset gap : A) (m d : Nat) :
    level offset gap (m+d) = level offset gap m + times d gap := by
  unfold level
  rw [times_sum laws, laws.assoc]

theorem elementary_step (offset gap : A) (m : Nat) :
    level offset gap (m+1) = level offset gap m + gap := by
  unfold level
  rw [times, laws.assoc]

/-- Matching both endpoints of adjacent transitions identifies the
elementary gap, even at different baselines and occupation indices. -/
theorem equal_steps {a b x y : A} {m n : Nat}
    (start : level a x m = level b y n)
    (finish : level a x (m+1) = level b y (n+1)) : x = y := by
  rw [elementary_step laws, elementary_step laws, start] at finish
  exact laws.cancel _ _ _ finish

/-- The cross-multiplied form of gap_enclosing/gap_local = N/L. -/
theorem cross_scaled (N L : Nat) (u : A) :
    times L (times N u) = times N (times L u) := by
  rw [nested_copies laws, nested_copies laws, Nat.mul_comm L N]

/-- Equal gap pairs under possibly different nonzero calibrations
determine a common rate. Only the first calibration must be cancelled. -/
theorem equal_pairs {N L K J : Nat} {u v : A} (hu : u ≠ 0)
    (enclosing : times N u = times K v)
    (localGap : times L u = times J v) : N*J = K*L := by
  apply distinct_counts laws hu
  calc
    times (N*J) u = times J (times N u) := by
      rw [nested_copies laws, Nat.mul_comm J N]
    _ = times J (times K v) := by rw [enclosing]
    _ = times K (times J v) := cross_scaled laws K J v
    _ = times (K*L) u := by rw [← localGap, nested_copies laws]

/-- Four energy endpoints suffice. There is no need to observe an
absolute occupation index or the calibration in either history. -/
theorem endpoints_recover {N L K J : Nat} {u v a b c d : A} {i j m n : Nat}
    (hu : u ≠ 0)
    (hs : level a (times N u) i = level b (times K v) j)
    (hf : level a (times N u) (i+1) = level b (times K v) (j+1))
    (ls : level c (times L u) m = level d (times J v) n)
    (lf : level c (times L u) (m+1) = level d (times J v) (n+1)) :
    N*J = K*L :=
  equal_pairs laws hu (equal_steps laws hs hf) (equal_steps laws ls lf)

section Products

variable [Mul A]

/-- Only these multiplication properties are used to compare ratios. -/
structure ProductLaws (A : Type) [Zero A] [Add A] [Mul A] : Prop where
  swap (x y : A) : x*y = y*x
  distribute (x y z : A) : (x+y)*z = x*z + y*z
  cancel (x y z : A) : x ≠ 0 → x*y = x*z → y = z

variable (prod : ProductLaws A)
include prod

theorem zero_product (x : A) : (0:A)*x = 0 := by
  have eq := prod.distribute 0 0 x
  rw [laws.unit] at eq
  exact laws.cancel _ _ _ (eq.symm.trans (laws.unit _).symm)

theorem nonzero_product {u v : A} (hu : u ≠ 0) (hv : v ≠ 0) :
    u*v ≠ 0 := by
  intro e
  have zero : u*0 = 0 := (prod.swap u 0).trans (zero_product laws prod u)
  exact hv (prod.cancel u v 0 hu (e.trans zero.symm))

theorem copies_product (i : Nat) (x y : A) :
    times i x * y = times i (x*y) := by
  induction i with
  | zero => exact zero_product laws prod y
  | succ i ih => rw [times, prod.distribute, ih, times]

theorem product_of_spacings (i j : Nat) (u v : A) :
    times i u * times j v = times (i*j) (u*v) := by
  rw [copies_product laws prod, prod.swap u, copies_product laws prod,
    prod.swap v, nested_copies laws]

/-- A readable ratio suffices, even if individual gap readings vary.
The nonzero scales u and v cancel independently across the histories. -/
theorem ratio_iff {N L K J : Nat} {u v : A} (hu : u ≠ 0) (hv : v ≠ 0) :
    times N u * times J v = times K v * times L u ↔ N*J = K*L := by
  rw [product_of_spacings laws prod, product_of_spacings laws prod, prod.swap v u]
  exact ⟨distinct_counts laws (nonzero_product laws prod hu hv),
    fun e => congrArg (fun n => times n (u*v)) e⟩

end Products
end R2D.A242.Calibration
