/-
R²D • A separate recurrence calibrates the two directed comparisons.
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Rates

namespace R2D.Joint
open R2D.Rates

/-- With c = n_j / n_i = u_i / u_j, both displayed factors must
    be divided by c before the two records have common units. -/
def adjusted (a c : Ratio) : Ratio := mul a (inv c)

def reciprocal (a b c : Ratio) : Prop :=
  Eqv (mul (adjusted a c) (adjusted b c)) one

theorem raw_test (a b c : Ratio) :
    reciprocal a b c ↔ Eqv (mul a b) (mul c c) := by
  unfold reciprocal adjusted Eqv
  simp only [mul,inv,one,Nat.mul_one,Nat.one_mul]
  have t (a b c : Nat) : a*c*(b*c) = a*b*(c*c) := by ac_rfl
  rw [t,t,Nat.mul_comm (a.den*b.den)]

theorem square_injective (a b : Ratio) :
    Eqv (mul a a) (mul b b) ↔ Eqv a b := by
  unfold Eqv
  simp only [mul]
  have t (x y : Nat) : x*x*(y*y)=x*y*(x*y) := by ac_rfl
  rw [t,t]
  generalize a.num*b.den=x
  generalize b.num*a.den=y
  constructor
  · intro k
    have le {m n : Nat} (h : m<n) : m*m < n*n := by
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left m (Nat.le_of_lt h))
        (Nat.mul_lt_mul_of_pos_right h (by omega))
    by_cases h : x < y
    · have := le h
      omega
    · by_cases g : y < x
      · have := le g
        omega
      · omega
  · intro k
    rw [k]

/-- The raw directional comparison predicts at most one compatible
    positive coincidence ratio. -/
theorem unique_ratio {a b c d : Ratio} (h : reciprocal a b c)
    (k : reciprocal a b d) : Eqv c d :=
  (square_injective c d).mp (Rates.trans (Rates.symm ((raw_test a b c).mp h))
    ((raw_test a b d).mp k))

theorem adjusted_units {u v c : Ratio} (h : Eqv (mul c v) u) (a : Ratio) :
    Eqv (mul (adjusted a c) u) (mul a v) := by
  apply Rates.trans ((mul_left _).mpr (Rates.symm h))
  unfold adjusted
  rw [← assoc, assoc a (inv c) c, comm (inv c) c]
  have g := (mul_left a).mpr (inverse c)
  rw [right_unit] at g
  exact (mul_right v).mpr g

variable {I : Type}
abbrev Table (I : Type) := I → I → Ratio

/-- The physical units on both directed coordinates change together.
    There is no presumption that the raw directional product is one. -/
def fits (A B : Table I) (u : I → Ratio) : Prop :=
  ∀ i j, Eqv (mul (mul (A i j) (B i j)) (mul (u j) (u j))) (mul (u i) (u i))

theorem local_pair {u v c a b : Ratio} (h : Eqv (mul c v) u) :
    Eqv (mul (mul a b) (mul v v)) (mul u u) ↔ reciprocal a b c := by
  rw [raw_test]
  have g : Eqv (mul (mul c v) (mul c v)) (mul u u) :=
    Rates.trans ((mul_right _).mpr h) ((mul_left _).mpr h)
  have f : mul (mul c v) (mul c v) = mul (mul c c) (mul v v) := by
    rw [assoc, ← assoc v, comm v c, assoc c v v, ← assoc]
  rw [f] at g
  exact ⟨fun e => (mul_right _).mp (Rates.trans e (Rates.symm g)),
         fun e => Rates.trans ((mul_right _).mpr e) g⟩

/-- One simultaneous solution exists exactly when the serial table is
consistent and the two displayed factors pass the matched-count test. -/
theorem joint_iff (A B C : Table I) (anchor : I) :
    (∃ u, Calibrates C u ∧ fits A B u) ↔
    Cocycle C ∧ ∀ i j, Eqv (mul (A i j) (B i j)) (mul (C i j) (C i j)) := by
  constructor
  · rintro ⟨u,h,g⟩
    exact ⟨necessary h,fun i j => (raw_test _ _ _).mp
      ((local_pair (h i j)).mp (g i j))⟩
  · rintro ⟨h,g⟩
    have t := anchored h anchor
    exact ⟨_,t,fun i j => (local_pair (t i j)).mpr ((raw_test _ _ _).mpr (g i j))⟩

theorem factorization (a b c : Ratio) (h : reciprocal a b c) :
    Eqv (adjusted b c) (inv (adjusted a c)) :=
  (mul_left _).mp (Rates.trans h (Rates.symm (inverse _)))

def three : Ratio := ⟨3,1,by decide,by decide⟩
def threeFourths : Ratio := ⟨3,4,by decide,by decide⟩
def threeHalves : Ratio := ⟨3,2,by decide,by decide⟩

theorem calibrated_example : reciprocal three threeFourths threeHalves ∧
    Eqv (adjusted three threeHalves) two ∧
    Eqv (adjusted threeFourths threeHalves) half := by
  unfold reciprocal Eqv
  decide

theorem raw_example : ¬ reciprocal three threeFourths one := by
  unfold reciprocal Eqv
  decide

theorem one_changed : ¬ reciprocal three one threeHalves := by
  unfold reciprocal Eqv
  decide

end R2D.Joint
