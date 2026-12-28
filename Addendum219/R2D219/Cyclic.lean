/-
R²D · Addendum 219 · What Does the Magic Angle Count?
Copyright (c) 2026 Josh E. Baker. All rights reserved.
-/
import Std

namespace R2D219.Cyclic

/-- Counts of labels A, B, C in one part of the catalogue. -/
structure Profile where
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq, Repr

def rotate (v : Profile) : Profile := ⟨v.c, v.a, v.b⟩

def K (v : Profile) : Nat := v.a + v.b + v.c
def Q (v : Profile) : Nat := v.a^2 + v.b^2 + v.c^2
def C (v : Profile) : Nat := v.a * v.b + v.b * v.c + v.c * v.a

/-- Matching pairs in two copies, retaining the origins of the two entries. -/
def agree (u v : Profile) : Nat := u.a*v.a + u.b*v.b + u.c*v.c

def join (u v : Profile) : Profile := ⟨u.a+v.a, u.b+v.b, u.c+v.c⟩
def whole (v : Profile) : Profile := join (join v (rotate v)) (rotate (rotate v))

theorem rotate_thrice (v : Profile) : rotate (rotate (rotate v)) = v := rfl

theorem rotate_preserves (v : Profile) :
    K (rotate v) = K v ∧ Q (rotate v) = Q v ∧ C (rotate v) = C v := by
  simp only [rotate, K, Q, C]
  exact ⟨by ac_rfl, by ac_rfl, by ac_rfl⟩

theorem self_agreement (v : Profile) : agree v v = Q v := by
  simp only [agree, Q, Nat.pow_two]

theorem next_agreement (v : Profile) : agree v (rotate v) = C v := by
  simp only [agree, rotate, C]
  ac_rfl

theorem previous_agreement (v : Profile) : agree v (rotate (rotate v)) = C v := rfl

theorem whole_profile (v : Profile) : whole v = ⟨K v, K v, K v⟩ := by
  simp only [whole, join, rotate, K, Profile.mk.injEq]
  omega

theorem part_whole_agreement (v : Profile) : agree v (whole v) = K v ^ 2 := by
  rw [whole_profile]
  simp only [agree, Nat.pow_two]
  change v.a * K v + v.b * K v + v.c * K v = K v * K v
  rw [← Nat.add_mul, ← Nat.add_mul]
  rfl

theorem whole_agreement (v : Profile) :
    agree (whole v) (whole v) = 3 * K v ^ 2 := by
  rw [whole_profile, self_agreement]
  simp only [Q]
  omega

theorem total_square (v : Profile) : K v ^ 2 = Q v + 2 * C v := by
  simp only [K, Q, C, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.two_mul]
  ac_rfl

/-- Cross multiplication of B²/(QT) = K²/(3Q), where B counts part-to-whole
    agreement and T counts all agreements. Ratios require a nonempty part. -/
theorem part_fraction (v : Profile) :
    agree v (whole v) ^ 2 * (3 * Q v) =
      K v ^ 2 * (Q v * agree (whole v) (whole v)) := by
  rw [part_whole_agreement, whole_agreement, Nat.pow_two (K v ^ 2)]
  ac_rfl

/-- The normalized axial factor is C/Q. In scaled form 3B² = QT + 2CT.
    This version needs no division or subtraction. -/
theorem axial_factor (v : Profile) :
    3 * agree v (whole v) ^ 2 =
      Q v * agree (whole v) (whole v) +
      2 * C v * agree (whole v) (whole v) := by
  rw [part_whole_agreement, whole_agreement, ← Nat.add_mul, ← total_square,
    Nat.pow_two (K v ^ 2)]
  ac_rfl

def gap (x y : Nat) : Nat := (x-y)^2 + (y-x)^2

private theorem gap_of_le {x y : Nat} (h : x ≤ y) :
    x^2 + y^2 = 2*(x*y) + gap x y := by
  unfold gap
  rw [Nat.sub_eq_zero_of_le h]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.two_mul, Nat.zero_mul,
    Nat.zero_add]
  ac_rfl

theorem gap_identity (x y : Nat) : x^2 + y^2 = 2*(x*y) + gap x y := by
  rcases Nat.le_total x y with h|h
  · exact gap_of_le h
  · rw [Nat.add_comm (x^2), Nat.mul_comm x y, gap_of_le h]
    simp only [gap, Nat.add_comm ((y-x)^2) ((x-y)^2)]

theorem gap_zero_iff (x y : Nat) : gap x y = 0 ↔ x = y := by
  simp only [gap, Nat.pow_two, Nat.add_eq_zero_iff, Nat.mul_eq_zero]
  omega

/-- The full loss from perfect matching, with the factor of two retained. -/
theorem agreement_gap (v : Profile) :
    2 * Q v = 2 * C v + gap v.a v.b + gap v.b v.c + gap v.c v.a := by
  have hab := gap_identity v.a v.b
  have hbc := gap_identity v.b v.c
  have hca := gap_identity v.c v.a
  unfold Q C
  omega

theorem cross_le_self (v : Profile) : C v ≤ Q v := by
  have := agreement_gap v
  omega

theorem fraction_bounds (v : Profile) : Q v ≤ K v ^ 2 ∧ K v ^ 2 ≤ 3 * Q v := by
  have := cross_le_self v
  rw [total_square]
  omega

theorem positive_counts {v : Profile} (h : 0 < K v) :
    0 < Q v ∧ 0 < agree (whole v) (whole v) := by
  have hp : 0 < K v ^ 2 := Nat.pow_pos h
  have := fraction_bounds v
  rw [whole_agreement]
  omega

theorem cross_eq_self_iff (v : Profile) :
    C v = Q v ↔ v.a = v.b ∧ v.b = v.c := by
  have h := agreement_gap v
  have h₁ := gap_zero_iff v.a v.b
  have h₂ := gap_zero_iff v.b v.c
  have h₃ := gap_zero_iff v.c v.a
  omega

def atMostOne (v : Profile) : Prop :=
  (v.a = 0 ∧ v.b = 0) ∨ (v.b = 0 ∧ v.c = 0) ∨ (v.c = 0 ∧ v.a = 0)

theorem cross_zero_iff (v : Profile) : C v = 0 ↔ atMostOne v := by
  simp only [C, atMostOne, Nat.add_eq_zero_iff, Nat.mul_eq_zero]
  omega

theorem axial_zero_iff {v : Profile} (h : 0 < K v) :
    3 * agree v (whole v) ^ 2 = Q v * agree (whole v) (whole v) ↔
    atMostOne v := by
  have ht := (positive_counts h).2
  rw [axial_factor, ← cross_zero_iff]
  constructor
  · intro he
    have hn : 2 * C v * agree (whole v) (whole v) = 0 := by omega
    simp only [Nat.mul_eq_zero] at hn
    omega
  · intro hc
    simp [hc]

theorem lower_equality (v : Profile) :
    K v ^ 2 = Q v ↔ atMostOne v := by
  rw [← cross_zero_iff, total_square]
  omega

theorem upper_equality (v : Profile) :
    K v ^ 2 = 3 * Q v ↔ v.a = v.b ∧ v.b = v.c := by
  rw [← cross_eq_self_iff, total_square]
  omega

theorem separated :
    let v : Profile := ⟨12,0,0⟩
    whole v = ⟨12,12,12⟩ ∧ Q v = 144 ∧ C v = 0 ∧ K v ^ 2 = Q v := by decide

theorem intermediate :
    let v : Profile := ⟨8,4,0⟩
    whole v = ⟨12,12,12⟩ ∧ Q v = 80 ∧ C v = 32 ∧
      5 * K v ^ 2 = 3 * (3 * Q v) := by decide

theorem identical :
    let v : Profile := ⟨4,4,4⟩
    whole v = ⟨12,12,12⟩ ∧ Q v = 48 ∧ C v = 48 ∧ K v ^ 2 = 3 * Q v := by decide

/-- Cancellation of signed terms permits full support at zero overlap. -/
theorem signed_cancellation :
    ∃ a b c : Int, a = 2 ∧ b = 2 ∧ c = -1 ∧
      a*b + b*c + c*a = 0 ∧ a*b ≠ 0 ∧ b*c ≠ 0 ∧ c*a ≠ 0 := by
  exact ⟨2, 2, -1, by decide⟩

end R2D219.Cyclic
