/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
A common grouping and a minimum requirement for renewal.
No ordering of the two leg counts is presumed. The first result is
order-theoretic and can be applied even to an unattained infimum.
Subsequent rational comparisons are expressed by clearing denominators.
-/
namespace R2D228.Requirements

def Infimum {α : Type} [LE α] (V : α → Prop) (d : α) : Prop :=
  (∀ x, V x → d ≤ x) ∧ (∀ a, (∀ x, V x → a ≤ x) → a ≤ d)

/-- The two maps represent multiplication and division by the same positive factor. -/
theorem infimum_transfer {α : Type} [LE α] {V W : α → Prop} {d e : α}
    (f g : α → α) (adj : ∀ y x, y ≤ f x ↔ g y ≤ x)
    (dx : Infimum V d) (dy : Infimum W e)
    (preserve : ∀ x, V x → W (f x)) : e ≤ f d := by
  apply (adj e d).mpr
  apply dx.2
  intro x hx
  exact (adj e x).mp (dy.1 _ (preserve x hx))

def Minimum (V : Nat → Prop) (d : Nat) : Prop :=
  0 < d ∧ V d ∧ ∀ x, V x → d ≤ x

def Carries (V W : Nat → Prop) (a c : Nat) : Prop :=
  ∀ x, V x → ∃ y, W y ∧ a*x = c*y

theorem uniform_total {α : Type} (groups : List (List α)) (b : Nat)
    (h : ∀ row ∈ groups, row.length = b) :
    groups.flatten.length = groups.length * b := by
  induction groups with
  | nil => simp
  | cons row groups ih =>
    rw [List.flatten_cons,List.length_append,List.length_cons,
      ih (fun r k => h r (by simp [k])),h row (by simp),Nat.succ_mul,Nat.add_comm]

/-- The two complete groupings can order their common incidences differently. -/
theorem double_count {α : Type} {left right : List (List α)} {b d : Nat}
    (same : left.flatten.Perm right.flatten)
    (hl : ∀ row ∈ left, row.length = b) (hr : ∀ row ∈ right, row.length = d) :
    left.length * b = right.length * d := by
  rw [←uniform_total left b hl, ←uniform_total right d hr, same.length_eq]

theorem joint {n a c x y : Nat} (rows : n = a*x) (columns : n = c*y) :
    a*x = c*y := rows.symm.trans columns

theorem exchange {a c x y : Nat} (h : a*x = c*y) : c*y = a*x := h.symm

theorem minimum_step {V W : Nat → Prop} {d e a c : Nat}
    (dx : Minimum V d) (dy : Minimum W e) (step : Carries V W a c) :
    c*e ≤ a*d := by
  obtain ⟨z,hz,h⟩ := step d dx.2.1
  rw [h]
  exact Nat.mul_le_mul_left c (dy.2.2 z hz)

theorem normalized {a c d e x y : Nat} (hc : 0 < c)
    (m : c*e ≤ a*d) (h : a*x = c*y) : x*e ≤ y*d := by
  apply Nat.le_of_mul_le_mul_left _ hc
  calc
    c*(x*e) = c*e*x := by ac_rfl
    _ ≤ a*d*x := Nat.mul_le_mul_right x m
    _ = a*x*d := by ac_rfl
    _ = c*(y*d) := by rw [h,Nat.mul_assoc]

theorem composition {a c d e f i j : Nat} (h : c*e ≤ a*d) (k : j*f ≤ i*e) :
    (c*j)*f ≤ (a*i)*d := by
  calc
    (c*j)*f = c*(j*f) := Nat.mul_assoc _ _ _
    _ ≤ c*(i*e) := Nat.mul_le_mul_left c k
    _ = i*(c*e) := by ac_rfl
    _ ≤ i*(a*d) := Nat.mul_le_mul_left i h
    _ = (a*i)*d := by ac_rfl

theorem sign {a c d : Nat} (hd : 0 < d) (h : c*d ≤ a*d) : c ≤ a :=
  Nat.le_of_mul_le_mul_right h hd

theorem renewed {V W : Nat → Prop} {d a c : Nat} (dx : Minimum V d)
    (dy : Minimum W d) (step : Carries V W a c) : c ≤ a :=
  sign dx.1 (minimum_step dx dy step)

theorem same_factor {V : Nat → Prop} {d a c : Nat} (hd : Minimum V d)
    (h : Carries V V a c) (k : Carries V V c a) : a = c :=
  Nat.le_antisymm (renewed hd hd k) (renewed hd hd h)

theorem reverse_iff {V : Nat → Prop} {d a c : Nat} (hd : Minimum V d)
    (h : Carries V V a c) : Carries V V c a ↔ a = c := by
  constructor
  · exact same_factor hd h
  · intro eq
    subst c
    exact h

theorem proper_iff {V : Nat → Prop} {d a c : Nat} (hd : Minimum V d)
    (h : Carries V V a c) :
    (∃ y, V y ∧ ¬ ∃ x, V x ∧ a*x = c*y) ↔ c < a := by
  constructor
  · rintro ⟨y,hy,no⟩
    have le := renewed hd hd h
    have ne : a ≠ c := fun eq => no ⟨y,hy,by rw [eq]⟩
    omega
  · intro lt
    refine ⟨d,hd.2.1,?_⟩
    rintro ⟨x,hx,e⟩
    have t := Nat.mul_lt_mul_of_pos_right lt hd.1
    have s := Nat.mul_le_mul_left a (hd.2.2 x hx)
    omega

theorem strict_tally {a c x y : Nat} (hc : 0 < c)
    (h : c ≤ a) (eq : a*x = c*y) (different : x ≠ y) :
    c < a ∧ x < y := by
  have le : x ≤ y := Nat.le_of_mul_le_mul_left
    (show c*x ≤ c*y by rw [←eq]; exact Nat.mul_le_mul_right x h) hc
  have ne : c ≠ a := by
    rintro rfl
    exact different (Nat.mul_left_cancel hc eq)
  omega

/-- A strictly growing recurrence distinguishes the entire tally. -/
theorem distinguishes (b : Nat → Nat) (strict : ∀ n, b n < b (n+1)) :
    ∀ i j, b i = b j → i = j := by
  have mono : ∀ i j, i < j → b i < b j := by
    intro i j lt
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : i = j
      · rw [h]; exact strict j
      · exact Nat.lt_trans (ih (by omega)) (strict j)
  intro i j eq
  have h := mono i j
  have g := mono j i
  omega

def twos (x : Nat) := ∃ k, 0 < k ∧ x = 2*k
def threes (x : Nat) := ∃ k, 0 < k ∧ x = 3*k

theorem two_min : Minimum twos 2 := by
  refine ⟨by decide,⟨1,by decide,rfl⟩,?_⟩
  rintro x ⟨k,hk,rfl⟩
  omega

theorem three_min : Minimum threes 3 := by
  refine ⟨by decide,⟨1,by decide,rfl⟩,?_⟩
  rintro x ⟨k,hk,rfl⟩
  omega

theorem six_up : Carries twos threes 3 2 := by
  rintro x ⟨k,hk,rfl⟩
  exact ⟨3*k,⟨k,hk,rfl⟩,by omega⟩

theorem six_down : Carries threes twos 2 3 := by
  rintro x ⟨k,hk,rfl⟩
  exact ⟨2*k,⟨k,hk,rfl⟩,by omega⟩

theorem six_round : Carries twos twos (3*2) (2*3) :=
  fun x h => ⟨x,h,rfl⟩

end R2D228.Requirements
