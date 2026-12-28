/-
R²D • Primitive calibration of two recurring classes
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

/-!
Each row (a,b) counts complete recurrences of two selected classes over one
shared comparison domain. A serial join counts each completed recurrence
exactly once. Repetition tests have physical force only when those joins
are admitted. All counts are dimensionless. A primitive integer profile
need not itself be a realized or even an admissible comparison domain.
-/
namespace R2D.Primitive

def blocks (a b : Nat) := Nat.gcd a b
def first (a b : Nat) := a / blocks a b
def second (a b : Nat) := b / blocks a b

/-- Same relative calibration, with denominators cleared. -/
def coherent (a b c d : Nat) : Prop := a*d = b*c

/-- Absolute value of the determinant using truncated natural subtraction. -/
def defect (a b c d : Nat) := (a*d - b*c) + (b*c - a*d)

/-- Test the block count on n serial copies of (a,b) followed by (c,d). -/
def additiveAt (a b c d n : Nat) : Prop :=
  blocks (n*a+c) (n*b+d) = n*blocks a b + blocks c d

variable {a b c d u v k n : Nat}

theorem blocks_pos (ha : 0 < a) (b : Nat) : 0 < blocks a b :=
  Nat.gcd_pos_of_pos_left b ha

theorem recover_first (a b : Nat) : blocks a b * first a b = a :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)

theorem recover_second (a b : Nat) : blocks a b * second a b = b :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)

theorem first_pos (ha : 0 < a) (b : Nat) : 0 < first a b :=
  Nat.pos_of_mul_pos_left (by rw [recover_first]; exact ha : 0 < blocks a b * first a b)

theorem second_pos (hb : 0 < b) (a : Nat) : 0 < second a b :=
  Nat.pos_of_mul_pos_left (by rw [recover_second]; exact hb : 0 < blocks a b * second a b)

theorem scale (k a b : Nat) : blocks (k*a) (k*b) = k * blocks a b :=
  Nat.gcd_mul_left k a b

theorem primitive (ha : 0 < a) (b : Nat) :
    blocks (first a b) (second a b) = 1 := by
  apply Nat.mul_left_cancel (blocks_pos ha b)
  rw [← scale, recover_first, recover_second, Nat.mul_one]

theorem unique (ha : 0 < a) (hu : a = k*u) (hv : b = k*v)
    (h : blocks u v = 1) :
    k = blocks a b ∧ u = first a b ∧ v = second a b := by
  have e : blocks a b = k := by rw [hu,hv,scale,h,Nat.mul_one]
  have hk : 0 < k := e ▸ blocks_pos ha b
  refine ⟨e.symm, Nat.mul_left_cancel hk ?_, Nat.mul_left_cancel hk ?_⟩
  · rw [← hu,← e,recover_first]
  · rw [← hv,← e,recover_second]

theorem common_left (h : coherent a b c d) :
    a * blocks c d = c * blocks a b := by
  unfold coherent at h
  rw [← scale,← scale,h,Nat.mul_comm a c,Nat.mul_comm b c]

theorem common_right (h : coherent a b c d) :
    b * blocks c d = d * blocks a b := by
  unfold coherent at h
  rw [← scale,← scale,← h,Nat.mul_comm a d,Nat.mul_comm b d]

theorem extend_profile (ha : 0 < a) (h : coherent a b c d) :
    blocks c d * first a b = c ∧ blocks c d * second a b = d := by
  constructor
  · apply Nat.mul_right_cancel (blocks_pos ha b)
    rw [Nat.mul_assoc, Nat.mul_comm (first a b), recover_first,
        Nat.mul_comm (blocks c d), common_left h]
  · apply Nat.mul_right_cancel (blocks_pos ha b)
    rw [Nat.mul_assoc, Nat.mul_comm (second a b), recover_second,
        Nat.mul_comm (blocks c d), common_right h]

theorem common_profile {l : Nat} (ha : k*u = a) (hb : k*v = b)
    (hc : l*u = c) (hd : l*v = d) : coherent a b c d := by
  unfold coherent
  rw [← ha,← hb,← hc,← hd]
  ac_rfl

theorem same_primitive_iff (ha : 0 < a) (hc : 0 < c) :
    coherent a b c d ↔ first a b = first c d ∧ second a b = second c d := by
  constructor
  · intro h
    obtain ⟨p,q⟩ := extend_profile ha h
    exact (unique hc p.symm q.symm (primitive ha b)).2
  · rintro ⟨p,q⟩
    exact common_profile (recover_first a b) (recover_second a b)
      (by rw [p]; exact recover_first c d : blocks c d * first a b = c)
      (by rw [q]; exact recover_second c d : blocks c d * second a b = d)

/-- The positive period weights for the two classes may be chosen as
    the opposite entries of the common profile. Their unit is arbitrary. -/
theorem common_weights_iff (ha : 0 < a) (hb : 0 < b) :
    coherent a b c d ↔
      ∃ s t : Nat, 0 < s ∧ 0 < t ∧ a*s = b*t ∧ c*s = d*t := by
  constructor
  · intro h
    refine ⟨b,a,hb,ha,Nat.mul_comm _ _,?_⟩
    unfold coherent at h
    rw [Nat.mul_comm c b,Nat.mul_comm d a,h]
  · rintro ⟨s,t,hs,_,h,g⟩
    unfold coherent
    apply Nat.mul_right_cancel hs
    calc
      _ = a*s*d := by ac_rfl
      _ = b*t*d := by rw [h]
      _ = b*(d*t) := by ac_rfl
      _ = b*(c*s) := by rw [g]
      _ = _ := by ac_rfl

theorem coherent_additive (ha : 0 < a) (h : coherent a b c d) (n : Nat) :
    additiveAt a b c d n := by
  obtain ⟨p,q⟩ := extend_profile ha h
  have f : (n*blocks a b + blocks c d) * first a b = n*a+c := by
    rw [Nat.add_mul,Nat.mul_assoc,recover_first,p]
  have g : (n*blocks a b + blocks c d) * second a b = n*b+d := by
    rw [Nat.add_mul,Nat.mul_assoc,recover_second,q]
  unfold additiveAt
  rw [← f,← g,scale,primitive ha b,Nat.mul_one]

theorem defect_zero : defect a b c d = 0 ↔ coherent a b c d := by
  unfold defect coherent
  omega

theorem defect_unchanged (a b c d n : Nat) :
    defect a b (n*a+c) (n*b+d) = defect a b c d := by
  have e : a*(n*b) = b*(n*a) := by ac_rfl
  unfold defect
  rw [Nat.mul_add,Nat.mul_add,e,Nat.add_sub_add_left,Nat.add_sub_add_left]

theorem divides_defect (a b c d : Nat) : blocks c d ∣ defect a b c d := by
  have x : blocks c d ∣ a*d := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right c d) a
  have y : blocks c d ∣ b*c := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left c d) b
  exact Nat.dvd_add (Nat.dvd_sub x y) (Nat.dvd_sub y x)

theorem serial_divides_defect (a b c d n : Nat) :
    blocks (n*a+c) (n*b+d) ∣ defect a b c d := by
  rw [← defect_unchanged a b c d n]
  exact divides_defect _ _ _ _

theorem bounded_if_incoherent (h : ¬ coherent a b c d) (n : Nat) :
    blocks (n*a+c) (n*b+d) ≤ defect a b c d :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (mt defect_zero.mp h)) (serial_divides_defect _ _ _ _ _)

theorem one_test (ha : 0 < a) (hn : defect a b c d < n*blocks a b + blocks c d) :
    additiveAt a b c d n ↔ coherent a b c d := by
  constructor
  · intro he
    apply Classical.byContradiction
    intro h
    have := bounded_if_incoherent h n
    unfold additiveAt at he
    omega
  · intro h
    exact coherent_additive ha h n

theorem serial_iff (ha : 0 < a) :
    (∀ n, additiveAt a b c d n) ↔ coherent a b c d := by
  constructor
  · intro h
    let n := defect a b c d + 1
    have g := Nat.le_mul_of_pos_right n (blocks_pos ha b)
    apply (one_test ha (n := n) ?_).mp (h n)
    omega
  · exact coherent_additive ha

/-- Every positive integral clock calibration is an integral multiple
    of the exchanged primitive profile. -/
theorem period_factorization (ha : 0 < a) (hu : a*u = b*v) :
    u = blocks u v * second a b ∧ v = blocks u v * first a b := by
  obtain ⟨p,q⟩ := extend_profile ha (show coherent a b v u from hu)
  rw [show blocks v u = blocks u v from Nat.gcd_comm v u] at p q
  exact ⟨q.symm,p.symm⟩

/-- An anchor and all its minors suffice, with no ordering of the rows. -/
theorem family_iff {ι : Type} (x y : ι → Nat) (o : ι)
    (hx : 0 < x o) (hy : 0 < y o) :
    (∀ i, coherent (x o) (y o) (x i) (y i)) ↔
      ∃ u v, 0 < u ∧ 0 < v ∧ blocks u v = 1 ∧
        ∀ i, blocks (x i) (y i) * u = x i ∧ blocks (x i) (y i) * v = y i := by
  constructor
  · intro h
    exact ⟨first (x o) (y o),second (x o) (y o),first_pos hx _,second_pos hy _,
      primitive hx _,fun i => extend_profile hx (h i)⟩
  · rintro ⟨u,v,_,_,_,f⟩ i
    exact common_profile (f o).1 (f o).2 (f i).1 (f i).2

/-- A profile's unit of duration in the two integer period readings is
    their product. This identity is in count units only. -/
theorem duration_units (a b : Nat) :
    a * second a b = blocks a b * (first a b * second a b) ∧
    b * first a b = blocks a b * (first a b * second a b) := by
  constructor
  · rw [← Nat.mul_assoc,recover_first]
  · rw [Nat.mul_comm (first a b) (second a b),← Nat.mul_assoc,recover_second]

theorem coherent_example :
    coherent 2 3 4 6 ∧ blocks 2 3 = 1 ∧ blocks 4 6 = 2 ∧
    first 4 6 = 2 ∧ second 4 6 = 3 ∧ blocks 6 9 = 3 := by
  unfold coherent first second blocks
  decide

theorem false_positive :
    additiveAt 1 1 1 3 1 ∧ ¬ additiveAt 1 1 1 3 2 ∧ ¬ coherent 1 1 1 3 := by
  unfold additiveAt coherent blocks
  decide

theorem swapped_example :
    blocks 2 3 = 1 ∧ blocks 3 2 = 1 ∧ blocks 5 5 = 5 ∧ ¬ coherent 2 3 3 2 := by
  unfold coherent blocks
  decide

end R2D.Primitive
