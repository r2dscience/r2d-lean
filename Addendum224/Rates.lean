/-
R²D • When do cycle coincidences define a common calibration?
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

/-!
Each entry of a complete comparison table C records a matched passage.
For clocks i and j the first clock counts (C i j).den cycles and the
second counts (C i j).num cycles. Counts are positive. If u assigns
a constant duration per cycle, matching requires
    (C i j).den * u i = (C i j).num * u j.
Hence C i j represents the ratio u i / u j, with no chosen physical unit.
All equations use natural-number products. No lowest terms are required.
-/
namespace R2D.Rates

structure Ratio where
  num : Nat
  den : Nat
  num_pos : 0 < num
  den_pos : 0 < den

def one : Ratio := ⟨1,1,by decide,by decide⟩
def two : Ratio := ⟨2,1,by decide,by decide⟩
def half : Ratio := ⟨1,2,by decide,by decide⟩

def mul (a b : Ratio) : Ratio :=
  ⟨a.num*b.num, a.den*b.den, Nat.mul_pos a.num_pos b.num_pos,
    Nat.mul_pos a.den_pos b.den_pos⟩

def inv (a : Ratio) : Ratio := ⟨a.den,a.num,a.den_pos,a.num_pos⟩

def Eqv (a b : Ratio) : Prop := a.num*b.den = b.num*a.den

theorem refl (a : Ratio) : Eqv a a := rfl
theorem symm {a b : Ratio} (h : Eqv a b) : Eqv b a := Eq.symm h

theorem trans {a b c : Ratio} (h : Eqv a b) (k : Eqv b c) : Eqv a c := by
  unfold Eqv at *
  apply Nat.eq_of_mul_eq_mul_right b.den_pos
  calc
    a.num*c.den*b.den = a.num*b.den*c.den := by ac_rfl
    _ = b.num*a.den*c.den := by rw [h]
    _ = b.num*c.den*a.den := by ac_rfl
    _ = c.num*b.den*a.den := by rw [k]
    _ = c.num*a.den*b.den := by ac_rfl

theorem mul_right {a b : Ratio} (c : Ratio) :
    Eqv (mul a c) (mul b c) ↔ Eqv a b := by
  have reorder (x y : Ratio) :
      (mul x c).num*(mul y c).den = x.num*y.den*(c.num*c.den) := by
    simp only [mul]
    ac_rfl
  unfold Eqv
  rw [reorder a b, reorder b a]
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.mul_pos c.num_pos c.den_pos),
    fun h => congrArg (fun n => n*(c.num*c.den)) h⟩

theorem comm (a b : Ratio) : mul a b = mul b a := by
  simp only [mul, Nat.mul_comm]

theorem assoc (a b c : Ratio) : mul (mul a b) c = mul a (mul b c) := by
  simp only [mul, Nat.mul_assoc]

theorem mul_left {a b : Ratio} (c : Ratio) :
    Eqv (mul c a) (mul c b) ↔ Eqv a b := by
  rw [comm c a,comm c b]
  exact mul_right c

theorem right_unit (a : Ratio) : mul a one = a := by
  simp [mul,one]

theorem inverse (a : Ratio) : Eqv (mul a (inv a)) one := by
  simp [Eqv,mul,inv,one,Nat.mul_comm]

variable {I : Type} {C : I → I → Ratio} {u v : I → Ratio}

/-- A single positive constant duration per cycle, for each clock. -/
def Calibrates (C : I → I → Ratio) (u : I → Ratio) : Prop :=
  ∀ i j, Eqv (mul (C i j) (u j)) (u i)

/-- Direct and composed comparisons agree for every triple, repeats included. -/
def Cocycle (C : I → I → Ratio) : Prop :=
  ∀ i j k, Eqv (mul (C i j) (C j k)) (C i k)

theorem coincidence_iff :
    Calibrates C u ↔ ∀ i j,
      (C i j).den * (u i).num * (u j).den =
      (C i j).num * (u j).num * (u i).den := by
  unfold Calibrates Eqv mul
  simp only
  constructor
  · intro h i j
    rw [h i j]
    ac_rfl
  · intro h i j
    rw [← h i j]
    ac_rfl

theorem necessary (h : Calibrates C u) : Cocycle C := by
  intro i j k
  apply (mul_right (u k)).mp
  rw [assoc]
  exact trans ((mul_left (C i j)).mpr (h j k)) (trans (h i j) (symm (h i k)))

/-- Fix the duration of one anchor cycle to be a unit, using its column. -/
theorem anchored (h : Cocycle C) (a : I) : Calibrates C (fun i => C i a) :=
  fun i j => h i j a

theorem coherent_iff (C : I → I → Ratio) (a : I) :
    Cocycle C ↔ ∃ w, Calibrates C w := by
  exact ⟨fun h => ⟨_,anchored h a⟩,fun ⟨_,h⟩ => necessary h⟩

theorem diagonal (h : Cocycle C) (i : I) : Eqv (C i i) one := by
  apply (mul_left (C i i)).mp
  rw [right_unit]
  exact h i i i

theorem reversed (h : Cocycle C) (i j : I) : Eqv (C j i) (inv (C i j)) := by
  apply (mul_left (C i j)).mp
  exact trans (h i j i) (trans (diagonal h i) (symm (inverse (C i j))))

/-- Changing every duration by one common factor preserves every coincidence. -/
theorem rescale (h : Calibrates C u) (d : Ratio) :
    Calibrates C (fun i => mul (u i) d) := by
  intro i j
  rw [← assoc]
  exact (mul_right d).mpr (h i j)

theorem relative_unique (h : Calibrates C u) (k : Calibrates C v) (i j : I) :
    Eqv (mul (u i) (v j)) (mul (v i) (u j)) := by
  have e := (mul_right (v j)).mpr (symm (h i j))
  rw [assoc, comm (u j) (v j), ← assoc] at e
  exact trans e ((mul_right (u j)).mpr (k i j))

theorem common_factor (h : Calibrates C u) (k : Calibrates C v) (a : I) :
    ∃ d, ∀ i, Eqv (u i) (mul (v i) d) := by
  refine ⟨mul (u a) (inv (v a)), fun i => ?_⟩
  have e := (mul_right (inv (v a))).mpr (relative_unique h k i a)
  rw [assoc,assoc] at e
  have g := (mul_left (u i)).mpr (inverse (v a))
  rw [right_unit] at g
  exact trans (symm g) e

theorem two_ne_one : ¬ Eqv two one := by
  unfold Eqv
  decide

theorem no_absolute_unit (h : Calibrates C u) :
    ∃ w, Calibrates C w ∧ ∀ i, ¬ Eqv (w i) (u i) := by
  refine ⟨_,rescale h two,fun i k => two_ne_one ?_⟩
  apply (mul_left (u i)).mp
  rw [right_unit]
  exact k

/-- All individual pair comparisons have exact inverses. The direct
0-to-2 comparison disagrees with the one via clock 1. -/
def bad : Fin 3 → Fin 3 → Ratio :=
  fun i j => if i = 0 ∧ j = 2 then two else if i = 2 ∧ j = 0 then half else one

theorem bad_pairwise :
    (∀ i, Eqv (bad i i) one) ∧ (∀ i j, Eqv (mul (bad i j) (bad j i)) one) := by
  unfold Eqv
  decide

theorem bad_triangle : ¬ Cocycle bad := by
  intro h
  have g := h 0 1 2
  exact two_ne_one (symm g)

theorem bad_no_calibration : ¬ ∃ w, Calibrates bad w :=
  fun h => bad_triangle ((coherent_iff bad 0).mpr h)

end R2D.Rates
