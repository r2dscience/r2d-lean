/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Decisions

/-!
Uniformly bounded supplementary answers at the joining positions.
Only preservation of equality under joining is needed from multiplication.
A fixed tail permits every substitution without assuming an empty passage.
-/
namespace R2D229.Substitution
open Decisions

variable {H B F : Type}

def Compatible (join : H → H → H) (bg : H → B) : Prop :=
  ∀ x y z w, bg x = bg y → bg z = bg w → bg (join x z) = bg (join y w)

theorem compatible_of_product (join : H → H → H) (bg : H → B)
    (factor : H → F) (mul : F → F → F) (scale : F → B)
    (start : ∀ x, bg x = scale (factor x))
    (cancel : ∀ u v, scale u = scale v → u = v)
    (product : ∀ x y, factor (join x y) = mul (factor x) (factor y)) :
    Compatible join bg := by
  intro x y z w xy zw
  rw [start, start y] at xy
  rw [start, start w] at zw
  rw [start, start (join y w), product, product, cancel _ _ xy, cancel _ _ zw]

structure Family (H B : Type) where
  join : H → H → H
  bg : H → B
  count : H → Nat
  add : ∀ x y, count (join x y) = count x + count y
  common : Compatible join bg

variable (f : Family H B)

def Exact : Prop := ∀ x y, f.bg x = f.bg y → f.count x = f.count y

-- Labels may be reassigned independently at each background.
def Supplement (K : Nat) : Prop :=
  ∀ center : H, ∃ code : H → Nat,
    (∀ x, f.bg x = f.bg center → code x < K) ∧
    ∀ x y, f.bg x = f.bg center → f.bg y = f.bg center →
      code x = code y → f.count x = f.count y

def mix (x y tail : H) : List Bool → H
  | [] => tail
  | b :: u => f.join (if b then y else x) (mix x y tail u)

theorem mix_count (x y tail : H) (u : List Bool) :
    f.count (mix f x y tail u) = tally (f.count x) (f.count y) u + f.count tail := by
  induction u with
  | nil => simp [mix, tally]
  | cons b u ih => cases b <;> simp [mix, tally, f.add, ih, Nat.add_assoc]

theorem mix_background {x y : H} (e : f.bg x = f.bg y) (tail : H)
    (u v : List Bool) (len : u.length = v.length) :
    f.bg (mix f x y tail u) = f.bg (mix f x y tail v) := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons b u ih =>
    cases v with
    | nil => simp at len
    | cons c v =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      apply f.common _ _ _ _ _ (ih v len)
      cases b <;> cases c <;> simp [e]

-- At each size m, one background admits all m+1 distinct tallies.
theorem one_fiber {x y : H} (e : f.bg x = f.bg y) (h : f.count x < f.count y)
    (tail : H) (m : Nat) :
    ∃ g : Nat → H,
      (∀ i, i ≤ m → f.bg (g i) = f.bg (g 0) ∧
        f.count (g i) = m*f.count x + i*(f.count y-f.count x) + f.count tail) ∧
      ∀ i j, i ≤ m → j ≤ m → f.count (g i) = f.count (g j) → i = j := by
  let g := fun i => mix f x y tail (word m i)
  have formula (i : Nat) (hi : i ≤ m) :
      f.count (g i) = m*f.count x + i*(f.count y-f.count x) + f.count tail := by
    dsimp [g]
    rw [mix_count, tally_formula (Nat.le_of_lt h), word_length hi, word_copies]
  refine ⟨g, ?_, ?_⟩
  · intro i hi
    exact ⟨mix_background f e tail _ _
      ((word_length hi).trans (word_length (Nat.zero_le m)).symm), formula i hi⟩
  · intro i j hi hj eq
    rw [formula i hi, formula j hj, Nat.add_right_cancel_iff, Nat.add_left_cancel_iff] at eq
    exact Nat.eq_of_mul_eq_mul_right (by omega) eq

-- Every fixed-length mixture belongs to one fiber. Exact labels there
-- suffice for any subsequent tally test, in particular the single test
-- in the sharp bound. The constant contribution of the tail cancels.
theorem test_of_supplement {K : Nat} (s : Supplement f K)
    {x y : H} (e : f.bg x = f.bg y) (m : Nat) :
    CanDecide m (f.count x) (f.count y) K := by
  let a := mix f x y x
  obtain ⟨label, bound, recover⟩ := s (a (word m 0))
  have fiber (u : List Bool) (hu : u.length = m) :
      f.bg (a u) = f.bg (a (word m 0)) :=
    mix_background f e x _ _ (hu.trans (word_length (Nat.zero_le m)).symm)
  let answer (n : Nat) (v : List Bool) : Prop :=
    ∃ u : List Bool, u.length = m ∧ label (a u) = n ∧
      tally (f.count x) (f.count y) (u ++ v) = m * (f.count x + f.count y)
  refine ⟨fun u => label (a u), answer, fun u hu => bound _ (fiber u hu), ?_⟩
  intro u v hu _
  constructor
  · rintro ⟨w, hw, eq, hit⟩
    have ct := recover _ _ (fiber w hw) (fiber u hu) eq
    dsimp [a] at ct
    rw [mix_count, mix_count, Nat.add_right_cancel_iff] at ct
    have append (t : List Bool) :
        tally (f.count x) (f.count y) (t ++ v) =
        tally (f.count x) (f.count y) t + tally (f.count x) (f.count y) v := by
      induction t with
      | nil => simp [tally]
      | cons b t ih => simp [tally, ih, Nat.add_assoc]
    rwa [append, ct, ← append] at hit
  · exact fun hit => ⟨u, hu, rfl, hit⟩

theorem obstruction {x y : H} (e : f.bg x = f.bg y)
    (lt : f.count x < f.count y) (K : Nat) : ¬ Supplement f K := by
  intro s
  have := necessary lt (test_of_supplement f s e K)
  omega

theorem uniform_iff_exact : (∃ K, Supplement f K) ↔ Exact f := by
  constructor
  · rintro ⟨K, s⟩ x y e
    rcases Nat.lt_trichotomy (f.count x) (f.count y) with lt | eq | gt
    · exact False.elim (obstruction f e lt K s)
    · exact eq
    · exact False.elim (obstruction f e.symm gt K s)
  · intro ex
    refine ⟨1, fun _ => ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one, ?_⟩⟩
    exact fun x y hx hy _ => ex x y (hx.trans hy.symm)

theorem no_uniform_test {p q : Nat} (h : p < q) :
    ¬ ∃ K, ∀ m, CanDecide m p q K := by
  rintro ⟨K, all⟩
  have := necessary h (all K)
  omega

end R2D229.Substitution
