import R2D209.Grid
import Mathlib.Tactic.NormNum

/-! # Which observation grid is sampled? -/
namespace R2D209.Lift
open R2D209.Grid
set_option autoImplicit false

variable {K : ℕ} [NeZero K]

theorem lifts (p y : Pair (2*K)) :
    marked y = reports p ↔ y = marked p ∨ y = shift (marked p) := by
  rw [← twice, fiber]

theorem same_parity (x : Pair (2*K)) :
    (marked x).1.val % 2 = (marked x).2.val % 2 := by
  have he : (marked x).1 = (marked x).2 + (x.2+x.2) := by
    simp only [marked]
    abel
  have even_add (a b : ZMod (2*K)) : (a+b).val%2 = (a.val+b.val)%2 := by
    rw [ZMod.val_add,Nat.mod_mod_of_dvd _ (dvd_mul_right 2 K)]
  rw [he,even_add,← Nat.mod_add_mod,← Nat.add_mod_mod,even_add]
  omega

theorem liftable (x : Pair (2*K)) :
    (∃ y, marked y = x) ↔ x.1.val % 2 = x.2.val % 2 := by
  constructor
  · rintro ⟨y,rfl⟩
    exact same_parity y
  · intro h
    let t : ZMod (2*K) := ↑((x.1.val + x.2.val)/2)
    have e : t+t=x.1+x.2 := by
      unfold t
      rw [← Nat.cast_add, show (x.1.val+x.2.val)/2 + (x.1.val+x.2.val)/2 =
        x.1.val+x.2.val by omega,Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    refine ⟨(t,x.1-t),Prod.ext ?_ ?_⟩
    · change t + (x.1 - t) = x.1
      abel
    · change t - (x.1 - t) = x.2
      rw [show t - (x.1 - t) = t+t-x.1 by abel,e]
      abel

theorem pullback (x : Pair (2*K)) :
    (∃ p, marked x = reports p) ↔ x.1.val % 2 = x.2.val % 2 := by
  rw [← liftable]
  constructor
  · rintro ⟨p,h⟩
    rcases (lifts p x).mp h with rfl|rfl
    · exact ⟨p,rfl⟩
    · refine ⟨p+(half K,0),?_⟩
      rw [marked_add]
      simp [marked,shift]
  · rintro ⟨p,rfl⟩
    exact ⟨p,twice p⟩

theorem odd_kernel {n : ℕ} [NeZero n] (h : n%2=1) (x : ZMod n) (a : x+x=0) :
    x=0 := by
  have hx := x.val_lt
  rw [← ZMod.val_eq_zero,ZMod.val_add] at a
  rw [← ZMod.val_eq_zero]
  by_cases hl : x.val+x.val < n
  · rw [Nat.mod_eq_of_lt hl] at a
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : x.val+x.val ≥ n),
        Nat.mod_eq_of_lt (by omega : x.val+x.val-n < n)] at a
    omega

theorem odd_bijective {n : ℕ} [NeZero n] (h : n%2=1) :
    Function.Bijective (marked (n:=n)) := by
  apply Finite.injective_iff_bijective.mp
  intro x y e
  have a := congrArg marked e
  simp only [twice,reports,Prod.mk.injEq] at a
  have cancel (s t : ZMod n) (z : s+s=t+t) : s=t := by
    apply sub_eq_zero.mp
    apply odd_kernel h
    rw [show s-t+(s-t) = s+s-(t+t) by abel,z,sub_self]
  exact Prod.ext (cancel _ _ a.1) (cancel _ _ a.2)

end R2D209.Lift
