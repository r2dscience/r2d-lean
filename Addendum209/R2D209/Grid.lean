import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Two independent marks and two successive receiving boundaries

All additions and subtractions take place on the indicated cyclic clock. The
ordinary marked image consists of (phase, direction) pairs. The second reading
retains just the two doubled marks. -/

namespace R2D209.Grid
open Finset
set_option autoImplicit false

abbrev Pair (n : ℕ) := ZMod n × ZMod n

variable {n K : ℕ}

def marked (x : Pair n) : Pair n := (x.1+x.2, x.1-x.2)
def reports (x : Pair n) : Pair n := (x.1+x.1, x.2+x.2)

theorem twice (x : Pair n) : marked (marked x) = reports x := by
  ext <;> simp only [marked, reports] <;> abel

theorem marked_add (x y : Pair n) : marked (x+y) = marked x + marked y := by
  ext <;> simp only [marked, Prod.fst_add, Prod.snd_add] <;> abel

theorem reports_marked (x : Pair n) : reports (marked x) = marked (reports x) := by
  rw [← twice, ← twice]

theorem fixed_second {a b u : ZMod n} :
    marked (a,u) = marked (b,u) ↔ a=b := by
  constructor
  · exact fun h => add_right_cancel (congrArg Prod.fst h : a+u=b+u)
  · rintro rfl
    rfl

theorem fixed_first {a b u : ZMod n} :
    marked (u,a) = marked (u,b) ↔ a=b := by
  constructor
  · exact fun h => add_left_cancel (congrArg Prod.fst h : u+a=u+b)
  · rintro rfl
    rfl

theorem count_by_fibers {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) (r : ℕ)
    (h : ∀ x ∈ s, (s.filter fun y => f y = f x).card = r) :
    (s.image f).card * r = s.card := by
  have H : ∀ i ∈ s, f i ∈ s.image f := fun i hi => mem_image_of_mem f hi
  have hd := sum_fiberwise_of_maps_to H (fun _ => (1 : ℕ))
  calc
    _ = ∑ _ ∈ s.image f, r := by simp
    _ = ∑ j ∈ s.image f, ∑ _ ∈ s.filter (fun i => f i = j), (1 : ℕ) := by
      apply sum_congr rfl
      intro j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      simpa using (h x hx).symm
    _ = _ := by simpa using hd

def half (K : ℕ) : ZMod (2*K) := K

theorem half_twice (K : ℕ) : half K + half K = 0 := by
  rw [half, ← Nat.cast_add, ← two_mul, ZMod.natCast_self]

theorem half_neg (K : ℕ) : -half K = half K :=
  (add_eq_zero_iff_eq_neg.mp (half_twice K)).symm

def shift (x : Pair (2*K)) : Pair (2*K) := (x.1+half K, x.2+half K)

theorem shift_twice (x : Pair (2*K)) : shift (shift x) = x := by
  simp [shift, add_assoc, half_twice]

theorem phase_lap (x : Pair (2*K)) :
    x + ((K : ZMod (2*K)), (K : ZMod (2*K))) = shift x := rfl

theorem direction_lap (x : Pair (2*K)) :
    x + ((K : ZMod (2*K)), -(K : ZMod (2*K))) = shift x := by
  change x + (half K, -half K) = shift x
  rw [half_neg]
  rfl

theorem shift_invariant (x : Pair (2*K)) : marked (shift x) = marked x := by
  rw [← phase_lap, marked_add]
  have h : marked ((K : ZMod (2*K)), K) = 0 :=
    Prod.ext (half_twice K) (sub_self _)
  rw [h, add_zero]

variable [NeZero K]

theorem half_ne (K : ℕ) [NeZero K] : half K ≠ 0 := by
  have hk := NeZero.pos K
  intro h
  rw [← ZMod.val_eq_zero, half, ZMod.val_natCast_of_lt (by omega : K < 2*K)] at h
  omega

theorem half_free (x : ZMod (2*K)) : x+half K ≠ x := by
  intro h
  exact half_ne K (add_left_cancel (h.trans (add_zero x).symm))

theorem shift_free (x : Pair (2*K)) : shift x ≠ x :=
  fun h => half_free x.1 (congrArg Prod.fst h)

theorem kernel (x : ZMod (2*K)) : x+x = 0 ↔ x = 0 ∨ x = half K := by
  constructor
  · intro h
    have hx := x.val_lt
    rw [← ZMod.val_eq_zero, ZMod.val_add] at h
    by_cases hl : x.val + x.val < 2*K
    · rw [Nat.mod_eq_of_lt hl] at h
      exact Or.inl (x.val_eq_zero.mp (by omega))
    · rw [Nat.mod_eq_sub_mod (by omega : x.val+x.val ≥ 2*K),
          Nat.mod_eq_of_lt (by omega : x.val + x.val - 2*K < 2*K)] at h
      right
      apply ZMod.val_injective
      rw [half, ZMod.val_natCast_of_lt (by omega : K < 2*K)]
      omega
  · rintro (rfl|rfl)
    · exact zero_add _
    · exact half_twice _

theorem double_fiber (u v : ZMod (2*K)) :
    v+v=u+u ↔ v=u ∨ v=u+half K := by
  rw [← sub_eq_zero, show v+v-(u+u)=(v-u)+(v-u) by abel, kernel, sub_eq_zero,
    sub_eq_iff_eq_add, add_comm (half K)]

theorem fiber (x y : Pair (2*K)) :
    marked y = marked x ↔ y=x ∨ y=shift x := by
  constructor
  · intro h
    have h₁ : y.1+y.1=x.1+x.1 := congrArg Prod.fst <|
      (twice y).symm.trans ((congrArg marked h).trans (twice x))
    have h₂ : y.1-y.2=x.1-x.2 := congrArg Prod.snd h
    rw [sub_eq_sub_iff_add_eq_add] at h₂
    rcases (double_fiber _ _).mp h₁ with h₁|h₁
    · rw [h₁] at h₂
      exact Or.inl (Prod.ext h₁ (add_left_cancel h₂.symm))
    · rw [h₁, add_assoc] at h₂
      exact Or.inr (Prod.ext h₁ ((add_left_cancel h₂.symm).trans (add_comm _ _)))
  · rintro (rfl|rfl)
    · rfl
    · exact shift_invariant _

theorem marked_fiber_count (x : Pair (2*K)) :
    (univ.filter fun y => marked y = marked x).card = 2 := by
  have h : (univ.filter fun y => marked y = marked x) = {x, shift x} := by
    ext y
    simp [fiber]
  rw [h, card_pair (shift_free x).symm]

theorem reports_fiber (x : Pair (2*K)) :
    (univ.filter fun y => reports y = reports x) =
      ({x.1,x.1+half K} : Finset _) ×ˢ ({x.2,x.2+half K} : Finset _) := by
  ext y
  simp [reports, double_fiber]

theorem reports_fiber_count (x : Pair (2*K)) :
    (univ.filter fun y => reports y = reports x).card = 4 := by
  rw [reports_fiber, card_product, card_pair (half_free x.1).symm, card_pair (half_free x.2).symm]

theorem inputs (K : ℕ) [NeZero K] : (univ : Finset (Pair (2*K))).card = 4*K^2 := by
  rw [card_univ, Fintype.card_prod, ZMod.card]
  ring

theorem ordinary (K : ℕ) [NeZero K] :
    (univ.image (marked (n:=2*K))).card = 2*K^2 := by
  apply Nat.mul_right_cancel (by decide : 0 < 2)
  rw [count_by_fibers _ _ 2 (fun x _ => marked_fiber_count x), inputs]
  ring

theorem separate (K : ℕ) [NeZero K] :
    (univ.image (reports (n:=2*K))).card = K^2 := by
  apply Nat.mul_right_cancel (by decide : 0 < 4)
  rw [count_by_fibers _ _ 4 (fun x _ => reports_fiber_count x), inputs, mul_comm]


end R2D209.Grid
