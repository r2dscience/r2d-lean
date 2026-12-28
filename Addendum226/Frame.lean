/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Order
namespace R2D.Frame
open Comparison Directional

def contrast (m : Change) := m.v.x + m.v.y + m.v.z
def shift (m : Change) := 2*contrast m - 4*m.t
def change (m : Change) : Change :=
  ⟨7*m.t-4*contrast m, ⟨m.v.x+shift m,m.v.y+shift m,m.v.z+shift m⟩⟩
def inverse (m : Change) : Change := Comparison.flip (change (Comparison.flip m))

theorem undo (m : Change) : inverse (change m) = m ∧ change (inverse m) = m := by
  rcases m with ⟨t,⟨x,y,z⟩⟩
  simp only [inverse,change,contrast,Comparison.flip,shift,Change.mk.injEq,Triple.mk.injEq]
  omega

theorem preservation (m : Change) : form (change m)=form m := by
  have q (a b : Int) : (a+b)*(a+b) = a*a+2*(a*b)+b*b := by
    simp only [Int.mul_add, Int.add_mul,Int.mul_comm b a]
    omega
  have t (a b : Int) : (7*a-4*b)*(7*a-4*b)-a*a =
      2*(b*(2*b-4*a))+3*((2*b-4*a)*(2*b-4*a)) := by
    simp only [Int.mul_sub,Int.sub_mul]
    simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
    simp only [←Int.mul_assoc]
    omega
  have e := t m.t (contrast m)
  change _ = 2*(contrast m*shift m)+3*(shift m*shift m) at e
  have g : contrast m *shift m =
      m.v.x*shift m+m.v.y*shift m+m.v.z*shift m := by rw [contrast,Int.add_mul,Int.add_mul]
  change (7*m.t-4*contrast m)*(7*m.t-4*contrast m) -
    ((m.v.x+shift m)*(m.v.x+shift m)+(m.v.y+shift m)*(m.v.y+shift m)+
      (m.v.z+shift m)*(m.v.z+shift m)) =
    m.t*m.t - (m.v.x*m.v.x+m.v.y*m.v.y+m.v.z*m.v.z)
  rw [q,q,q]
  omega

def moving : Change := ⟨7,⟨-4,-4,-4⟩⟩
def tie : Change := ⟨9,⟨-5,-5,-5⟩⟩

theorem references : Strict moving ∧ form moving=1 ∧ Strict tie ∧ form tie=6 := by
  simp only [Strict]
  decide

theorem moving_read (m : Change) : (change m).t = pair m moving := by
  simp only [change,contrast,pair,moving,dot]
  omega

theorem keeps_future {m : Change} (h : Forward m) : Forward (change m) := by
  unfold Forward
  rw [preservation,moving_read]
  exact ⟨future_pair h (Order.strict_forward references.1),h.2⟩

theorem example_values :
    change (encode 6 2 2 0) = ⟨14,⟨-6,-6,-10⟩⟩ ∧
    change (encode 7 1 1 1) = ⟨-2,⟨2,2,2⟩⟩ ∧
    pair (encode 6 2 2 0) tie = 20 ∧ pair (encode 7 1 1 1) tie = 0 := by decide

theorem integral_comparator :
    encode (-5) 11 11 11 = ⟨28,⟨-16,-16,-16⟩⟩ ∧
    encode (-3) 7 7 7 = ⟨18,⟨-10,-10,-10⟩⟩ := by decide

theorem cannot_read_fixed_total :
    (encode 6 2 2 0).t = (encode 7 1 1 1).t ∧
    (change (encode 6 2 2 0)).t ≠ (change (encode 7 1 1 1)).t := by decide

theorem one_axis_is_not_all :
    let a := encode 7 1 1 1
    (∀ n, n=first ∨ n=second ∨ n=third → 0 < product a.t a.v n) ∧
      Order.ChangesOrder a := by
  dsimp only
  constructor
  · rintro n (rfl|rfl|rfl) <;> decide
  · rw [Order.sign_change]
    decide

end R2D.Frame
