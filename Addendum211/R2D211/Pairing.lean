import Std

namespace R2D211

/-!
Two admissible histories read at the same N matched contexts. The two lists
record the binary class of an already calibrated prospective policy. We lose
the matching. The domain for this theorem allows every bijection of the lists.
-/
namespace Pairing

def Feasible (n a b d : Nat) : Prop :=
  ∃ z x y u : Nat, z + x + y + u = n ∧ y + u = a ∧ x + u = b ∧ x + y = d

theorem exact_range (n a b d : Nat) :
    Feasible n a b d ↔ a ≤ d + b ∧ b ≤ d + a ∧ d ≤ a+b ∧
    d+a+b ≤ 2*n ∧ d % 2 = (a+b) % 2 := by
  constructor
  · rintro ⟨z,x,y,u,hn,ha,hb,hd⟩
    omega
  · intro h
    let u := (a+b-d)/2
    have hu : 2*u + d = a+b := by unfold u; omega
    exact ⟨n + u - (a+b), b-u, a-u, u, by omega⟩

theorem lower_attained (n a b : Nat) (ha : a ≤ n) (hb : b ≤ n) :
    Feasible n a b ((a-b)+(b-a)) := by rw [exact_range]; omega

theorem upper_attained (n a b : Nat) (ha : a ≤ n) (hb : b ≤ n) :
    Feasible n a b (min (a+b) (2*n-(a+b))) := by rw [exact_range]; omega

theorem some_positive_iff (n a b : Nat) (ha : a ≤ n) (hb : b ≤ n) :
    (∃ d, Feasible n a b d ∧ 0 < d) ↔ 0 < a+b ∧ a+b < 2*n := by
  constructor
  · rintro ⟨d,hd,h⟩
    rw [exact_range] at hd
    omega
  · intro h
    exact ⟨_, upper_attained n a b ha hb, by omega⟩

theorem no_change_iff (n a b : Nat) (_ha : a ≤ n) (hb : b ≤ n) :
    Feasible n a b 0 ↔ a = b := by rw [exact_range]; omega

theorem forced_signal (n a b : Nat) (ha : a ≤ n) (hb : b ≤ n) :
    (∀ d, Feasible n a b d → 0 < d) ↔ a ≠ b := by
  constructor
  · intro h eq
    exact (Nat.lt_irrefl 0) (h 0 ((no_change_iff n a b ha hb).mpr eq))
  · intro ne d hd
    rw [exact_range] at hd
    omega

theorem ambiguity_iff (n a b : Nat) (ha : a ≤ n) (hb : b ≤ n) :
    (Feasible n a b 0 ∧ ∃ d, Feasible n a b d ∧ 0 < d) ↔ a=b ∧ 0<a ∧ a<n := by
  rw [no_change_iff n a b ha hb, some_positive_iff n a b ha hb]
  omega

theorem four_cases (d : Nat) : Feasible 4 2 2 d ↔ d=0 ∨ d=2 ∨ d=4 := by
  rw [exact_range]; omega

end Pairing

end R2D211
