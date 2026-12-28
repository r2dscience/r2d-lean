/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std
namespace R2D227

/-- Positive reduced cumulative ratio from a named end to a particular cut. -/
structure Cut where
  n : Nat
  d : Nat
  hn : 0 < n
  hd : 0 < d
  reduced : d.gcd n = 1

def invert (x : Cut) : Cut :=
  ⟨x.d,x.n,x.hd,x.hn,by rw [Nat.gcd_comm,x.reduced]⟩

def feasible (a : Nat) (x : Cut) := ∃ b : Nat, 0 < b ∧ x.d*b = x.n*a
def fits (a : Nat) (xs : List Cut) := ∀ x ∈ xs, feasible a x
def multiple (f : Cut → Nat) : List Cut → Nat
  | [] => 1
  | x::xs => (f x).lcm (multiple f xs)

theorem fit_one (a : Nat) (ha : 0 < a) (x : Cut) :
    feasible a x ↔ x.d ∣ a := by
  constructor
  · rintro ⟨b,_,hb⟩
    have : x.d ∣ x.d.gcd x.n * a :=
      Nat.dvd_gcd_mul_iff_dvd_mul.mpr ⟨b,hb.symm⟩
    simpa [x.reduced] using this
  · rintro ⟨k,rfl⟩
    have hk : 0 < k := Nat.pos_of_mul_pos_left ha
    exact ⟨x.n*k, Nat.mul_pos x.hn hk, by ac_rfl⟩

theorem multiple_iff (f : Cut → Nat) (xs : List Cut) (a : Nat) :
    multiple f xs ∣ a ↔ ∀ x ∈ xs, f x ∣ a := by
  induction xs with
  | nil => simp [multiple]
  | cons x xs ih =>
    rw [multiple,List.forall_mem_cons,← ih]
    exact ⟨fun h => ⟨Nat.dvd_trans (Nat.dvd_lcm_left ..) h,
      Nat.dvd_trans (Nat.dvd_lcm_right ..) h⟩,
      fun h => Nat.lcm_dvd h.1 h.2⟩

theorem listed_order {a : Nat} (ha : 0 < a) (xs : List Cut) :
    fits a xs ↔ multiple Cut.d xs ∣ a := by
  simp only [fits,multiple_iff,fit_one a ha]

theorem reverse_order {a : Nat} (ha : 0 < a) (xs : List Cut) :
    fits a (xs.map invert) ↔ multiple Cut.n xs ∣ a := by
  rw [multiple_iff]
  simp only [fits,List.forall_mem_map,fit_one a ha,invert]

theorem simultaneous (xs : List Cut) :
    ∃ a : Nat, 0 < a ∧ fits a xs ∧ fits a (xs.map invert) := by
  induction xs with
  | nil => exact ⟨1,by decide,by simp [fits],by simp [fits]⟩
  | cons x xs ih =>
    obtain ⟨a,pa,f,g⟩ := ih
    have p := Nat.mul_pos pa (Nat.mul_pos x.hn x.hd)
    refine ⟨_,p,(listed_order p _).2 ?_,(reverse_order p _).2 ?_⟩
    · apply Nat.lcm_dvd
      · exact Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
      · exact Nat.dvd_trans ((listed_order pa _).1 f) (Nat.dvd_mul_right ..)
    · apply Nat.lcm_dvd
      · exact Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)
      · exact Nat.dvd_trans ((reverse_order pa _).1 g) (Nat.dvd_mul_right ..)

/-- The equations for cumulative cuts imply the original segment equation.
H/L carries the ratio at x to the ratio at y. -/
theorem adjacent (x y : Cut) (H L a b c : Nat)
    (e : y.n*x.d*L = x.n*y.d*H) (u : x.d*b=x.n*a) (v : y.d*c=y.n*a) :
    L*c = H*b := by
  apply Nat.mul_left_cancel (Nat.mul_pos x.hd y.hd)
  calc
    x.d*y.d*(L*c) = y.d*c*x.d*L := by ac_rfl
    _ = y.n*x.d*L*a := by rw [v]; ac_rfl
    _ = x.n*a*y.d*H := by rw [e]; ac_rfl
    _ = x.d*y.d*(H*b) := by rw [← u]; ac_rfl

theorem expand_cut (x y : Cut) (H L a b c : Nat) (pl : 0<L)
    (e : y.n*x.d*L = x.n*y.d*H) (u : x.d*b=x.n*a) (v : L*c=H*b) :
    y.d*c = y.n*a := by
  apply Nat.mul_left_cancel (Nat.mul_pos x.hd pl)
  calc
    x.d*L*(y.d*c) = x.d*(L*c)*y.d := by ac_rfl
    _ = x.d*b*y.d*H := by rw [v]; ac_rfl
    _ = x.n*y.d*H*a := by rw [u]; ac_rfl
    _ = x.d*L*(y.n*a) := by rw [← e]; ac_rfl

def twoCuts : List Cut :=
  [⟨3,2,by decide,by decide,by decide⟩, ⟨2,1,by decide,by decide,by decide⟩]

theorem divisors : multiple Cut.d twoCuts = 2 ∧ multiple Cut.n twoCuts = 6 := by decide

theorem ambiguity_examples : (fits 2 twoCuts ∧ ¬fits 2 (twoCuts.map invert)) ∧
    (fits 6 twoCuts ∧ fits 6 (twoCuts.map invert)) ∧
    (¬fits 3 twoCuts ∧ ¬fits 3 (twoCuts.map invert)) := by
  simp only [listed_order (a:=2) (by decide), listed_order (a:=3) (by decide),
    listed_order (a:=6) (by decide)]
  decide

end R2D227
