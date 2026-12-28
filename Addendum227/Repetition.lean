/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std
namespace R2D227

/-- Whole readings along a constant rational multiplier p/q. -/
def run (p q : Nat) (b : Nat → Nat) (m : Nat) :=
  ∀ j, j<m → q*b (j+1) = p*b j

theorem total {p q m : Nat} {b : Nat → Nat} (h : run p q b m)
    (j : Nat) (hj : j ≤ m) : q^j * b j = p^j * b 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ,Nat.mul_assoc,h j hj,Nat.mul_left_comm,ih (by omega)]
    rw [Nat.pow_succ]; ac_rfl

theorem starting_divisor {p q m : Nat} {b : Nat → Nat} (h : run p q b m)
    (g : Nat.gcd q p = 1) : q^m ∣ b 0 := by
  have hg : Nat.gcd (q^m) (p^m) = 1 :=
    Nat.gcd_pow_right_of_gcd_eq_one (Nat.gcd_pow_left_of_gcd_eq_one g)
  have hd : q^m ∣ Nat.gcd (q^m) (p^m) * b 0 :=
    Nat.dvd_gcd_mul_iff_dvd_mul.mpr ⟨b m,(total h m (by omega)).symm⟩
  simpa [hg] using hd

def values (p q k m j : Nat) := k * p^j * q^(m-j)

theorem form_of_run {p q m : Nat} {b : Nat → Nat} (h : run p q b m)
    (g : Nat.gcd q p = 1) (hq : 0<q) (h0 : 0<b 0) :
    ∃ k : Nat, 0<k ∧ ∀ j, j≤m → b j = values p q k m j := by
  obtain ⟨k,hk⟩ := starting_divisor h g
  have pk : 0<k := by rw [hk] at h0; exact Nat.pos_of_mul_pos_left h0
  refine ⟨k,pk,?_⟩
  intro j hj
  apply Nat.mul_left_cancel (Nat.pow_pos (n:=j) hq)
  rw [total h j hj,hk,values]
  have qpow : q^m = q^j * q^(m-j) := by rw [←Nat.pow_add,Nat.add_sub_of_le hj]
  rw [qpow]; ac_rfl

theorem realize (p q k m : Nat) : run p q (values p q k m) m := by
  intro j hj
  have t : q^(m-j) = q^(m-(j+1))*q := by
    rw [←Nat.pow_succ, show (m-(j+1)).succ = m-j from by omega]
  simp only [values,t,Nat.pow_succ p j]
  ac_rfl

theorem positive_values {p q k : Nat} (hp : 0 < p) (hq : 0 < q) (hk : 0 < k)
    (m j : Nat) : 0 < values p q k m j :=
  Nat.mul_pos (Nat.mul_pos hk (Nat.pow_pos hp)) (Nat.pow_pos hq)

theorem obstruction {p q a : Nat} (pa : 0<a) (g : Nat.gcd q p=1) (hq : 1<q) :
    ¬ ∀ m, ∃ b, b 0 = a ∧ run p q b m := by
  intro H
  obtain ⟨b,e,h⟩ := H a
  have hd := starting_divisor h g
  rw [e] at hd
  exact Nat.not_lt_of_ge (Nat.le_of_dvd pa hd) (Nat.lt_pow_self hq)

end R2D227
