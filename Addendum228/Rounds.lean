/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Paths

/-!
The powers of a reduced denominator and the complete set of
intermediate cuts of a repeated comparison.
-/
namespace R2D228.Rounds
open R2D228.Paths

theorem reduced_power {a c b n : Nat} (co : Nat.gcd c a = 1) :
    c^n ∣ a^n*b ↔ c^n ∣ b := by
  constructor
  · exact cancel_coprime (Nat.gcd_pow_right_of_gcd_eq_one
      (Nat.gcd_pow_left_of_gcd_eq_one co))
  · exact fun h => Nat.dvd_trans h (Nat.dvd_mul_left b _)

theorem no_denominator {b q : Nat} (bp : 0 < b) (qp : 0 < q)
    (h : ∀ n : Nat, q^n ∣ b) : q = 1 := by
  have t := Nat.le_of_dvd bp (h b)
  by_cases j : 2 ≤ q
  · have k := Nat.pow_le_pow_left j b
    have u := Nat.lt_two_pow_self (n:=b)
    omega
  · omega

theorem powers_whole {a c b : Nat} (cp : 0 < c) (bp : 0 < b) :
    (∀ n : Nat, c^n ∣ a^n*b) ↔ c ∣ a := by
  let g := Nat.gcd c a
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ cp
  have hc : g*(c/g) = c := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have ha : g*(a/g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  constructor
  · intro h
    have q : c/g = 1 := by
      apply no_denominator bp (Nat.div_pos (Nat.gcd_le_left _ cp) hg)
      intro n
      apply (reduced_power (a:=a/g) (Nat.gcd_div_gcd_div_gcd_of_pos_left cp)).mp
      apply Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (n:=n) hg)
      rw [←Nat.mul_assoc,←Nat.mul_pow,←Nat.mul_pow,hc,ha]
      exact h n
    rw [q,Nat.mul_one] at hc
    have k : g ∣ a := Nat.gcd_dvd_right c a
    rwa [hc] at k
  · intro h n
    cases n with
    | zero => simp
    | succ n =>
      exact Nat.dvd_trans ((Nat.pow_dvd_pow_iff (n:=n+1) (by omega)).mpr h)
        (Nat.dvd_mul_right _ _)

/-- A and C are partial products, including the empty product at zero. -/
def AllRounds (A C : Nat → Nat) (m b : Nat) :=
  0 < b ∧ ∀ j i : Nat, i ≤ m → (C m)^j*C i ∣ (A m)^j*A i*b

theorem all_rounds_iff {A C : Nat → Nat} {m : Nat}
    (zeroA : A 0 = 1) (zeroC : C 0 = 1) (cp : 0 < C m)
    (prefixes : ∀ i, i ≤ m → C i ∣ C m) :
    (∃ b, AllRounds A C m b) ↔ C m ∣ A m := by
  constructor
  · rintro ⟨b,bp,h⟩
    apply (powers_whole cp bp).mp
    intro j
    simpa only [zeroA,zeroC,Nat.mul_one] using h j 0 (Nat.zero_le m)
  · intro h
    refine ⟨C m,cp,?_⟩
    intro j i hi
    have d : (C m)^j ∣ (A m)^j := by
      cases j with
      | zero => simp
      | succ n => exact (Nat.pow_dvd_pow_iff (by omega)).mpr h
    rw [Nat.mul_assoc]
    exact Nat.mul_dvd_mul d (Nat.dvd_trans (prefixes i hi) (Nat.dvd_mul_left _ _))

theorem tally {r : Nat} (hr : 1 < r) (b : Nat) (hb : 0 < b) :
    ∀ i j : Nat, r^i*b = r^j*b → i = j := by
  apply R2D228.Requirements.distinguishes (fun i => r^i*b)
  intro n
  apply Nat.mul_lt_mul_of_pos_right _ hb
  rw [Nat.pow_succ]
  have h := Nat.mul_lt_mul_of_pos_left hr (Nat.pow_pos (n:=n) (by omega : 0 < r))
  rwa [Nat.mul_one] at h

theorem single_factors_fail (b : Nat) (bp : 0 < b) :
    ¬ (∀ n : Nat, 2^n ∣ 3^n*b) ∧ ¬ (∀ n : Nat, 3^n ∣ 2^n*b) := by
  rw [powers_whole (by decide) bp,powers_whole (by decide) bp]
  decide

theorem joined_factors (n : Nat) :
    2 * (3 * 2^n) = 3 * (2 * 2^n) ∧ 3 * (2 * 2^(n+1)) = 4 * (3 * 2^n) := by
  rw [Nat.pow_succ]
  omega

end R2D228.Rounds
