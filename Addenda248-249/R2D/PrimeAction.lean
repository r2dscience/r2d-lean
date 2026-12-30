import Std

/-!
# Addendum 248. A prime that moves a primitive cyclic phase

These are finite arithmetic statements. Given a period m, the action on a
primitive phase differs from the identity exactly when its exponent differs
from 1 modulo m. For m > 2 any prime divisor of m − 1 witnesses this.
-/

namespace R2D.PrimeAction

/-- Ordinary primality in the positive natural numbers. -/
def IsPrime (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem prime_divisor (n : Nat) (hn : 1 < n) :
    ∃ p, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases split : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n
    · obtain ⟨d, hd, h1, hne⟩ := split
      have pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
      have lt : d < n := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) hne
      obtain ⟨p, hp, hpd⟩ := ih d lt (by omega)
      exact ⟨p, hp, Nat.dvd_trans hpd hd⟩
    · refine ⟨n, ⟨hn, ?_⟩, Nat.dvd_refl n⟩
      intro d hd
      by_cases e : d = 1
      · exact Or.inl e
      · exact Or.inr (Classical.byContradiction (fun h => split ⟨d, hd, e, h⟩))

/-- No factorization algorithm or prime-distribution statement is needed. -/
theorem predecessor_divisor_moves {m p : Nat} (hm : 2 < m)
    (hp : 1 < p) (h : p ∣ m - 1) :
    Nat.gcd p m = 1 ∧ p % m ≠ 1 % m := by
  constructor
  · have hd := Nat.dvd_trans (Nat.gcd_dvd_left p m) h
    have h1 := Nat.dvd_sub (Nat.gcd_dvd_right p m) hd
    rw [show m - (m - 1) = 1 by omega] at h1
    exact Nat.eq_one_of_dvd_one h1
  · have hl := Nat.le_of_dvd (by omega) h
    rw [Nat.mod_eq_of_lt (show p < m by omega), Nat.mod_eq_of_lt (show 1 < m by omega)]
    omega

theorem prime_witness {m : Nat} (hm : 2 < m) :
    ∃ p, IsPrime p ∧ p ∣ m - 1 ∧ Nat.gcd p m = 1 ∧ p % m ≠ 1 % m := by
  obtain ⟨p, hp, hd⟩ := prime_divisor (m - 1) (by omega)
  exact ⟨p, hp, hd, predecessor_divisor_moves hm hp.1 hd⟩

theorem small_period_fixed {m a : Nat} (hm : 0 < m) (small : m ≤ 2)
    (unit : Nat.gcd a m = 1) : a % m = 1 % m := by
  rcases (show m = 1 ∨ m = 2 by omega) with e|e
  · rw [e, Nat.mod_one, Nat.mod_one]
  · subst m
    rcases Nat.mod_two_eq_zero_or_one a with even|odd
    · have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero even) (Nat.dvd_refl 2)
      rw [unit] at hd
      have bad := Nat.eq_one_of_dvd_one hd
      omega
    · exact odd

/-- Exact nontriviality test for the action of prime exponents on a generator. -/
theorem prime_action_iff (m : Nat) (hm : 0 < m) :
    2 < m ↔ ∃ p, IsPrime p ∧ Nat.gcd p m = 1 ∧ p % m ≠ 1 % m := by
  constructor
  · intro large
    obtain ⟨p, hp, _, hunit, moves⟩ := prime_witness large
    exact ⟨p, hp, hunit, moves⟩
  · rintro ⟨p, _, hunit, moves⟩
    exact Nat.lt_of_not_ge (fun small => moves (small_period_fixed hm small hunit))

end R2D.PrimeAction
