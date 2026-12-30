/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
# Addendum 245 · Selection records in characteristic p

A coefficient at k in the full selection inventory of n marked positions is
the number of ways to select k of them. We work coefficientwise with natural
numbers, reducing the coefficients modulo p where indicated. Consequently the
identities hold as formal polynomials, without choosing a numerical value of x.
-/

namespace R2D245.Selections

/-- The ordinary prime condition, expressed using natural-number divisors. -/
def Prime (p : Nat) : Prop :=
  1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Pascal's recurrence for the coefficients of (1 + x)^n. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

@[simp] theorem choose_zero (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

@[simp] theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose, choose_zero, ih, Nat.add_comm]

theorem above_degree {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose, ih (show n < k by omega), ih (show n < k+1 by omega)]

@[simp] theorem top_coefficient (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose, ih, above_degree (Nat.lt_succ_self n)]

/-- Count a selection with one distinguished member in two orders. -/
theorem marked_selection (n k : Nat) :
    (k+1) * choose (n+1) (k+1) = (n+1) * choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => rw [above_degree (show 1 < k+1+1 by omega), above_degree (show 0 < k+1 by omega)]
                simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      calc
        _ = ((k+1) * choose (n+1) (k+1) + choose (n+1) (k+1)) +
            ((k+1+1) * choose (n+1) (k+1+1)) := by
              rw [choose, Nat.mul_add, Nat.succ_mul (k+1) (choose (n+1) (k+1))]
        _ = _ := by
          rw [ih k, ih (k+1), Nat.succ_mul (n+1), choose.eq_3 n k,
              Nat.mul_add (n+1)]
          omega

/-- The count of admissible k-member selections is positive up to capacity. -/
theorem choose_positive {N k : Nat} (h : k ≤ N) : 0 < choose N k := by
  induction N generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    decide
  | succ N ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [choose]
      have hk := ih (show k ≤ N by omega)
      omega

/-- Neighbouring multiplicities in a binary occupancy model with N sites.
Count links between k- and (k+1)-member selections from either endpoint. -/
theorem occupancy_step {N k : Nat} (hk : k < N) :
    (k+1) * choose N (k+1) = (N-k) * choose N k := by
  have e := marked_selection N k
  rw [choose.eq_3 N k, Nat.mul_add] at e
  have split : (N+1) * choose N k =
      (k+1) * choose N k + (N-k) * choose N k := by
    rw [← Nat.add_mul, show k+1+(N-k) = N+1 by omega]
  rw [split] at e
  exact Nat.add_left_cancel e

theorem interior_vanishes {p k : Nat} (hp : Prime p) (hk : 0 < k) (hl : k < p) :
    choose p k % p = 0 := by
  have hkp : Nat.gcd k p = 1 := by
    rcases hp.2 _ (Nat.gcd_dvd_right k p) with h|h
    · exact h
    · have hle := Nat.le_of_dvd hk (Nat.gcd_dvd_left k p)
      omega
  have hd : p ∣ k * choose p k := by
    cases p with
    | zero => omega
    | succ n =>
      cases k with
      | zero => omega
      | succ j => rw [marked_selection]; exact Nat.dvd_mul_right _ _
  have hd' := Nat.dvd_gcd hd (Nat.dvd_mul_right p (choose p k))
  rw [Nat.gcd_mul_right, hkp, Nat.one_mul] at hd'
  exact Nat.mod_eq_zero_of_dvd hd'

/-- The complete coefficient identity (1+x)^p = 1+x^p in F_p[x]. -/
theorem frobenius_coeff {p : Nat} (hp : Prime p) (k : Nat) :
    choose p k % p = if k = 0 ∨ k = p then 1 else 0 := by
  have h := hp.1
  split
  · rename_i he
    rcases he with he|he <;> subst k <;> simp [Nat.mod_eq_of_lt h]
  · by_cases hl : k < p
    · exact interior_vanishes hp (by omega) hl
    · rw [above_degree (show p < k by omega), Nat.zero_mod]

/-- The coefficient at k of x^p (1+x)^n. -/
def delayed (p n k : Nat) : Nat :=
  if p ≤ k then choose n (k-p) else 0

theorem delayed_pascal (p n k : Nat) :
    delayed p (n+1) (k+1) = delayed p n k + delayed p n (k+1) := by
  by_cases h : p ≤ k
  · simp only [delayed, if_pos h, if_pos (show p ≤ k+1 by omega),
      show k+1-p = k-p+1 by omega, choose.eq_3 n (k-p)]
  · by_cases e : p = k+1
    · subst p
      simp [delayed, h]
    · simp [delayed, h, show ¬p ≤ k+1 by omega]

theorem reduce_add {p a b c d : Nat} (h : a % p = b % p) (h' : c % p = d % p) :
    (a+c) % p = (b+d) % p := by
  rw [Nat.add_mod a, h, h', ← Nat.add_mod]

/-- Adding p positions multiplies the selection polynomial by 1+x^p modulo p. -/
theorem add_prime {p : Nat} (hp : Prime p) (n k : Nat) :
    choose (n+p) k % p = (choose n k + delayed p n k) % p := by
  have h := hp.1
  induction n generalizing k with
  | zero =>
    rw [Nat.zero_add, frobenius_coeff hp]
    by_cases a : k = 0
    · subst k
      simp [delayed, show p ≠ 0 by omega, Nat.mod_eq_of_lt h]
    · rw [above_degree (show 0 < k by omega), Nat.zero_add]
      by_cases b : k = p
      · subst k
        simp [delayed, Nat.mod_eq_of_lt h]
      · rw [if_neg (by omega : ¬(k=0 ∨ k=p))]
        unfold delayed
        split
        · rw [above_degree (show 0 < k-p by omega), Nat.zero_mod]
        · rw [Nat.zero_mod]
  | succ n ih =>
    cases k with
    | zero => simp [delayed, show p ≠ 0 by omega]
    | succ k =>
      rw [Nat.succ_add, choose.eq_3 (n+p) k, reduce_add (ih k) (ih (k+1)),
          choose.eq_3 n k, delayed_pascal]
      congr 1
      omega

/-- In (1+x)^(np+r)=(1+x^p)^n(1+x)^r, degree jp+i has just one
possible contribution when r and i are digits. This is the single-step
Lucas identity, proved here by induction on the number of completed groups. -/
theorem lucas {p : Nat} (hp : Prime p) (n j : Nat) {r i : Nat} (hr : r < p) (hi : i < p) :
    choose (n*p+r) (j*p+i) % p = (choose n j * choose r i) % p := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.zero_mul, Nat.zero_add, Nat.succ_mul,
          above_degree (show r < j*p + p + i by omega), above_degree (show 0 < j+1 by omega)]
      simp
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_right_comm (n*p) p r, add_prime hp]
    cases j with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, choose_zero, Nat.one_mul, delayed,
        if_neg (show ¬p ≤ i by omega), Nat.add_zero]
      simpa using ih 0
    | succ j =>
      have hd : delayed p (n*p+r) ((j+1)*p+i) = choose (n*p+r) (j*p+i) := by
        unfold delayed
        rw [Nat.succ_mul, if_pos (by omega : p ≤ j*p+p+i), show j*p+p+i-p=j*p+i by omega]
      rw [hd, reduce_add (ih (j+1)) (ih j), choose.eq_3 n j, Nat.add_mul, Nat.add_comm]

/-- The selections of size p reveal the number of completed blocks modulo p. -/
theorem completed_digit {p : Nat} (hp : Prime p) (n : Nat) {r : Nat} (hr : r < p) :
    choose (n*p+r) p % p = n % p := by
  simpa using lucas hp n 1 hr (show 0 < p by omega)

/-- Keeping all degrees divisible by p gives the entire selection record of
the quotient count. This is section 0 on (1+x)^N. -/
theorem selection_section {p : Nat} (hp : Prime p) (N j : Nat) :
    choose N (j*p) % p = choose (N / p) j % p := by
  have h := hp.1
  have hq := lucas hp (N/p) j (Nat.mod_lt N (show 0 < p by omega)) (show 0 < p by omega)
  rw [Nat.mul_comm (N/p), Nat.div_add_mod] at hq
  simpa using hq

/-- In the consecutive-position record [N]_(1+x), the coefficient at k
counts selections of k+1 positions, classified by the last position. -/
def positionCoeff : Nat → Nat → Nat
  | 0, _ => 0
  | N+1, k => positionCoeff N k + choose N k

theorem last_position (N k : Nat) : positionCoeff N k = choose N (k+1) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [positionCoeff, ih, choose.eq_3 N k, Nat.add_comm]

/-- On the position record the corresponding section is p-1. -/
theorem position_section {p : Nat} (hp : Prime p) (N j : Nat) :
    positionCoeff N (j*p+(p-1)) % p = positionCoeff (N/p) j % p := by
  have h := hp.1
  rw [last_position, last_position]
  rw [show j*p + (p-1) + 1 = (j+1)*p by rw [Nat.succ_mul]; omega]
  exact selection_section hp N (j+1)

/-- Repeated extraction recovers the quotient at every prime-power depth. -/
theorem iterated_section {p : Nat} (hp : Prime p) (N j d : Nat) :
    choose N (j*p^d) % p = choose (N / p^d) j % p := by
  induction d generalizing N with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, selection_section hp, ih, Nat.div_div_eq_div_mul,
      Nat.mul_comm p (p^d)]

/-- The coefficients of degrees 1,p,p^2,... recover the base-p digits of N. -/
theorem selection_digit {p : Nat} (hp : Prime p) (N d : Nat) :
    choose N (p^d) % p = (N / p^d) % p := by
  simpa using iterated_section hp N 1 d

/-- All prime-power coefficients together recover N uniquely, although
the scalar remainder N mod p alone cannot do so. -/
theorem recover_count {p : Nat} (hp : Prime p) (N M : Nat)
    (eq : ∀ d, choose N (p^d) % p = choose M (p^d) % p) : N = M := by
  have h := hp.1
  have lo := eq 0
  simp only [Nat.pow_zero, choose_one] at lo
  by_cases small : N + M = 0
  · omega
  have hi : N / p = M / p := by
    apply recover_count hp
    intro d
    have e := eq (d+1)
    rw [Nat.pow_succ, selection_section hp, selection_section hp] at e
    exact e
  have l := Nat.div_add_mod N p
  have r := Nat.div_add_mod M p
  rw [hi, lo] at l
  exact l.symm.trans r
termination_by N+M
decreasing_by
  have lm := Nat.div_le_self M p
  by_cases hn : N = 0
  · have hm := Nat.div_lt_self (show 0 < M by omega) h
    have ln := Nat.div_le_self N p
    omega
  · have ln := Nat.div_lt_self (show 0 < N by omega) h
    omega

/-- The single-step Lucas identity in quotient-remainder notation. -/
theorem lucas_div {p : Nat} (hp : Prime p) (N k : Nat) :
    choose N k % p = (choose (N / p) (k / p) * choose (N % p) (k % p)) % p := by
  have hp0 : 0 < p := Nat.lt_trans (by decide) hp.1
  have h := lucas hp (N / p) (k / p) (Nat.mod_lt N hp0) (Nat.mod_lt k hp0)
  rw [Nat.mul_comm (N/p), Nat.mul_comm (k/p), Nat.div_add_mod, Nat.div_add_mod] at h
  exact h

/-- Adding p^d positions preserves every coefficient strictly below degree p^d
after reduction, including those not at prime-power degrees. -/
theorem below_cut {p : Nat} (hp : Prime p) (N d k : Nat) (h : k < p^d) :
    choose (N + p^d) k % p = choose N k % p := by
  have hp0 : 0 < p := Nat.lt_trans (by decide) hp.1
  induction d generalizing N k with
  | zero =>
    have hk : k = 0 := by simpa using h
    subst k
    simp
  | succ d ih =>
    rw [Nat.pow_succ] at h ⊢
    have he := ih (N/p) (k/p) ((Nat.div_lt_iff_lt_mul hp0).mpr h)
    rw [lucas_div hp (N + p^d*p), lucas_div hp N k, Nat.add_mul_div_right _ _ hp0,
        Nat.add_mul_mod_self_right, ← Nat.mod_mul_mod, he, Nat.mod_mul_mod]

/-- The very next coefficient distinguishes the two counts. -/
theorem at_cut {p : Nat} (hp : Prime p) (N d : Nat) :
    choose (N + p^d) (p^d) % p ≠ choose N (p^d) % p := by
  have h := hp.1
  have hp0 : 0 < p := by omega
  rw [selection_digit hp, selection_digit hp, Nat.add_div_right _ (Nat.pow_pos hp0),
      ← Nat.mod_add_mod]
  have hn := Nat.mod_lt (N / p^d) hp0
  by_cases he : (N / p^d) % p + 1 = p
  · rw [he, Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (show (N / p^d) % p + 1 < p by omega)]
    omega

theorem five_prime : Prime 5 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have le := Nat.le_of_dvd (show 0 < 5 by decide) hd
  have hd' := Nat.dvd_iff_mod_eq_zero.mp hd
  have h : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases h with h|h|h|h|h|h <;> subst d <;> first | omega | contradiction

theorem thirteen_at_five :
    choose 13 1 % 5 = 3 ∧ choose 13 5 % 5 = 2 := by
  exact ⟨selection_digit five_prime 13 0, selection_digit five_prime 13 1⟩

theorem thirtyTwo_at_five :
    choose 32 1 % 5 = 2 ∧ choose 32 5 % 5 = 1 ∧ choose 32 25 % 5 = 1 := by
  exact ⟨selection_digit five_prime 32 0, selection_digit five_prime 32 1,
    selection_digit five_prime 32 2⟩

end R2D245.Selections
