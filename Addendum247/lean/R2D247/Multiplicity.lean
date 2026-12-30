import R2D246.Panels
import R2D247.Consequences

/-!
# Which records of multiplicity suffice?

Reuse the actual Pascal coefficients of Addendum 245 and finite lists of
prime comparisons in Addendum 246. Every positive period can be realized
exactly, and a proposed record works precisely when its span is a multiple
of the least period. Inputs to an arithmetic reading are positive.
-/

namespace R2D247.Multiplicity

open R2D245.Selections R2D246.Panels

/-- Split off the complete power of a specified prime. -/
theorem peel {p : Nat} (hp : Prime p) (N : Nat) (hN : 0 < N) :
    ∃ e m, 0 < m ∧ Nat.gcd p m = 1 ∧ N = p^e * m := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    rcases hp.2 _ (Nat.gcd_dvd_left p N) with c | d
    · exact ⟨0, N, hN, c, by simp⟩
    · have hd : p ∣ N := Nat.gcd_eq_left_iff_dvd.mp d
      have hq := Nat.div_pos (Nat.le_of_dvd hN hd) (Nat.lt_trans Nat.zero_lt_one hp.1)
      obtain ⟨e, m, hm, cop, eq⟩ := ih (N/p) (Nat.div_lt_self hN hp.1) hq
      refine ⟨e+1, m, hm, cop, ?_⟩
      rw [Nat.pow_succ', Nat.mul_assoc, ← eq, Nat.mul_div_cancel' hd]

/-- Choose a test for each maximal prime power of a given positive M. -/
theorem realize_span (M : Nat) (hM : 0 < M) : ∃ tests : List Test, span tests = M := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    by_cases h : M = 1
    · exact ⟨[], h.symm⟩
    obtain ⟨p, hp, hd⟩ := prime_divisor M (by omega)
    obtain ⟨e, m, hm, cop, eq⟩ := peel hp M hM
    have he : 0 < e := by
      by_cases hz : e = 0
      · rw [hz, Nat.pow_zero, Nat.one_mul] at eq
        rw [eq] at hd
        have bad := Nat.gcd_eq_left hd
        rw [cop] at bad
        exact False.elim ((Nat.ne_of_gt hp.1) bad.symm)
      · omega
    have he' : 1 < p^e := by
      have hp' := hp.1
      have hle := Nat.pow_le_pow_right (show 0 < p by omega) he
      rw [Nat.pow_one] at hle
      omega
    have hlt : m < M := by
      rw [eq]
      simpa using Nat.mul_lt_mul_of_pos_right he' hm
    obtain ⟨tail, spanEq⟩ := ih m hlt hm
    refine ⟨⟨p, e, hp⟩ :: tail, ?_⟩
    change Nat.lcm (p^e) (span tail) = M
    have key := Nat.gcd_mul_lcm (p^e) m
    rw [Nat.gcd_pow_left_of_gcd_eq_one cop, Nat.one_mul] at key
    exact (congrArg (Nat.lcm (p^e)) spanEq).trans (key.trans eq.symm)

variable {A : Type} {F : Nat → A} {M : Nat}

/-- Equal records force equal present readings. -/
def Reads (F : Nat → A) (tests : List Test) : Prop :=
  ∀ n m, 0 < n → 0 < m → PanelAgree tests n m → F n = F m

theorem Reads.period {tests : List Test} (r : Reads F tests) : Period F (span tests) := by
  refine ⟨span_pos tests, ?_⟩
  intro n hn
  apply r _ _ (by omega) hn
  exact (panel_iff_remainder tests _ _).mpr (Nat.add_mod_right _ _)

theorem adequacy_iff (h : LeastPeriod F M) (tests : List Test) :
    Reads F tests ↔ M ∣ span tests := by
  refine ⟨fun r => h.divides r.period, ?_⟩
  rintro ⟨k, e⟩
  have hp : Period F (span tests) := by
    refine ⟨span_pos tests, ?_⟩
    intro n hn
    rw [e]
    exact h.1.2.multiples hn k
  exact fun _ _ hn hm a => hp.congruent hn hm ((panel_iff_remainder tests _ _).mp a)

/-- The panel with span M distinguishes exactly the complete additive continuations. -/
theorem exact_panel (h : LeastPeriod F M) :
    ∃ ts, span ts = M ∧ Reads F ts ∧
      ∀ n m, 0 < n → 0 < m → (PanelAgree ts n m ↔ profile F n = profile F m) := by
  obtain ⟨ts, e⟩ := realize_span M h.1.1
  refine ⟨ts, e, (adequacy_iff h ts).mpr (by rw [e]; exact Nat.dvd_refl _), ?_⟩
  intro n m hn hm
  rw [panel_iff_remainder, e, h.profile_iff hn hm]

theorem reads_iff_period : (∃ tests, Reads F tests) ↔ ∃ d, Period F d := by
  constructor
  · rintro ⟨ts, r⟩
    exact ⟨_, r.period⟩
  · rintro ⟨_, p⟩
    obtain ⟨_, hp⟩ := exists_least_period p
    obtain ⟨ts, _, r, _⟩ := exact_panel hp
    exact ⟨ts, r⟩

variable [Zero A] [OfNat A 1] [Mul A]

/-- For normalized multiplicative readings the panel criterion needs no
extra assumption that the reading persists beyond the first input. -/
theorem reads_iff_character (s : Scalar F) :
    (∃ tests, Reads F tests) ↔ ∃ M, Realized F M := by
  rw [reads_iff_period]
  constructor
  · rintro ⟨_, p⟩
    obtain ⟨M, hp⟩ := exists_least_period p
    exact ⟨M, s.to_table hp⟩
  · rintro ⟨M, r⟩
    exact ⟨M, r.period⟩

theorem finite_profiles_iff_reads (s : Scalar F) (c : Continues F) :
    FiniteProfiles F ↔ ∃ ts, Reads F ts :=
  (finite_profiles_iff_character s c).trans (reads_iff_character s).symm

open R2D247.TwoReadings.Four

theorem binary_prime : Prime 2 := by
  refine ⟨by decide, ?_⟩
  intro k h
  have := Nat.le_of_dvd (by decide : 0 < 2) h
  have := Nat.pos_of_dvd_of_pos h (by decide : 0 < 2)
  omega

/-- The parities of one- and two-position selections give the four-cycle.
The sign is represented by (-1) raised to the pair count reduced modulo 2. -/
theorem single_pair (n : Nat) :
    chi n = (↑(choose n 1 % 2) : Int) * (-1 : Int) ^ (choose n 2 % 2) := by
  have h2 : choose n 2 % 2 = n / 2 % 2 := selection_digit binary_prime n 1
  rw [h2, choose_one]
  unfold chi readSign power
  change (if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0 : Int) = _
  have a : n / 2 % 2 = 0 ∨ n / 2 % 2 = 1 := by omega
  rcases a with e | e <;> rw [e] <;> simp <;> split <;> (try split) <;> omega

theorem single_pair_full (n : Nat) :
    chi n = (↑(choose n 1 % 2) : Int) * (-1 : Int) ^ choose n 2 := by
  have reduce (k : Nat) : (-1 : Int)^k = (-1 : Int)^(k % 2) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Int.pow_succ, ih]
      have a : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases a with e | e
      · rw [e, show (k+1)%2 = 1 by omega]; decide
      · rw [e, show (k+1)%2 = 0 by omega]; decide
  rw [single_pair, reduce (choose n 2)]

end R2D247.Multiplicity
