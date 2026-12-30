/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import R2D245.Selections

/-!
# Addendum 246 · What a finite panel of prime comparisons recovers

Each comparison keeps all selection coefficients strictly below degree
p^d after reduction modulo p. The prime-power coefficients among these
already give the full resolving power of this comparison. A finite list
of such comparisons has an exact period given by the least common
multiple of their cutoffs, even if primes or depths are repeated.
-/

namespace R2D246.Panels

open R2D245.Selections

def Agree (p d N M : Nat) : Prop :=
  ∀ k, k < p^d → choose N k % p = choose M k % p

def DigitsAgree (p d N M : Nat) : Prop :=
  ∀ j, j < d → choose N (p^j) % p = choose M (p^j) % p

/-- The lower d digits determine the remainder, including d=0. -/
theorem digits_recover {p : Nat} (hp : Prime p) (d N M : Nat) (h : DigitsAgree p d N M) :
    N % p^d = M % p^d := by
  induction d with
  | zero => simp [Nat.mod_one]
  | succ d ih =>
    have hd := h d (Nat.lt_succ_self d)
    rw [selection_digit hp, selection_digit hp] at hd
    have hlow := ih (fun j hj => h j (by omega))
    rw [Nat.pow_succ, Nat.mod_mul, Nat.mod_mul (x := M), hlow, hd]

/-- Coefficients below the cutoff are invariant under an arbitrary
number of full periods, by repeated application of Addendum 245. -/
theorem add_periods {p : Nat} (hp : Prime p) (d N t : Nat) : Agree p d (N + t*p^d) N := by
  intro k hk
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, below_cut hp _ d k hk, ih]

theorem agree_with_remainder {p : Nat} (hp : Prime p) (d N : Nat) :
    Agree p d N (N % p^d) := by
  have h := add_periods hp d (N % p^d) (N / p^d)
  rw [Nat.mul_comm (N / p^d), Nat.mod_add_div] at h
  exact h

theorem agree_iff_digits {p : Nat} (hp : Prime p) (d N M : Nat) :
    Agree p d N M ↔ DigitsAgree p d N M := by
  constructor
  · exact fun h j hj => h (p^j) (Nat.pow_lt_pow_of_lt hp.1 hj)
  · intro h k hk
    rw [agree_with_remainder hp d N k hk, agree_with_remainder hp d M k hk,
        digits_recover hp d N M h]

/-- The full comparison has exactly the equivalence classes of a clock
whose period is p^d. -/
theorem agree_iff_remainder {p : Nat} (hp : Prime p) (d N M : Nat) :
    Agree p d N M ↔ N % p^d = M % p^d := by
  constructor
  · intro h
    exact digits_recover hp d N M ((agree_iff_digits hp d N M).mp h)
  · intro h k hk
    rw [agree_with_remainder hp d N k hk, agree_with_remainder hp d M k hk, h]

theorem bounded_digits {p d N M : Nat} (hp : Prime p) (hn : N < p^d) (hm : M < p^d)
    (h : DigitsAgree p d N M) : N = M := by
  have he := digits_recover hp d N M h
  rwa [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm] at he

/-- A prime and a nonnegative comparison depth. -/
structure Test where
  p : Nat
  d : Nat
  prime : Prime p

def cutoff (a : Test) := a.p^a.d

theorem cutoff_pos (a : Test) : 0 < cutoff a :=
  Nat.pow_pos (Nat.lt_trans (by decide) a.prime.1)

def PanelAgree (tests : List Test) (N M : Nat) : Prop :=
  ∀ a ∈ tests, Agree a.p a.d N M

def span : List Test → Nat
  | [] => 1
  | a :: tail => Nat.lcm (cutoff a) (span tail)

def product : List Test → Nat
  | [] => 1
  | a :: tail => cutoff a * product tail

theorem product_pos (tests : List Test) : 0 < product tests := by
  induction tests with
  | nil => exact Nat.zero_lt_one
  | cons a tail ih => exact Nat.mul_pos (cutoff_pos a) ih

theorem span_pos (tests : List Test) : 0 < span tests := by
  induction tests with
  | nil => exact Nat.zero_lt_one
  | cons a tail ih =>
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt (cutoff_pos a)) (Nat.ne_of_gt ih))

theorem span_dvd_product (tests : List Test) : span tests ∣ product tests := by
  induction tests with
  | nil => exact Nat.dvd_refl 1
  | cons a tail ih =>
    exact Nat.lcm_dvd (Nat.dvd_mul_right _ _) (Nat.dvd_trans ih (Nat.dvd_mul_left _ _))

theorem shift_iff_dvd (N t b : Nat) : N % b = (N + t) % b ↔ b ∣ t := by
  constructor
  · intro h
    have eqn : b * ((N+t)/b) = b * (N/b) + t := by
      have e := Nat.div_add_mod N b
      have f := Nat.div_add_mod (N+t) b
      omega
    have hd : b ∣ b * (N/b) + t := by rw [← eqn]; exact Nat.dvd_mul_right _ _
    exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right _ _)).mpr hd
  · rintro ⟨s, rfl⟩
    exact (Nat.add_mul_mod_self_left N b s).symm

/-- The panel identifies the same reading after a displacement t exactly
when each of its cutoffs divides t. -/
theorem panel_shift (tests : List Test) (N t : Nat) :
    PanelAgree tests N (N + t) ↔ span tests ∣ t := by
  induction tests with
  | nil => simp [PanelAgree, span]
  | cons a tail ih =>
    constructor
    · intro h
      have ha := (agree_iff_remainder a.prime a.d N (N+t)).mp (h a (by simp))
      exact Nat.lcm_dvd ((shift_iff_dvd N t (cutoff a)).mp ha)
        (ih.mp (fun b hb => h b (List.mem_cons_of_mem _ hb)))
    · intro h b hb
      rw [span] at h
      rcases List.mem_cons.mp hb with e|mem
      · subst b
        apply (agree_iff_remainder a.prime a.d N (N+t)).mpr
        exact (shift_iff_dvd N t (cutoff a)).mpr (Nat.dvd_trans (Nat.dvd_lcm_left _ _) h)
      · exact (ih.mpr (Nat.dvd_trans (Nat.dvd_lcm_right _ _) h)) b mem

theorem panel_iff_remainder (tests : List Test) (N M : Nat) :
    PanelAgree tests N M ↔ N % span tests = M % span tests := by
  rcases Nat.le_total N M with le|le
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [panel_shift, shift_iff_dvd]
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
    have swap : PanelAgree tests (M+t) M ↔ PanelAgree tests M (M+t) :=
      ⟨fun h a ha k hk => (h a ha k hk).symm, fun h a ha k hk => (h a ha k hk).symm⟩
    rw [swap, panel_shift, eq_comm, shift_iff_dvd]

theorem bounded_panel (tests : List Test) {N M : Nat}
    (hn : N < span tests) (hm : M < span tests) (h : PanelAgree tests N M) : N = M := by
  have e := (panel_iff_remainder tests N M).mp h
  rwa [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm] at e

theorem blind_progression (tests : List Test) (N t : Nat) :
    PanelAgree tests N (N + t * product tests) := by
  exact (panel_shift tests N _).mpr
    (Nat.dvd_trans (span_dvd_product tests) (Nat.dvd_mul_left _ _))

theorem larger_indistinguishable (tests : List Test) (N : Nat) :
    ∃ M, N < M ∧ PanelAgree tests N M := by
  exact ⟨N + span tests, Nat.lt_add_of_pos_right (span_pos tests),
    (panel_shift tests N _).mpr (Nat.dvd_refl _)⟩

/-- Every natural number greater than one has a prime divisor. -/
theorem prime_divisor (n : Nat) (hn : 1 < n) : ∃ q, Prime q ∧ q ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : Prime n
    · exact ⟨n, h, Nat.dvd_refl n⟩
    · have proper : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro no
        apply h
        refine ⟨hn, ?_⟩
        intro d hd
        by_cases one : d = 1
        · exact Or.inl one
        · exact Or.inr (Classical.byContradiction fun ne => no ⟨d, hd, one, ne⟩)
      obtain ⟨d, hd, one, ne⟩ := proper
      have dp := Nat.pos_of_dvd_of_pos hd (show 0 < n by omega)
      have le := Nat.le_of_dvd (show 0 < n by omega) hd
      obtain ⟨q, prime, div⟩ := ih d (by omega) (by omega)
      exact ⟨q, prime, Nat.dvd_trans div hd⟩

/-- Include even the bases of tests with depth zero. -/
theorem common_multiple (tests : List Test) :
    ∃ L : Nat, 0 < L ∧ ∀ a ∈ tests, a.p ∣ L := by
  induction tests with
  | nil => exact ⟨1, by decide, by simp⟩
  | cons a tail ih =>
    obtain ⟨L, pos, all⟩ := ih
    refine ⟨a.p * L, Nat.mul_pos (Nat.lt_trans (by decide) a.prime.1) pos, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|mem
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (all b mem) (Nat.dvd_mul_left _ _)

/-- A single new prime works simultaneously for every starting count. -/
theorem fresh_prime_separates (tests : List Test) :
    ∃ q, Prime q ∧ (∀ a ∈ tests, q ≠ a.p) ∧
      ∀ N, PanelAgree tests N (N + span tests) ∧
        choose N 1 % q ≠ choose (N + span tests) 1 % q := by
  obtain ⟨L, pos, all⟩ := common_multiple tests
  have h := Nat.mul_pos (span_pos tests) pos
  obtain ⟨q, prime, div⟩ := prime_divisor (span tests * L + 1) (by omega)
  have avoid : ¬q ∣ span tests * L := by
    intro bad
    have one := Nat.dvd_one.mp ((Nat.dvd_add_iff_right bad).mpr div)
    have large := prime.1
    omega
  refine ⟨q, prime, ?_, ?_⟩
  · intro a ha he
    apply avoid
    rw [he]
    exact Nat.dvd_trans (all a ha) (Nat.dvd_mul_left _ _)
  · intro N
    refine ⟨(panel_shift tests N _).mpr (Nat.dvd_refl _), ?_⟩
    rw [choose_one, choose_one]
    intro same
    exact avoid (Nat.dvd_trans ((shift_iff_dvd N (span tests) q).mp same)
      (Nat.dvd_mul_right _ _))

end R2D246.Panels
