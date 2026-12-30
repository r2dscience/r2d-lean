import R2D247.Inverse
import R2D247.PrimeBase

/-!
# R²D Addendum 247 · Finite samples and one arithmetic enclosure

This module proves the bounded-candidate criterion, a finite Chinese remainder
construction and the existence of simultaneous nonsquares. The interpretation
of these integer tests as characters is isolated from the counting proofs.
-/

namespace R2D247.Samples

section Candidates

variable {C X : Type}

/-- One candidate must answer every observation in the sample. -/
def Fits (ok : C → X → Prop) (c : C) (xs : List X) : Prop :=
  ∀ x ∈ xs, ok c x

/-- One fixed finite family suffices on every finite sample exactly when
some member of that family suffices on the whole domain. -/
theorem fixed_family_iff (cs : List C) (ok : C → X → Prop) :
    (∀ xs : List X, ∃ c ∈ cs, Fits ok c xs) ↔ ∃ c ∈ cs, ∀ x, ok c x := by
  constructor
  · induction cs with
    | nil =>
      intro h
      obtain ⟨c, hc, _⟩ := h []
      exact False.elim (List.not_mem_nil hc)
    | cons c cs ih =>
      intro h
      by_cases hc : ∀ x, ok c x
      · exact ⟨c, by simp, hc⟩
      · have bad : ∃ x, ¬ ok c x := by
          exact Classical.byContradiction fun no =>
            hc fun x => Classical.byContradiction fun hcx => no ⟨x, hcx⟩
        obtain ⟨x, hx⟩ := bad
        have tail : ∀ ys : List X, ∃ a ∈ cs, Fits ok a ys := by
          intro ys
          obtain ⟨a, ha, hf⟩ := h (x :: ys)
          rcases List.mem_cons.mp ha with rfl | hmem
          · exact False.elim (hx (hf x (by simp)))
          · exact ⟨a, hmem, fun y hy => hf y (List.mem_cons.mpr (.inr hy))⟩
        obtain ⟨a, ha, hf⟩ := ih tail
        exact ⟨a, List.mem_cons.mpr (.inr ha), hf⟩
  · rintro ⟨c, hc, h⟩ xs
    exact ⟨c, hc, fun x _ => h x⟩

/-- `level c` can be a conductor. The domain C already restricts which
candidates are admissible. A different bound for each sample will not do. -/
theorem uniform_bound_iff (level : C → Nat) (ok : C → X → Prop)
    (finiteBelow : ∀ b, ∃ cs : List C, ∀ c, c ∈ cs ↔ level c ≤ b) :
    (∃ b, ∀ xs : List X, ∃ c, level c ≤ b ∧ Fits ok c xs) ↔
      ∃ c, ∀ x, ok c x := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨cs, hcs⟩ := finiteBelow b
    have cover : ∀ xs : List X, ∃ c ∈ cs, Fits ok c xs := by
      intro xs
      obtain ⟨c, hc, hf⟩ := hb xs
      exact ⟨c, (hcs c).mpr hc, hf⟩
    obtain ⟨c, _, h⟩ := (fixed_family_iff cs ok).mp cover
    exact ⟨c, h⟩
  · rintro ⟨c, hc⟩
    exact ⟨level c, fun _ => ⟨c, Nat.le_refl _, fun x _ => hc x⟩⟩

end Candidates

section Residues

/-- A nonsquare is a residue outside the image of the squaring map.
Zero is always a square. -/
def NonSquare (p d : Nat) : Prop := ∀ x : Fin p, x.val * x.val % p ≠ d % p

/-- The last residue and 1 have equal squares for every modulus above 2. -/
theorem last_square {p : Nat} (hp : 2 < p) : (p - 1) * (p - 1) % p = 1 := by
  have h : (p - 1) * (p - 1) = p * (p - 2) + 1 := by
    have h₁ : p - 1 = 1 + (p - 2) := by omega
    have h₂ : p = 1 + (p - 1) := by omega
    calc
      _ = (p - 1) * (1 + (p - 2)) := congrArg ((p - 1) * ·) h₁
      _ = (1 + (p - 1)) * (p - 2) + 1 := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
        omega
      _ = _ := by rw [← h₂]
  exact Nat.mod_eq_iff.mpr (.inr ⟨by omega, p - 2, h⟩)

/-- A collision at 1 and p−1 leaves a residue unrepresented. -/
theorem exists_nonsquare {p : Nat} (hp : 2 < p) :
    ∃ r < p, NonSquare p r := by
  let f := fun x => x * x % p
  let ys := (List.range (p - 1)).map f
  have miss : ∃ r ∈ List.range p, r ∉ ys := by
    apply Classical.byContradiction
    intro h
    have cover : ∀ r ∈ List.range p, r ∈ ys := by
      intro r hr
      exact Classical.byContradiction fun no => h ⟨r, hr, no⟩
    have le := covering_length List.nodup_range cover
    simp only [ys, List.length_range, List.length_map] at le
    omega
  obtain ⟨r, hr, hn⟩ := miss
  have hlt := List.mem_range.mp hr
  refine ⟨r, hlt, ?_⟩
  intro x he
  rw [Nat.mod_eq_of_lt hlt] at he
  apply hn
  apply List.mem_map.mpr
  by_cases h : x.val < p - 1
  · exact ⟨x.val, List.mem_range.mpr h, he⟩
  · have last : x.val = p - 1 := by omega
    rw [last, last_square hp] at he
    refine ⟨1, List.mem_range.mpr (by omega), ?_⟩
    simpa only [f, Nat.one_mul, Nat.mod_eq_of_lt (by omega : 1 < p)] using he

end Residues

section Simultaneous

open R2D247.PrimeFlip

/-- A common step preserving the residue modulo eight and all tests in ps. -/
def step : List Nat → Nat
  | [] => 8
  | q :: qs => q * step qs

theorem eight_dvd_step (ps : List Nat) : 8 ∣ step ps := by
  induction ps with
  | nil => exact Nat.dvd_refl 8
  | cons _ _ ih => exact Nat.dvd_mul_left_of_dvd ih _

theorem member_dvd_step {q : Nat} {ps : List Nat} (h : q ∈ ps) : q ∣ step ps := by
  induction ps with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons a ps ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih hm) _

theorem prime_not_dvd_step {p : Nat} (hp : Prime p) (hp2 : 2 < p)
    {ps : List Nat} (pr : ∀ q ∈ ps, Prime q) (fresh : p ∉ ps) : ¬ p ∣ step ps := by
  induction ps with
  | nil =>
    intro h
    have h2 : ¬p ∣ 2 := fun hd => Nat.not_le.mpr hp2 (Nat.le_of_dvd (by decide) hd)
    change p ∣ 2 * (2 * 2) at h
    rcases prime_dvd_mul hp h with h | h
    · exact h2 h
    · exact (prime_dvd_mul hp h).elim h2 h2
  | cons a ps ih =>
    intro h
    rcases prime_dvd_mul hp (show p ∣ a * step ps from h) with hd | hd
    · rcases (pr a (by simp)).2 _ hd with h1 | h2
      · omega
      · exact fresh (List.mem_cons.mpr (.inl h2))
    · exact ih (fun q hq => pr q (List.mem_cons.mpr (.inr hq)))
        (fun hm => fresh (List.mem_cons.mpr (.inr hm))) hd

theorem preserve_residue {p m : Nat} (h : p ∣ m) (a k : Nat) :
    (a + m * k) % p = a % p := by
  obtain ⟨b, rfl⟩ := h
  rw [Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- A simultaneous choice for every finite list of primes. The modulus
eight handles 2. At each fresh odd prime p, step ps preserves earlier tests
and is coprime to p. Repeated test primes introduce no new obligation. -/
theorem simultaneous_nonsquares (ps : List Nat) (pr : ∀ p ∈ ps, Prime p) :
    ∃ d, 0 < d ∧ d % 8 = 5 ∧ ∀ p ∈ ps, 2 < p → NonSquare p d := by
  induction ps with
  | nil => exact ⟨5, by decide, by decide, by simp⟩
  | cons p ps ih =>
    have tail : ∀ q ∈ ps, Prime q := fun q hq => pr q (List.mem_cons.mpr (.inr hq))
    obtain ⟨d, hd, h8, hs⟩ := ih tail
    by_cases new : 2 < p ∧ p ∉ ps
    · obtain ⟨hp2, fresh⟩ := new
      have hp := pr p (by simp)
      have cop : Nat.gcd p (step ps) = 1 := by
        rcases hp.2 _ (Nat.gcd_dvd_left p (step ps)) with h | h
        · exact h
        · exact False.elim (prime_not_dvd_step hp hp2 tail fresh
            (Nat.gcd_eq_left_iff_dvd.mp h))
      obtain ⟨r, hr, hns⟩ := exists_nonsquare hp2
      obtain ⟨k, _, hk⟩ := progression_hits d cop hr
      refine ⟨d + step ps * k, by omega, ?_, ?_⟩
      · exact (preserve_residue (eight_dvd_step ps) d k).trans h8
      · intro q hq h2 x
        rcases List.mem_cons.mp hq with rfl | hm
        · rw [hk, ← Nat.mod_eq_of_lt hr]
          exact hns x
        · rw [preserve_residue (member_dvd_step hm)]
          exact hs q hm h2 x
    · refine ⟨d, hd, h8, ?_⟩
      intro q hq h2
      rcases List.mem_cons.mp hq with rfl | hm
      · exact hs q (Classical.byContradiction fun no => new ⟨h2, no⟩) h2
      · exact hs q hm h2

/-- Negative sign in the Kronecker rule for a positive d with d ≡ 5 mod 8.
This predicate is evaluated only at primes. -/
def negativeAt (d p : Nat) : Prop :=
  d % 8 = 5 ∧ (p = 2 ∨ (2 < p ∧ NonSquare p d))

theorem every_sample_has_negative_signs (ps : List Nat) (pr : ∀ p ∈ ps, Prime p) :
    ∃ d, 0 < d ∧ d % 8 = 5 ∧ ∀ p ∈ ps, negativeAt d p := by
  obtain ⟨d, hd, h8, hs⟩ := simultaneous_nonsquares ps pr
  refine ⟨d, hd, h8, fun p hp => ⟨h8, ?_⟩⟩
  have h := (pr p hp).1
  by_cases h2 : p = 2
  · exact .inl h2
  · exact .inr ⟨by omega, hs p hp (by omega)⟩

end Simultaneous

section Interpretation

open R2D247.PrimeFlip

/-- The external arithmetic input is the Kronecker-symbol rule for positive
d ≡ 5 mod 8. For any family satisfying this rule, the integer construction
gives a candidate matching every prime in the chosen finite list. -/
theorem finite_match_of_kronecker_rule {C : Type} (value : C → Nat → Int)
    (rule : ∀ d, 0 < d → d % 8 = 5 →
      ∃ c, ∀ p, Prime p → negativeAt d p → value c p = -1)
    (ps : List Nat) (pr : ∀ p ∈ ps, Prime p) :
    ∃ c, ∀ p ∈ ps, value c p = -1 := by
  obtain ⟨d, hd, h8, hs⟩ := every_sample_has_negative_signs ps pr
  obtain ⟨c, hc⟩ := rule d hd h8
  exact ⟨c, fun p hp => hc p (pr p hp) (hs p hp)⟩

/-- The first three prime readings for the example d = 53. -/
theorem negative_53 : negativeAt 53 2 ∧ negativeAt 53 3 ∧ negativeAt 53 5 := by
  unfold negativeAt NonSquare
  decide

/-- The fourth prime is a disagreement because 53 is a nonzero square
modulo 7. -/
theorem square_at_seven : 53 % 7 = 2 * 2 % 7 ∧ 53 % 7 ≠ 0 ∧ ¬ negativeAt 53 7 := by
  unfold negativeAt NonSquare
  decide

end Interpretation

section Character53

/-- Decode the residues 0, 1 and −1 modulo 53. -/
def decode53 (r : Nat) : Int := if r = 0 then 0 else if r = 1 then 1 else -1

/-- A directly constructed character using the 26th power modulo 53. -/
def chi53 (n : Nat) : Int := decode53 (n ^ 26 % 53)

theorem power_mod_base (n k p : Nat) : n ^ k % p = (n % p) ^ k % p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih,
      Nat.mul_mod ((n % p) ^ k) (n % p) p, Nat.mod_mod]

/-- A finite check of the possible residues of 26th powers. -/
theorem power26_values (n : Nat) :
    n ^ 26 % 53 = 0 ∨ n ^ 26 % 53 = 1 ∨ n ^ 26 % 53 = 52 := by
  have tab : ∀ a : Fin 53, a.val ^ 26 % 53 = 0 ∨ a.val ^ 26 % 53 = 1 ∨
      a.val ^ 26 % 53 = 52 := by decide
  rw [power_mod_base n 26 53]
  exact tab ⟨n % 53, Nat.mod_lt n (by decide)⟩

theorem chi53_mul (m n : Nat) : chi53 (m * n) = chi53 m * chi53 n := by
  unfold chi53
  rw [Nat.mul_pow, Nat.mul_mod]
  rcases power26_values m with hm | hm | hm <;>
    rcases power26_values n with hn | hn | hn <;>
      rw [hm, hn] <;> decide

theorem chi53_congruent {m n : Nat} (h : m % 53 = n % 53) : chi53 m = chi53 n := by
  unfold chi53
  rw [power_mod_base m 26 53, h, ← power_mod_base n 26 53]

theorem chi53_zero_iff (n : Nat) : chi53 n = 0 ↔ Nat.gcd n 53 ≠ 1 := by
  have tab : ∀ x : Fin 53, chi53 x.val = 0 ↔ Nat.gcd x.val 53 ≠ 1 := by decide
  rw [chi53_congruent (Nat.mod_mod n 53).symm, Nat.gcd_comm n 53, Nat.gcd_rec 53 n]
  exact tab ⟨n % 53, Nat.mod_lt n (by decide)⟩

theorem chi53_values :
    chi53 1 = 1 ∧ chi53 2 = -1 ∧ chi53 3 = -1 ∧ chi53 5 = -1 ∧ chi53 7 = 1 := by
  decide

end Character53
end R2D247.Samples
