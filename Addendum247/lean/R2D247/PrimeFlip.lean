import R2D247.PrimeBase

/-!
# Prime replacement and the Liouville sign

Every prime reverses a sign. Counting the factors by trial division makes the
model executable. An independent inductive description proves that regrouping
and changing the order of the prime steps have no effect on the count.

The only external arithmetic premise in the period obstruction is explicitly
passed as an argument. It is the existence of a prime congruent to one for
each positive modulus.
-/

namespace R2D247.PrimeFlip

/-- The least divisor greater than one seen up to the cutoff, defaulting to n. -/
def trial (n : Nat) : Nat → Nat
  | 0 => n
  | k + 1 =>
    if 1 < k + 1 ∧ k + 1 ∣ n then min (k + 1) (trial n k) else trial n k

theorem trial_spec {n : Nat} (hn : 1 < n) (k : Nat) :
    1 < trial n k ∧ trial n k ∣ n ∧
      ∀ d, d ≤ k → 1 < d → d ∣ n → trial n k ≤ d := by
  induction k with
  | zero =>
    exact ⟨hn, Nat.dvd_refl _, fun d hd h _ => by omega⟩
  | succ k ih =>
    rw [trial]
    split
    · rename_i h
      refine ⟨by omega, ?_, ?_⟩
      · rw [Nat.min_def]
        split
        · exact h.2
        · exact ih.2.1
      · intro d hd h1 hdvd
        by_cases hsmall : d ≤ k
        · exact Nat.le_trans (Nat.min_le_right _ _) (ih.2.2 d hsmall h1 hdvd)
        · omega
    · rename_i h
      refine ⟨ih.1, ih.2.1, ?_⟩
      intro d hd h1 hdvd
      have hne : d ≠ k + 1 := by
        intro heq
        subst d
        exact h ⟨h1, hdvd⟩
      exact ih.2.2 d (by omega) h1 hdvd

/-- The least nonunit divisor is prime. -/
theorem trial_prime {n : Nat} (hn : 1 < n) : Prime (trial n n) := by
  obtain ⟨h1, hd, hmin⟩ := trial_spec hn n
  refine ⟨h1, ?_⟩
  intro d h
  have hn0 : 0 < n := by omega
  have hdvd := Nat.dvd_trans h hd
  have hpos := Nat.pos_of_dvd_of_pos hdvd hn0
  by_cases he : d = 1
  · exact Or.inl he
  · exact Or.inr (Nat.le_antisymm (Nat.le_of_dvd (by omega) h)
      (hmin d (Nat.le_of_dvd hn0 hdvd) (by omega) hdvd))

/-- Number of prime factors, counted with multiplicity, on positive inputs.
The value at zero is a default outside the model. -/
def omegaCount (n : Nat) : Nat :=
  if h : 1 < n then omegaCount (n / trial n n) + 1 else 0
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (trial_prime h).1

/-- A certificate for any order of prime replacements. -/
inductive Factors : Nat → Nat → Prop where
  | one : Factors 1 0
  | step {p n k : Nat} : Prime p → Factors n k → Factors (p * n) (k + 1)

theorem factors_count {n : Nat} (hn : 0 < n) : Factors n (omegaCount n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [omegaCount]
    split
    · rename_i h
      have hp := trial_prime h
      have hd := (trial_spec h n).2.1
      have hq := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.lt_trans Nat.zero_lt_one hp.1)
      have hc := Factors.step hp (ih _ (Nat.div_lt_self hn hp.1) hq)
      rwa [Nat.mul_div_cancel' hd] at hc
    · have h1 : n = 1 := by omega
      rw [h1]
      exact Factors.one

/-- A specified prime divisor can always be moved to the first step. -/
theorem factors_peel {p n k : Nat} (hp : Prime p) (f : Factors n k) (hd : p ∣ n) :
    ∃ a b, n = p * a ∧ k = b + 1 ∧ Factors a b := by
  induction f with
  | one =>
    have h1 := Nat.eq_one_of_dvd_one hd
    exact False.elim ((Nat.ne_of_gt hp.1) h1)
  | @step q m t hq _ ih =>
    rcases prime_dvd_mul hp hd with h | h
    · have he := (hq.2 _ h).resolve_left (Nat.ne_of_gt hp.1)
      subst q
      exact ⟨m, t, rfl, rfl, by assumption⟩
    · obtain ⟨a, b, rfl, rfl, ha⟩ := ih h
      exact ⟨q * a, b + 1, Nat.mul_left_comm _ _ _, rfl, Factors.step hq ha⟩

theorem factors_one {n k : Nat} (f : Factors n k) (heq : n = 1) : k = 0 := by
  cases f with
  | one => rfl
  | @step p n k hp _ =>
    have hd := Nat.dvd_mul_right p n
    rw [heq] at hd
    exact False.elim ((Nat.ne_of_gt hp.1) (Nat.eq_one_of_dvd_one hd))

/-- Any two prime decompositions of a given count have the same length. -/
theorem factors_unique {n k l : Nat} (f : Factors n k) (g : Factors n l) :
    k = l := by
  induction f generalizing l with
  | one => exact (factors_one g rfl).symm
  | @step p m t hp _ ih =>
    obtain ⟨a, b, heq, rfl, ha⟩ := factors_peel hp g (Nat.dvd_mul_right p m)
    have he := Nat.eq_of_mul_eq_mul_left (Nat.lt_trans Nat.zero_lt_one hp.1) heq
    subst a
    exact congrArg Nat.succ (ih ha)

theorem factors_append {m n k l : Nat} (f : Factors m k) (g : Factors n l) :
    Factors (m * n) (k + l) := by
  induction f with
  | one => simpa using g
  | step hp _ ih =>
    rw [Nat.mul_assoc, Nat.succ_add]
    exact Factors.step hp ih

theorem omegaCount_one : omegaCount 1 = 0 := by
  exact factors_unique (factors_count Nat.zero_lt_one) Factors.one

theorem omegaCount_prime {p : Nat} (hp : Prime p) : omegaCount p = 1 := by
  apply factors_unique (factors_count (Nat.lt_trans Nat.zero_lt_one hp.1))
  simpa using Factors.step hp Factors.one

theorem omegaCount_mul {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    omegaCount (m * n) = omegaCount m + omegaCount n := by
  exact factors_unique (factors_count (Nat.mul_pos hm hn))
    (factors_append (factors_count hm) (factors_count hn))

/-- The Liouville sign, with one sign reversal per prime factor. -/
def sign (n : Nat) : Int := (-1 : Int) ^ omegaCount n

theorem sign_one : sign 1 = 1 := by
  rw [sign, omegaCount_one, Int.pow_zero]

theorem sign_prime {p : Nat} (hp : Prime p) : sign p = -1 := by
  rw [sign, omegaCount_prime hp]
  rfl

theorem sign_values (n : Nat) : sign n = 1 ∨ sign n = -1 := by
  unfold sign
  generalize omegaCount n = k
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [Int.pow_succ]
    rcases ih with h | h
    · rw [h]
      exact Or.inr rfl
    · rw [h]
      exact Or.inl rfl

theorem sign_mul {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    sign (m * n) = sign m * sign n := by
  unfold sign
  rw [omegaCount_mul hm hn]
  generalize omegaCount n = k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, Int.pow_succ, ih, Int.pow_succ (-1) k, Int.mul_assoc]

theorem sign_flip {p n : Nat} (hp : Prime p) (hn : 0 < n) :
    sign (p * n) = -sign n := by
  rw [sign_mul (Nat.lt_trans Nat.zero_lt_one hp.1) hn, sign_prime hp,
    Int.neg_mul, Int.one_mul]

/-- A simultaneous change of multiplicity and orientation preserves this reading. -/
def read (n : Nat) (s : Int) : Int := s * sign n

theorem read_invariant {p n : Nat} (hp : Prime p) (hn : 0 < n) (s : Int) :
    read (p * n) (-s) = read n s := by
  rw [read, read, sign_flip hp hn, Int.neg_mul_neg]

/-- Mask all multiples of exceptional primes dividing the fixed integer B. -/
def masked (B n : Nat) : Int := if Nat.gcd n B = 1 then sign n else 0

theorem masked_one (B : Nat) : masked B 1 = 1 := by
  simp [masked, sign_one]

theorem masked_zero_iff (B n : Nat) : masked B n = 0 ↔ Nat.gcd n B ≠ 1 := by
  unfold masked
  split
  · have hs := sign_values n
    omega
  · simp_all

theorem masked_values (B n : Nat) :
    masked B n = 0 ∨ masked B n = 1 ∨ masked B n = -1 := by
  unfold masked
  split
  · exact Or.inr (sign_values n)
  · exact Or.inl rfl

theorem masked_mul (B : Nat) {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    masked B (m * n) = masked B m * masked B n := by
  by_cases hg : Nat.gcd m B = 1
  · unfold masked
    rw [Nat.gcd_mul_right_left_of_gcd_eq_one hg, if_pos hg, sign_mul hm hn]
    split
    · rfl
    · rw [Int.mul_zero]
  · have hbad : Nat.gcd (m * n) B ≠ 1 := by
      intro h
      have hd := Nat.gcd_dvd_gcd_mul_right_left m B n
      rw [h] at hd
      exact hg (Nat.eq_one_of_dvd_one hd)
    rw [(masked_zero_iff _ _).mpr hbad, (masked_zero_iff _ _).mpr hg, Int.zero_mul]

/-- Even the unmasked model has no eventual period. From any proposed tail
and step M, a large multiple a of M and its double must agree on the tail.
The prime two forces opposite signs. This needs no prime-existence input. -/
theorem sign_no_tail {i M : Nat} (hM : 0 < M) :
    ¬ ∀ n : Nat, i ≤ n → sign (n + M) = sign n := by
  intro h
  let a := M * (i + 1)
  have ha : i + 1 ≤ a := Nat.le_mul_of_pos_left _ hM
  have hiter : ∀ k, sign (a + M * k) = sign a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, h _ (by omega), ih]
  have he := hiter (i + 1)
  have htwo : Prime 2 := by
    refine ⟨by decide, ?_⟩
    intro d hd
    have hpos := Nat.pos_of_dvd_of_pos hd (by decide)
    have hle := Nat.le_of_dvd (by decide) hd
    omega
  change sign (a + a) = sign a at he
  rw [← Nat.two_mul, sign_flip htwo (by omega)] at he
  have hs := sign_values a
  omega

theorem masked_one_no_period {M : Nat} (hM : 0 < M) :
    ¬ ∀ n : Nat, 0 < n → masked 1 (n + M) = masked 1 n := by
  intro h
  apply sign_no_tail (i := 1) hM
  intro n hn
  simpa [masked] using h n hn

/-- The only prime-existence input to the obstruction. -/
def PrimesOneMod : Prop :=
  ∀ m : Nat, 0 < m → ∃ p k : Nat, Prime p ∧ p = 1 + m * k

/-- A prime agreeing with one at both cutoffs has the opposite sign. -/
theorem masked_witness (hpr : PrimesOneMod) {B M : Nat} (hB : 0 < B) (hM : 0 < M) :
    ∃ p k : Nat, Prime p ∧ p = 1 + M * k ∧ Nat.gcd p B = 1 ∧ masked B p = -1 := by
  obtain ⟨p, k, hp, heq⟩ := hpr (M * B) (Nat.mul_pos hM hB)
  have hg : Nat.gcd p B = 1 := by
    rw [heq, Nat.mul_comm M B, Nat.mul_assoc, Nat.gcd_add_mul_left_left,
      Nat.gcd_one_left]
  refine ⟨p, B * k, hp, ?_, hg, ?_⟩
  · rw [heq, Nat.mul_assoc]
  · rw [masked, if_pos hg, sign_prime hp]

theorem masked_no_period (hpr : PrimesOneMod) {B M : Nat} (hB : 0 < B) (hM : 0 < M) :
    ¬ ∀ n : Nat, 0 < n → masked B (n + M) = masked B n := by
  intro h
  have cycle : ∀ k, masked B (1 + M * k) = 1 := by
    intro k
    induction k with
    | zero => simp [masked_one]
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, h _ (by omega), ih]
  obtain ⟨p, k, _, heq, _, hneg⟩ := masked_witness hpr hB hM
  rw [heq, cycle] at hneg
  contradiction

end R2D247.PrimeFlip
