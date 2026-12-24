import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.VonMangoldt
import Mathlib.Tactic

/-! R²D Addendum 203: primes as elementary entropy increments.
All arithmetic is exact. The cyclic recurrence and admission of all stable
quotients are model conditions, not claims about arbitrary physical boundaries. -/

open scoped BigOperators
namespace R2D203

noncomputable def entropy (n : ℕ) : ℝ := Real.log n

theorem entropy_mul (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    entropy (a*b) = entropy a + entropy b := by
  unfold entropy
  push_cast
  exact Real.log_mul (by exact_mod_cast ha.ne') (by exact_mod_cast hb.ne')

theorem entropy_injective_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : entropy a = entropy b) : a = b := by
  have hh : (a:ℝ) = (b:ℝ) :=
    Real.strictMonoOn_log.injOn (by change 0 < (a:ℝ); exact_mod_cast ha) (by change 0 < (b:ℝ); exact_mod_cast hb) h
  exact_mod_cast hh

def EntropyAtom (n : ℕ) : Prop :=
  1 < n ∧ ∀ a b : ℕ, 1 < a → 1 < b → entropy n ≠ entropy a + entropy b

/-- 203.1: positive logarithmic counts are additive atoms exactly at primes. -/
theorem prime_entropy_atom (n : ℕ) : EntropyAtom n ↔ n.Prime := by
  constructor
  · rintro ⟨hn,h⟩
    refine Nat.prime_def_lt'.2 ⟨by omega, ?_⟩
    intro a ha halt hd
    obtain ⟨b, rfl⟩ := hd
    have hb : 1 < b := by
      by_contra! h'
      interval_cases b <;> simp_all
    exact h a b (by omega) hb (entropy_mul a b (by omega) (by omega))
  · intro hp
    refine ⟨hp.one_lt, ?_⟩
    intro a b ha hb he
    have hn : n=a*b := entropy_injective_pos hp.pos (by positivity)
      (he.trans (entropy_mul a b (by omega) (by omega)).symm)
    have hd : a ∣ n := ⟨b,hn⟩
    rcases (Nat.prime_def.1 hp).2 a hd with heq | heq
    · omega
    · have hlt : a < a*b := by nlinarith
      omega

theorem entropy_prime_sum (n : ℕ) :
    entropy n = n.factorization.sum (fun p k => (k:ℝ)*Real.log p) :=
  Real.log_nat_eq_sum_factorization n

/-! 203.2: derive the admissible quotient periods from shift invariance. -/

/-- A relation expressing native identity in a cyclic presentation. -/
def ShiftStable (s : Setoid ℕ) : Prop :=
  ∀ a b : ℕ, s.r (a+1) (b+1) ↔ s.r a b

theorem shift_many (s : Setoid ℕ) (hs : ShiftStable s) (a b k : ℕ) :
    s.r (a+k) (b+k) ↔ s.r a b := by
  induction k with
  | zero => simp
  | succ k ih =>
    simpa only [Nat.add_succ] using (hs (a+k) (b+k)).trans ih

theorem stable_period (s : Setoid ℕ) (hs : ShiftStable s) (d : ℕ)
    (hd : s.r 0 d) (x : ℕ) : s.r x (x+d) := by
  simpa [Nat.add_comm] using (shift_many s hs 0 d x).2 hd

theorem stable_reduce (s : Setoid ℕ) (hs : ShiftStable s) (d : ℕ)
    (hd : 0 < d) (hp : s.r 0 d) (x : ℕ) : s.r (x % d) x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x < d
    · rw [Nat.mod_eq_of_lt h]
    · have hle : d ≤ x := by omega
      have hh : (x-d)%d = x%d := by
        conv_rhs => rw [← Nat.sub_add_cancel hle]
        simp
      have h1 := ih (x-d) (by omega)
      have h2 := stable_period s hs d hp (x-d)
      rw [hh] at h1
      rw [Nat.sub_add_cancel hle] at h2
      exact s.trans h1 h2

/-- 203.2: Every translation-invariant equivalence on successive marks
    with a positive return N is congruence modulo a positive divisor of N. -/
theorem recurrence_classification (s : Setoid ℕ) (hs : ShiftStable s)
    (N : ℕ) (hN : 0 < N) (hr : s.r 0 N) :
    ∃ d : ℕ, 0 < d ∧ d ∣ N ∧ ∀ a b, s.r a b ↔ a % d = b % d := by
  classical
  have hex : ∃ k : ℕ, 0 < k ∧ s.r 0 k := ⟨N,hN,hr⟩
  let d := Nat.find hex
  have hd : 0 < d ∧ s.r 0 d := Nat.find_spec hex
  have hmin : ∀ k, 0 < k → s.r 0 k → d ≤ k :=
    fun k hk h => Nat.find_min' hex ⟨hk,h⟩
  have small_unique (x y : ℕ) (hx : x < d) (hy : y < d)
      (hxy : s.r x y) : x = y := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have hh : s.r 0 (y-x) := by
        apply (shift_many s hs 0 (y-x) x).1
        simpa [Nat.sub_add_cancel h.le] using hxy
      have := hmin (y-x) (by omega) hh
      omega
    · have hh : s.r 0 (x-y) := by
        apply (shift_many s hs 0 (x-y) y).1
        simpa [Nat.sub_add_cancel h.le] using s.symm hxy
      have := hmin (x-y) (by omega) hh
      omega
  have charac : ∀ a b, s.r a b ↔ a%d=b%d := by
    intro a b
    have ha := stable_reduce s hs d hd.1 hd.2 a
    have hb := stable_reduce s hs d hd.1 hd.2 b
    constructor
    · intro h
      exact small_unique _ _ (Nat.mod_lt _ hd.1) (Nat.mod_lt _ hd.1)
        (s.trans ha (s.trans h (s.symm hb)))
    · intro h
      rw [h] at ha
      exact s.trans (s.symm ha) hb
  refine ⟨d,hd.1,?_,charac⟩
  have h := (charac 0 N).1 hr
  exact Nat.dvd_of_mod_eq_zero (by simpa using h.symm)

def residueSetoid (d : ℕ) : Setoid ℕ where
  r a b := a%d=b%d
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h g => h.trans g⟩

theorem residue_shift (d : ℕ) : ShiftStable (residueSetoid d) := by
  intro a b
  change (a+1) ≡ (b+1) [MOD d] ↔ a ≡ b [MOD d]
  rw [Nat.modEq_iff_dvd, Nat.modEq_iff_dvd]
  push_cast
  ring_nf

theorem residue_return {d N : ℕ} (h : d ∣ N) : (residueSetoid d).r 0 N := by
  change 0%d=N%d
  simp [Nat.mod_eq_zero_of_dvd h]


theorem residue_period_unique {d e : ℕ} (_hd : 0 < d) (_he : 0 < e)
    (h : ∀ a b : ℕ, a%d=b%d ↔ a%e=b%e) : d=e := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_of_mod_eq_zero
    have hh := (h 0 e).2 (by simp)
    simpa using hh.symm
  · apply Nat.dvd_of_mod_eq_zero
    have hh := (h 0 d).1 (by simp)
    simpa using hh.symm

theorem refinement_iff_dvd {d e : ℕ} (_hd : 0 < d) (_he : 0 < e) :
    (∀ x y : ℕ, x%e=y%e → x%d=y%d) ↔ d ∣ e := by
  constructor
  · intro h
    exact Nat.dvd_of_mod_eq_zero (by simpa using (h 0 e (by simp)).symm)
  · intro h x y hxy
    have hh := congrArg (fun v : ℕ => v%d) hxy
    simpa only [Nat.mod_mod_of_dvd _ h] using hh

def readings (N d : ℕ) : Finset ℕ := (Finset.range N).image (fun x => x%d)

theorem residue_readings_count {N d : ℕ} (h : 0 < d) (hle : d ≤ N) :
    (readings N d).card = d := by
  have he : readings N d = Finset.range d := by
    ext x
    simp only [readings, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact Nat.mod_lt _ h
    · intro hx
      exact ⟨x,hx.trans_le hle,Nat.mod_eq_of_lt hx⟩
  rw [he,Finset.card_range]

/-! 203.3: the covers of the admissible refinement lattice have prime index. -/

def Cover (d e : ℕ) : Prop :=
  d < e ∧ d ∣ e ∧ ¬ ∃ f, d < f ∧ f < e ∧ d ∣ f ∧ f ∣ e

/-- 203.3: in the full divisor lattice a refinement is a cover iff
    its integer index is prime. -/
theorem prime_index_replacement (d q : ℕ) (hd : 0 < d) (hq : 1 < q) :
    Cover d (d*q) ↔ q.Prime := by
  constructor
  · intro h
    refine Nat.prime_def_lt'.2 ⟨by omega, ?_⟩
    intro a ha haq had
    have h1 : d < d*a := by nlinarith
    have h2 : d*a < d*q := Nat.mul_lt_mul_of_pos_left haq hd
    exact h.2.2 ⟨d*a,h1,h2,dvd_mul_right d a,Nat.mul_dvd_mul_left d had⟩
  · intro hp
    refine ⟨by nlinarith, dvd_mul_right d q, ?_⟩
    rintro ⟨f,h1,h2,⟨a,rfl⟩,h4⟩
    have had : a ∣ q := Nat.dvd_of_mul_dvd_mul_left hd h4
    rcases (Nat.prime_def.1 hp).2 a had with h | h
    · simp [h] at h1
    · simp [h] at h2

theorem refinement_log (d q : ℕ) (hd : 0 < d) (hq : 0 < q) :
    entropy (d*q)-entropy d=entropy q := by
  rw [entropy_mul d q hd hq]
  ring

/-- For a list of integer prime indices whose product is the total index,
    the multiset of prime increments is independent of its order. -/
theorem prime_history_unique (n : ℕ) (a b : List ℕ)
    (ha : a.prod=n) (hb : b.prod=n)
    (hpa : ∀ p ∈ a, Nat.Prime p) (hpb : ∀ p ∈ b, Nat.Prime p) : a.Perm b :=
  (Nat.primeFactorsList_unique ha hpa).trans (Nat.primeFactorsList_unique hb hpb).symm

/-! 203.4: gcd is the overlap and lcm the joint count. -/

def joint (a b : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (a.lcm b)).image (fun u => (u%a,u%b))

theorem joint_mem_iff (a b x y : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (x,y) ∈ joint a b ↔ x < a ∧ y < b ∧ x ≡ y [MOD a.gcd b] := by
  simp only [joint, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨u,hu,rfl,rfl⟩
    refine ⟨Nat.mod_lt _ ha, Nat.mod_lt _ hb, ?_⟩
    change (u%a)%(a.gcd b) = (u%b)%(a.gcd b)
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left a b),
      Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right a b)]
  · rintro ⟨hx,hy,hxy⟩
    let u := Nat.chineseRemainder' hxy
    refine ⟨u.val,Nat.chineseRemainder'_lt_lcm hxy ha.ne' hb.ne',?_,?_⟩
    · have h := u.property.1
      change u.val%a=x%a at h
      simpa [Nat.mod_eq_of_lt hx] using h
    · have h := u.property.2
      change u.val%b=y%b at h
      simpa [Nat.mod_eq_of_lt hy] using h

theorem joint_count (a b : ℕ) : (joint a b).card = a.lcm b := by
  unfold joint
  rw [Finset.card_image_of_injOn,Finset.card_range]
  intro x hx y hy h
  have he := Prod.mk.inj h
  have hm : x ≡ y [MOD a.lcm b] := Nat.mod_lcm he.1 he.2
  change x%(a.lcm b)=y%(a.lcm b) at hm
  simpa [Nat.mod_eq_of_lt (Finset.mem_range.mp hx),
    Nat.mod_eq_of_lt (Finset.mem_range.mp hy)] using hm

/-- 203.4: the complete joint count and the shared count have complementary
    logs, with shared entropy given by gcd. -/
theorem shared_multiplicity (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    entropy ((joint a b).card) + entropy (a.gcd b) = entropy a + entropy b := by
  rw [joint_count, ← entropy_mul _ _ (Nat.lcm_pos ha hb) (Nat.gcd_pos_of_pos_left b ha),
    mul_comm (a.lcm b) (a.gcd b), Nat.gcd_mul_lcm, entropy_mul a b ha hb]

theorem coprime_full_pairing (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) :
    joint a b = (Finset.range a) ×ˢ (Finset.range b) := by
  ext z
  rcases z with ⟨x,y⟩
  rw [joint_mem_iff a b x y ha hb]
  simp only [Finset.mem_product, Finset.mem_range]
  simp [h.gcd_eq_one,Nat.ModEq,Nat.mod_one]

theorem shared_greatest (a b : ℕ) :
    a.gcd b ∣ a ∧ a.gcd b ∣ b ∧ ∀ d, d ∣ a → d ∣ b → d ∣ a.gcd b :=
  ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _, fun _ h₁ h₂ => Nat.dvd_gcd h₁ h₂⟩

theorem full_pairing_iff_coprime (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    joint a b = (Finset.range a) ×ˢ (Finset.range b) ↔ a.Coprime b := by
  constructor
  · intro h
    have hc : (joint a b).card = a*b := by
      rw [h,Finset.card_product,Finset.card_range,Finset.card_range]
    rw [joint_count] at hc
    have hg := Nat.gcd_mul_lcm a b
    rw [hc] at hg
    have hab : 0 < a*b := Nat.mul_pos ha hb
    change a.gcd b = 1
    nlinarith
  · exact coprime_full_pairing a b ha hb

/-! 203.5: exact prime-power increments of successive joint recurrences. -/

def R : ℕ → ℕ
  | 0 => 1
  | n+1 => (R n).lcm (n+1)

theorem R_pos (n : ℕ) : 0 < R n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.lcm_pos ih (by omega)

theorem R_dvd_iff (n t : ℕ) :
    R n ∣ t ↔ ∀ k : ℕ, 0 < k → k ≤ n → k ∣ t := by
  induction n with
  | zero => simp [R]; omega
  | succ n ih =>
    change (R n).lcm (n+1) ∣ t ↔ _
    rw [Nat.lcm_dvd_iff]
    constructor
    · intro h k hk hkn
      by_cases H : k ≤ n
      · exact ih.mp h.1 k hk H
      · have he : k=n+1 := by omega
        simpa [he] using h.2
    · intro h
      exact ⟨ih.mpr (fun k hk hkn => h k hk (by omega)), h (n+1) (by omega) (by omega)⟩

theorem prime_pow_dvd_R (p k n : ℕ) (hp : p.Prime) (hk : 0 < k) :
    p^k ∣ R n ↔ p^k ≤ n := by
  have hp1 : 1 < p^k := one_lt_pow₀ hp.one_lt hk.ne'
  induction n with
  | zero =>
    change p^k ∣ 1 ↔ p^k ≤ 0
    rw [Nat.dvd_one]
    omega
  | succ n ih =>
    change p^k ∣ (R n).lcm (n+1) ↔ p^k ≤ n+1
    rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero (R_pos n).ne' (by omega)),
      Nat.factorization_lcm (R_pos n).ne' (by omega)]
    change k ≤ max ((R n).factorization p) ((n+1).factorization p) ↔ p^k ≤ n+1
    rw [le_max_iff, ← hp.pow_dvd_iff_le_factorization (R_pos n).ne',
      ← hp.pow_dvd_iff_le_factorization (by omega : n+1 ≠ 0)]
    constructor
    · rintro (h|h)
      · have := ih.mp h
        omega
      · exact Nat.le_of_dvd (by omega) h
    · intro h
      by_cases h' : p^k ≤ n
      · exact Or.inl (ih.mpr h')
      · exact Or.inr (by rw [show p^k=n+1 by omega])

theorem R_nonprimepow_step (n : ℕ) (h : ¬IsPrimePow (n+1)) : R (n+1)=R n := by
  change (R n).lcm (n+1) = R n
  apply Nat.dvd_antisymm
  · apply Nat.lcm_dvd (dvd_refl _)
    apply (Nat.dvd_iff_prime_pow_dvd_dvd (R n) (n+1)).2
    intro p k hp hdiv
    by_cases hk : k=0
    · simp [hk]
    · apply (prime_pow_dvd_R p k n hp (by omega)).2
      have hle := Nat.le_of_dvd (by omega : 0 < n+1) hdiv
      by_contra! hn
      exact h ((isPrimePow_nat_iff _).2 ⟨p,k,hp,by omega,by omega⟩)
  · exact Nat.dvd_lcm_left _ _

theorem R_primepow_step (n p k : ℕ) (hp : p.Prime) (he : p^(k+1)=n+1) :
    R (n+1)=R n*p := by
  change (R n).lcm (n+1) = R n*p
  have hd : p^k ∣ R n := by
    by_cases hk : k=0
    · simp [hk]
    · apply (prime_pow_dvd_R p k n hp (by omega)).2
      have hpk : 0 < p^k := pow_pos hp.pos _
      have hp' := hp.one_lt
      rw [pow_succ] at he
      nlinarith
  have hnew : ¬ n+1 ∣ R n := by
    rw [← he, prime_pow_dvd_R p (k+1) n hp (by omega)]
    omega
  have hupper : (R n).lcm (n+1) ∣ R n*p := by
    apply Nat.lcm_dvd (dvd_mul_right _ _)
    rw [← he,pow_succ]
    obtain ⟨v,hv⟩ := hd
    refine ⟨v,?_⟩
    rw [hv]
    ring
  obtain ⟨q,hq⟩ := Nat.dvd_lcm_left (R n) (n+1)
  have hqp : q ∣ p := Nat.dvd_of_mul_dvd_mul_left (R_pos n) (hq ▸ hupper)
  rcases (Nat.prime_def.1 hp).2 q hqp with h | h
  · exfalso
    apply hnew
    have hh := Nat.dvd_lcm_right (R n) (n+1)
    rwa [hq,h,mul_one] at hh
  · rw [hq,h]

/-- 203.5a: the elementary arithmetic entropy increment is von Mangoldt. -/
theorem arithmetic_entropy_increment (n : ℕ) :
    entropy (R (n+1))-entropy (R n) = ArithmeticFunction.vonMangoldt (n+1) := by
  by_cases h : IsPrimePow (n+1)
  · obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff _).1 h
    cases k with
    | zero => omega
    | succ k =>
      rw [R_primepow_step n p k hp he, refinement_log _ _ (R_pos n) hp.pos,
        ← he,ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
      rfl
  · rw [R_nonprimepow_step n h,sub_self,ArithmeticFunction.vonMangoldt_eq_zero_iff.2 h]

noncomputable def chebyshev (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ArithmeticFunction.vonMangoldt (i+1)

/-- 203.5b: cumulative logarithmic multiplicity is the second Chebyshev function. -/
theorem arithmetic_entropy_growth (n : ℕ) : entropy (R n)=chebyshev n := by
  induction n with
  | zero => simp [R,entropy,chebyshev]
  | succ n ih =>
    rw [chebyshev,Finset.sum_range_succ,← chebyshev,← ih,← arithmetic_entropy_increment n]
    ring

end R2D203
