/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
# Addendum 235. Compatible advances and the arithmetic weight

The integer count is constructed as a finite type with mutually inverse numbering
functions. This module uses no analytic identities or assumptions about occupancy.
-/

namespace R2D.A235.Weight

/-- Elementary positive-divisor definition of a prime. -/
def Prime (p : Nat) : Prop := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Positive powers, indexed by exponent minus one. -/
def PrimePower (n : Nat) : Prop := ∃ p k : Nat, Prime p ∧ n = p ^ (k+1)

def Mixed (n : Nat) : Prop :=
  ∃ p q : Nat, Prime p ∧ Prime q ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n

theorem prime_factor (n : Nat) (hn : 1 < n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : Prime n
    · exact ⟨n, hp, Nat.dvd_refl _⟩
    apply Classical.byContradiction
    intro h
    apply hp
    refine ⟨hn, ?_⟩
    intro d hd
    by_cases h1 : d = 1
    · exact Or.inl h1
    by_cases he : d = n
    · exact Or.inr he
    have pn : 0 < n := by omega
    have hd0 := Nat.pos_of_dvd_of_pos hd pn
    have hlt := Nat.lt_of_le_of_ne (Nat.le_of_dvd pn hd) he
    obtain ⟨q, hq, hqd⟩ := ih d hlt (by omega)
    exact False.elim (h ⟨q, hq, Nat.dvd_trans hqd hd⟩)

theorem two_cases (n : Nat) (hn : 1 < n) : PrimePower n ∨ Mixed n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨p, hp, hd⟩ := prime_factor n hn
    have h1 := hp.1
    have hpn : 0 < n := by omega
    have hpos := Nat.div_pos (Nat.le_of_dvd hpn hd) (by omega)
    have he := Nat.mul_div_cancel' hd
    have hdiv : n / p ∣ n := ⟨p, (Nat.div_mul_cancel hd).symm⟩
    by_cases ht : n / p = 1
    · rw [ht, Nat.mul_one] at he
      exact Or.inl ⟨p, 0, hp, by simpa using he.symm⟩
    rcases ih (n/p) (Nat.div_lt_self hpn h1) (by omega) with ⟨q, k, hq, hqpow⟩ | hm
    · by_cases eq : p = q
      · subst q
        rw [hqpow] at he
        exact Or.inl ⟨p, k+1, hp, he.symm.trans Nat.pow_succ'.symm⟩
      · have hqp : q ∣ n/p := by rw [hqpow, Nat.pow_succ']; exact Nat.dvd_mul_right _ _
        exact Or.inr ⟨p, q, hp, hq, eq, hd, Nat.dvd_trans hqp hdiv⟩
    · obtain ⟨s,t,hs,ht,hne,hsd,htd⟩ := hm
      exact Or.inr ⟨s,t,hs,ht,hne,Nat.dvd_trans hsd hdiv,Nat.dvd_trans htd hdiv⟩

theorem distinct_primes_coprime {p q : Nat} (hp : Prime p) (hq : Prime q)
    (hne : p ≠ q) : Nat.gcd p q = 1 := by
  rcases hp.2 _ (Nat.gcd_dvd_left p q) with h | h
  · exact h
  · rcases hq.2 _ (Nat.gcd_dvd_right p q) with e | e
    · exact e
    · exact False.elim (hne (h.symm.trans e))

theorem divisor_of_prime_power {p d : Nat} (hp : Prime p) (k : Nat) (hd : d ∣ p^k) :
    ∃ j, j ≤ k ∧ d = p^j := by
  induction k generalizing d with
  | zero =>
    simp only [Nat.pow_zero] at hd
    exact ⟨0, Nat.le_refl _, Nat.eq_one_of_dvd_one hd⟩
  | succ k ih =>
    rw [Nat.pow_succ] at hd
    obtain ⟨a,b,ha,hb,he⟩ := Nat.dvd_mul.mp hd
    obtain ⟨j,hj,hjpow⟩ := ih ha
    rcases hp.2 b hb with h | h
    · rw [h, Nat.mul_one, hjpow] at he
      exact ⟨j, by omega, he.symm⟩
    · rw [h, hjpow, ← Nat.pow_succ] at he
      exact ⟨j+1, by omega, he.symm⟩

theorem proper_divisor_of_power {p d k : Nat} (hp : Prime p) (hd : d ∣ p^(k+1))
    (hlt : d < p^(k+1)) : d ∣ p^k := by
  obtain ⟨j,_,rfl⟩ := divisor_of_prime_power hp (k+1) hd
  exact Nat.pow_dvd_pow _ (Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right hp.1).mp hlt))

theorem power_dvd_lcm {p a b k : Nat} (hp : Prime p) (ha : 0 < a)
    (hd : p^k ∣ Nat.lcm a b) : p^k ∣ a ∨ p^k ∣ b := by
  have hc : Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) = 1 :=
    Nat.gcd_div_gcd_div_gcd_of_pos_left ha
  by_cases h : p ∣ b / Nat.gcd a b
  · have cop : Nat.gcd p (a / Nat.gcd a b) = 1 := by
      have h1 := Nat.gcd_dvd_left p (a / Nat.gcd a b)
      have h2 := Nat.gcd_dvd_right p (a / Nat.gcd a b)
      exact Nat.eq_one_of_dvd_one (hc ▸ Nat.dvd_gcd h2 (Nat.dvd_trans h1 h))
    have he : Nat.lcm a b = b * (a / Nat.gcd a b) := by
      rw [Nat.lcm, Nat.mul_comm a b, Nat.mul_div_assoc b (Nat.gcd_dvd_left a b)]
    rw [he, ← Nat.dvd_mul_gcd_iff_dvd_mul,
        Nat.gcd_pow_left_of_gcd_eq_one cop, Nat.mul_one] at hd
    exact Or.inr hd
  · have cop : Nat.gcd p (b / Nat.gcd a b) = 1 := by
      rcases hp.2 _ (Nat.gcd_dvd_left p (b / Nat.gcd a b)) with e | e
      · exact e
      · exact False.elim (h (e ▸ Nat.gcd_dvd_right p (b / Nat.gcd a b)))
    rw [Nat.lcm, Nat.mul_div_assoc a (Nat.gcd_dvd_right a b),
        ← Nat.dvd_mul_gcd_iff_dvd_mul, Nat.gcd_pow_left_of_gcd_eq_one cop, Nat.mul_one] at hd
    exact Or.inl hd

/-- Joint return of all counters of lengths one through n. -/
def joint : Nat → Nat
  | 0 => 1
  | n+1 => Nat.lcm (joint n) (n+1)

theorem joint_positive (n : Nat) : 0 < joint n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_zero_of_lt ih) (Nat.succ_ne_zero _))

theorem joint_covers {d n : Nat} (hd : 0 < d) (hle : d ≤ n) : d ∣ joint n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hle with h | h
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)
    · subst d; exact Nat.dvd_lcm_right _ _

theorem power_dvd_joint {p k n : Nat} (hp : Prime p) (hk : 0 < k)
    (hd : p^k ∣ joint n) : p^k ≤ n := by
  induction n with
  | zero =>
    have hgt : p^0 < p^k := (Nat.pow_lt_pow_iff_right hp.1).mpr hk
    have e : p^k = 1 := Nat.eq_one_of_dvd_one hd
    rw [e, Nat.pow_zero] at hgt
    omega
  | succ n ih =>
    rcases power_dvd_lcm hp (joint_positive n) hd with h | h
    · exact Nat.le_succ_of_le (ih h)
    · exact Nat.le_of_dvd (Nat.succ_pos n) h

/-- A displacement leaves every proper divisor comparison unchanged. -/
def Preserves (n r : Nat) : Prop := ∀ d, d ∣ n → d < n → d ∣ r

theorem preserves_iff_residues {n r : Nat} :
    Preserves n r ↔ ∀ d, d ∣ n → d < n → ∀ x, ((x+r) % n) % d = (x % n) % d := by
  constructor
  · intro hr d hd hlt x
    rw [Nat.mod_mod_of_dvd _ hd, Nat.mod_mod_of_dvd _ hd,
      Nat.add_mod, Nat.mod_eq_zero_of_dvd (hr d hd hlt), Nat.add_zero, Nat.mod_mod]
  · intro hr d hd hlt
    have h := hr d hd hlt 0
    rw [Nat.zero_add, Nat.mod_mod_of_dvd _ hd, Nat.zero_mod, Nat.zero_mod] at h
    exact Nat.dvd_of_mod_eq_zero h

/-- The gcd with all preceding lengths will turn out to be the spacing
between exactly the allowed advances. -/
def spacing (n : Nat) := Nat.gcd n (joint (n-1))

def h (n : Nat) := n / spacing n

theorem spacing_pos {n : Nat} (hn : 0 < n) : 0 < spacing n :=
  Nat.gcd_pos_of_pos_left _ hn

theorem spacing_dvd (n : Nat) : spacing n ∣ n := Nat.gcd_dvd_left _ _

theorem spacing_preserves {n : Nat} (hn : 0 < n) : Preserves n (spacing n) := by
  intro d hd ht
  exact Nat.dvd_gcd hd (joint_covers (Nat.pos_of_dvd_of_pos hd hn) (by omega))

theorem power_gt_one {p : Nat} (hp : Prime p) (k : Nat) : 1 < p^(k+1) := by
  have : p^0 < p^(k+1) := (Nat.pow_lt_pow_iff_right hp.1).mpr (Nat.succ_pos k)
  exact this

theorem spacing_prime {p : Nat} (hp : Prime p) (k : Nat) : spacing (p^(k+1)) = p^k := by
  have hn : 0 < p^(k+1) := Nat.lt_trans Nat.zero_lt_one (power_gt_one hp k)
  apply Nat.dvd_antisymm
  · apply proper_divisor_of_power hp (spacing_dvd _)
    apply Nat.lt_of_le_of_ne (Nat.le_of_dvd hn (spacing_dvd _))
    intro he
    have hd : spacing (p^(k+1)) ∣ joint (p^(k+1)-1) := Nat.gcd_dvd_right _ _
    rw [he] at hd
    have : p^(k+1) ≤ p^(k+1)-1 := power_dvd_joint hp (Nat.succ_pos k) hd
    omega
  · exact spacing_preserves hn _ (Nat.pow_dvd_pow p (Nat.le_succ k))
      ((Nat.pow_lt_pow_iff_right hp.1).mpr (Nat.lt_succ_self k))

theorem h_prime {p : Nat} (hp : Prime p) (k : Nat) : h (p^(k+1)) = p := by
  unfold h
  rw [spacing_prime hp k, Nat.pow_succ]
  exact Nat.mul_div_cancel_left _ (Nat.pow_pos (Nat.lt_trans Nat.zero_lt_one hp.1))

theorem mixed_forces_full {n r : Nat} (hn : 0 < n) (hm : Mixed n)
    (hr : Preserves n r) : n ∣ r := by
  obtain ⟨p,q,hp,hq,hne,hpd,hqd⟩ := hm
  have step (s : Nat) (hs : Prime s) (hsd : s ∣ n) : n ∣ s*r := by
    have hsdiv : n/s ∣ n := ⟨s, (Nat.div_mul_cancel hsd).symm⟩
    have hmul := Nat.mul_dvd_mul_left s (hr _ hsdiv (Nat.div_lt_self hn hs.1))
    rw [Nat.mul_div_cancel' hsd] at hmul
    exact hmul
  have hg := Nat.dvd_gcd (step p hp hpd) (step q hq hqd)
  rw [Nat.gcd_mul_right, distinct_primes_coprime hp hq hne, Nat.one_mul] at hg
  exact hg

theorem spacing_mixed {n : Nat} (hn : 0 < n) (hm : Mixed n) : spacing n = n :=
  Nat.dvd_antisymm (spacing_dvd _) (mixed_forces_full hn hm (spacing_preserves hn))

theorem h_mixed {n : Nat} (hn : 0 < n) (hm : Mixed n) : h n = 1 := by
  unfold h
  rw [spacing_mixed hn hm, Nat.div_self hn]

theorem h_gt_one_iff {n : Nat} (hn : 1 < n) : 1 < h n ↔ PrimePower n := by
  constructor
  · intro hh
    rcases two_cases n hn with hp | hm
    · exact hp
    · rw [h_mixed (by omega) hm] at hh
      omega
  · rintro ⟨p,k,hp,rfl⟩
    rw [h_prime hp k]
    exact hp.1

theorem preserves_iff_spacing {n r : Nat} (hn : 1 < n) :
    Preserves n r ↔ spacing n ∣ r := by
  have hpos : 0 < n := by omega
  constructor
  · intro hr
    rcases two_cases n hn with ⟨p,k,hp,rfl⟩ | hm
    · rw [spacing_prime hp k]
      exact hr _ (Nat.pow_dvd_pow p (Nat.le_succ k))
        ((Nat.pow_lt_pow_iff_right hp.1).mpr (Nat.lt_succ_self k))
    · rw [spacing_mixed hpos hm]
      exact mixed_forces_full hpos hm hr
  · intro hdiv d hd ht
    exact Nat.dvd_trans (spacing_preserves hpos d hd ht) hdiv

theorem joint_growth {n : Nat} (hn : 0 < n) : joint n = joint (n-1) * h n := by
  cases n with
  | zero => omega
  | succ n =>
    unfold h spacing
    rw [Nat.succ_sub_one, joint, Nat.lcm, Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _),
      Nat.gcd_comm (joint n)]

theorem h_is_joint_ratio {n : Nat} (hn : 0 < n) : h n = joint n / joint (n-1) := by
  rw [joint_growth hn, Nat.mul_div_cancel_left _ (joint_positive _)]

/-- A certificate that a type has exactly N elements. -/
structure Numbering (α : Type) (N : Nat) where
  rank : α → Fin N
  unrank : Fin N → α
  unrank_rank : ∀ x, unrank (rank x) = x
  rank_unrank : ∀ i, rank (unrank i) = i

def Advance (n : Nat) := {r : Fin n // Preserves n r.val}

theorem h_mul_spacing (n : Nat) : h n * spacing n = n :=
  Nat.div_mul_cancel (spacing_dvd n)

theorem h_positive {n : Nat} (hn : 0 < n) : 0 < h n :=
  Nat.div_pos (Nat.le_of_dvd hn (spacing_dvd _)) (spacing_pos hn)

/-- The allowed shifts, in order, are exactly 0, m, 2m, ..., n-m,
where m = spacing n. -/
def advanceNumbering {n : Nat} (hn : 1 < n) : Numbering (Advance n) (h n) where
  rank r := ⟨r.val.val / spacing n, by
    apply (Nat.div_lt_iff_lt_mul (spacing_pos (Nat.lt_trans Nat.zero_lt_one hn))).mpr
    rw [h_mul_spacing]
    exact r.val.isLt⟩
  unrank i := ⟨⟨i.val * spacing n, by
    have ht := Nat.mul_lt_mul_of_pos_right i.isLt (spacing_pos (Nat.lt_trans Nat.zero_lt_one hn))
    rw [h_mul_spacing] at ht
    exact ht⟩, (preserves_iff_spacing hn).mpr (Nat.dvd_mul_left _ _)⟩
  unrank_rank r := Subtype.ext (Fin.ext
    (Nat.div_mul_cancel ((preserves_iff_spacing hn).mp r.property)))
  rank_unrank i := Fin.ext (Nat.mul_div_cancel i.val (spacing_pos (Nat.lt_trans Nat.zero_lt_one hn)))

def primeAdvances {p : Nat} (hp : Prime p) (k : Nat) : Numbering (Advance (p^(k+1))) p := by
  simpa only [h_prime hp k] using advanceNumbering (power_gt_one hp k)

def mixedAdvances {n : Nat} (hn : 1 < n) (hm : Mixed n) : Numbering (Advance n) 1 := by
  simpa only [h_mixed (Nat.lt_trans Nat.zero_lt_one hn) hm] using advanceNumbering hn

/-- Encode independent rows by digits in base b. -/
def Numbering.rows {α : Type} {b : Nat} (B : Numbering α b) (hb : 0 < b)
    (a : Nat) : Numbering (Fin a → α) (b^a) := by
  induction a with
  | zero =>
    exact {
      rank := fun _ => ⟨0, by simp⟩
      unrank := fun _ i => Fin.elim0 i
      unrank_rank := fun _ => funext (fun i => Fin.elim0 i)
      rank_unrank := fun i => Fin.ext (by
        have := i.isLt
        simp only [Nat.pow_zero] at this
        exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ this)).symm)
    }
  | succ a A =>
    rw [Nat.pow_succ]
    let encode : (Fin (a+1) → α) → Fin (b^a * b) := fun x =>
      ⟨(B.rank (x 0)).val + b * (A.rank (fun i => x i.succ)).val, by
        have h0 := (B.rank (x 0)).isLt
        have ht := Nat.mul_le_mul_left b (Nat.succ_le_of_lt (A.rank (fun i => x i.succ)).isLt)
        rw [Nat.mul_succ] at ht
        rw [Nat.mul_comm (b^a)]
        omega⟩
    let decode : Fin (b^a * b) → Fin (a+1) → α := fun i =>
      Fin.cases (motive := fun _ => α) (B.unrank ⟨i.val % b, Nat.mod_lt _ hb⟩)
        (A.unrank ⟨i.val / b, (Nat.div_lt_iff_lt_mul hb).mpr i.isLt⟩)
    refine ⟨encode, decode, ?_, ?_⟩
    · intro x
      funext i
      cases i using Fin.cases with
      | zero =>
        simp only [decode, encode, Fin.cases_zero]
        apply Eq.trans _ (B.unrank_rank (x 0))
        apply congrArg B.unrank
        apply Fin.ext
        exact (Nat.add_mul_mod_self_left _ b _).trans (Nat.mod_eq_of_lt (B.rank (x 0)).isLt)
      | succ j =>
        simp only [decode, encode, Fin.cases_succ]
        have hs : A.rank (fun i => x i.succ) =
            ⟨((B.rank (x 0)).val + b * (A.rank (fun i => x i.succ)).val) / b,
              (Nat.div_lt_iff_lt_mul hb).mpr (encode x).isLt⟩ := by
          apply Fin.ext
          simp only [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (B.rank (x 0)).isLt,
            Nat.zero_add]
        rw [← hs, A.unrank_rank]
    · intro i
      apply Fin.ext
      simp only [encode, decode, Fin.cases_zero, Fin.cases_succ, B.rank_unrank, A.rank_unrank]
      exact Nat.mod_add_div _ _

/-- A tuple giving one compatible displacement per coarse row has h(n)^a choices. -/
def rowNumbering {n : Nat} (hn : 1 < n) (a : Nat) :
    Numbering (Fin a → Advance n) ((h n)^a) :=
  (advanceNumbering hn).rows (h_positive (Nat.lt_trans Nat.zero_lt_one hn)) a

def primeRows {p : Nat} (hp : Prime p) (k a : Nat) :
    Numbering (Fin a → Advance (p^(k+1))) (p^a) :=
  (primeAdvances hp k).rows (Nat.lt_trans Nat.zero_lt_one hp.1) a

def mixedRows {n : Nat} (hn : 1 < n) (hm : Mixed n) (a : Nat) :
    Numbering (Fin a → Advance n) 1 := by
  simpa only [Nat.one_pow] using (mixedAdvances hn hm).rows Nat.zero_lt_one a

/-! ## Simultaneous extension of the earlier counters (Addendum 203) -/

/-- A version of Bézout's identity with both orientations and natural coefficients. -/
theorem bezout_pair (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    (∃ u v, a*u = Nat.gcd a b + b*v) ∧ (∃ u v, b*u = Nat.gcd a b + a*v) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases he : b % a = 0
    · have hd := Nat.dvd_of_mod_eq_zero he
      rw [Nat.gcd_eq_left hd]
      refine ⟨⟨1, 0, by simp⟩, ⟨1, b/a - 1, ?_⟩⟩
      have hpos := Nat.div_pos (Nat.le_of_dvd hb hd) ha
      rw [Nat.mul_one, Nat.add_comm a, ← Nat.mul_succ, Nat.succ_eq_add_one,
        Nat.sub_add_cancel (show 1 ≤ b/a from hpos),
        Nat.mul_div_cancel' hd]
    obtain ⟨⟨u,v,hu⟩, ⟨s,t,hs⟩⟩ := ih (b%a) (Nat.mod_lt _ ha) a (by omega) ha
    rw [Nat.gcd_rec a b]
    constructor
    · refine ⟨s + (b/a)*t, t, ?_⟩
      rw [Nat.mul_add, hs, Nat.add_assoc, ← Nat.mul_assoc, ← Nat.add_mul, Nat.mod_add_div]
    · refine ⟨u, v + (b/a)*u, ?_⟩
      calc
        b*u = (b%a + a*(b/a))*u := by rw [Nat.mod_add_div]
        _ = _ := by rw [Nat.add_mul, hu, Nat.add_assoc, Nat.mul_assoc, Nat.mul_add]

/-- A simultaneous displacement leaves the readings at lengths 1 through n−1
unchanged and advances the reading at n by r. -/
def ExtensionShift (n r : Nat) : Prop :=
  ∃ t : Nat, (∀ d, 0 < d → d < n → d ∣ t) ∧ t % n = r % n

/-- Every compatible change of the last reading preserves the proper divisors.
Conversely, each such displacement can be realized from any common starting mark. -/
theorem preserves_iff_extension {n r : Nat} (hn : 1 < n) :
    Preserves n r ↔ ExtensionShift n r := by
  have hn0 : 0 < n := by omega
  constructor
  · intro hr
    obtain ⟨k,hk⟩ := (preserves_iff_spacing hn).mp hr
    obtain ⟨u,v,hu⟩ := (bezout_pair n (joint (n-1)) hn0 (joint_positive _)).2
    refine ⟨joint (n-1) * (u*k), ?_, ?_⟩
    · intro d hd ht
      exact Nat.dvd_trans (joint_covers hd (by omega)) (Nat.dvd_mul_right _ _)
    · rw [← Nat.mul_assoc, hu, Nat.add_mul, Nat.mul_assoc n v k, Nat.add_mul_mod_self_left]
      rw [hk]
      rfl
  · rintro ⟨t,ht,he⟩ d hd hlt
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mod_mod_of_dvd r hd, ← he, Nat.mod_mod_of_dvd t hd]
    exact Nat.mod_eq_zero_of_dvd (ht d (Nat.pos_of_dvd_of_pos hd hn0) hlt)

/-- In terms of actual readings, each extension from a common mark x can be
changed to the indicated extension y without changing any preceding reading. -/
theorem preserves_iff_extensions_at_every_mark {n r : Nat} (hn : 1 < n) :
    Preserves n r ↔ ∀ x : Nat, ∃ y : Nat,
      (∀ d, 0 < d → d < n → y % d = x % d) ∧ y % n = (x+r) % n := by
  rw [preserves_iff_extension hn]
  constructor
  · rintro ⟨t,ht,he⟩ x
    refine ⟨x+t, ?_, ?_⟩
    · intro d hd ht'
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (ht d hd ht'), Nat.add_zero, Nat.mod_mod]
    · rw [Nat.add_mod x t, Nat.add_mod x r, he]
  · intro h
    obtain ⟨y,hy,he⟩ := h 0
    rw [Nat.zero_add] at he
    refine ⟨y, ?_, he⟩
    intro d hd ht
    apply Nat.dvd_of_mod_eq_zero
    rw [hy d hd ht, Nat.zero_mod]

end R2D.A235.Weight
