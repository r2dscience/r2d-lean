import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic

/-!
# R²D Addendum 205 — finite counting core
The count domains, not trajectories or independent parts, are the data.
The analytic estimates and RH criterion in the accompanying prose are not Lean claims.
-/

open Finset
open scoped BigOperators ArithmeticFunction
namespace R2D205

/-- The signed count in a complete elementary replacement cube. -/
def sign (s : Finset ℕ) : ℤ := (-1) ^ s.card

theorem sign_insert {s : Finset ℕ} {p : ℕ} (hp : p ∉ s) :
    sign (insert p s) = -sign s := by
  simp [sign, Finset.card_insert_of_not_mem hp, pow_succ]

theorem cube_neutral {s : Finset ℕ} (h : s.Nonempty) :
    ∑ A ∈ s.powerset, sign A = 0 := by
  obtain ⟨p, hp⟩ := h
  have he : s = insert p (s.erase p) := (Finset.insert_erase hp).symm
  rw [he, Finset.sum_powerset_insert (by simp : p ∉ s.erase p)]
  have hh : ∑ A ∈ (s.erase p).powerset, sign (insert p A) =
      -∑ A ∈ (s.erase p).powerset, sign A := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro A hA
    apply sign_insert
    intro hAp
    have hs := Finset.mem_powerset.mp hA hAp
    simp at hs
  rw [hh]
  simp

/-- Actual divisor sum, using the mathematical library's Möbius convolution. -/
theorem moebius_divisor_neutral (m : ℕ) (hm : m ≠ 1) :
    ∑ b ∈ m.divisors, ArithmeticFunction.moebius b = 0 := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta]
  exact ArithmeticFunction.one_apply_ne hm

/-- Coarsening all compatible pairs preserves signed mass even if identities merge. -/
theorem projection_preserves_signed_mass {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) (w : α → ℤ) :
    ∑ v ∈ s.image f, ∑ a ∈ s.filter (fun a => f a = v), w a =
      ∑ a ∈ s, w a := by
  classical
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_ite_eq]
  rw [if_pos (Finset.mem_image.mpr ⟨a, ha, rfl⟩)]

/-- Two receiving realizations can use the same monitored part with complementary signs.
    The minimal unused multiplier is an explicit premise. -/
theorem coverage_iff (P q N : ℕ) (hP : 0 < P) (hq : 2 ≤ q)
    (hc : Nat.Coprime q P)
    (hmin : ∀ b : ℕ, 2 ≤ b → Nat.Coprime b P → q ≤ b) :
    (∀ a : ℕ, a ∣ P → ∃ b : ℕ, 2 ≤ b ∧ Nat.Coprime b P ∧ a*b ≤ N) ↔
      P*q ≤ N := by
  constructor
  · intro h
    obtain ⟨b, hb, hbp, hbn⟩ := h P (dvd_refl P)
    exact (Nat.mul_le_mul_left P (hmin b hb hbp)).trans hbn
  · intro h a ha
    exact ⟨q, hq, hc, (Nat.mul_le_mul_right q (Nat.le_of_dvd hP ha)).trans h⟩

theorem prime_complement (a q : ℕ) (hq : q.Prime) (hc : Nat.Coprime a q) :
    ArithmeticFunction.moebius (a*q) = -ArithmeticFunction.moebius a := by
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
      ArithmeticFunction.moebius_apply_prime hq]
  ring

/-- Complete residue traversal: the q² omission bound uses q² as m. -/
theorem residue_renewal (m P n : ℕ) (hm : 0 < m) (hc : Nat.Coprime m P) :
    ∃ j < m, m ∣ n + j*P := by
  let f : ℕ → ℕ := fun j => (n+j*P)%m
  have hinj : ∀ a ∈ Finset.range m, ∀ b ∈ Finset.range m, f a = f b → a = b := by
    intro a ha b hb hab
    have hmod : n + a*P ≡ n + b*P [MOD m] := hab
    have hmul : a*P ≡ b*P [MOD m] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl n) hmod
    have hab' : a ≡ b [MOD m] := Nat.ModEq.cancel_left_of_coprime hc (by simpa [mul_comm] using hmul)
    change a % m = b % m at hab'
    exact (Nat.mod_eq_of_lt (Finset.mem_range.mp ha)).symm.trans
      (hab'.trans (Nat.mod_eq_of_lt (Finset.mem_range.mp hb)))
  have hsub : (Finset.range m).image f ⊆ Finset.range m := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_range.mpr (Nat.mod_lt _ hm)
  have heq : (Finset.range m).image f = Finset.range m :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj])
  have hzero : 0 ∈ (Finset.range m).image f := by rw [heq]; exact Finset.mem_range.mpr hm
  obtain ⟨j, hj, hj0⟩ := Finset.mem_image.mp hzero
  exact ⟨j, Finset.mem_range.mp hj, Nat.dvd_of_mod_eq_zero hj0⟩

/-- Count weights indexed by the receiving cutoff. Zero is excluded. -/
def D (w : ℕ → ℤ) (x : ℕ) : ℤ := ∑ d ∈ Icc 1 x, w d
def W (w : ℕ → ℤ) (x : ℕ) : ℤ := ∑ d ∈ Icc 1 x, (x/d : ℕ) * w d
def C (w : ℕ → ℤ) (x : ℕ) : ℤ := W w x - D w x

theorem carry_formula (w : ℕ → ℤ) (x : ℕ) :
    C w x = ∑ d ∈ Icc 1 x, ((x/d : ℕ) - (1 : ℤ)) * w d := by
  unfold C W D
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  ring

theorem signed_carry_balance (w : ℕ → ℤ) (x : ℕ) :
    D w x + C w x = W w x := by unfold C; ring

theorem D_filter (w : ℕ → ℤ) {v x : ℕ} (hv : v ≤ x) :
    D w v = ∑ d ∈ Icc 1 x, if d ≤ v then w d else 0 := by
  unfold D
  rw [← Finset.sum_filter]
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

theorem quotient_incidence (w : ℕ → ℤ) (x : ℕ) :
    W w x = ∑ j ∈ Icc 1 x, D w (x/j) := by
  unfold W
  calc
    _ = ∑ d ∈ Icc 1 x, ∑ j ∈ Icc 1 x, if j ≤ x/d then w d else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [← D_filter (fun _ => w d) (Nat.div_le_self x d)]
      simp [D, Nat.card_Icc, nsmul_eq_mul]
    _ = ∑ j ∈ Icc 1 x, ∑ d ∈ Icc 1 x, if d ≤ x/j then w d else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro d hd
      have hd' : 0 < d := by have := (Finset.mem_Icc.mp hd).1; omega
      have hj' : 0 < j := by have := (Finset.mem_Icc.mp hj).1; omega
      by_cases h : j ≤ x/d
      · have h' : d ≤ x/j := (Nat.le_div_iff_mul_le hj').mpr (by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd').mp h)
        simp [h,h']
      · have h' : ¬ d ≤ x/j := fun h' => h ((Nat.le_div_iff_mul_le hd').mpr (by simpa [mul_comm] using (Nat.le_div_iff_mul_le hj').mp h'))
        simp [h,h']
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      exact (D_filter w (Nat.div_le_self x j)).symm

theorem split_one (f : ℕ → ℤ) {x : ℕ} (hx : 0 < x) :
    ∑ j ∈ Icc 1 x, f j = f 1 + ∑ j ∈ Icc 2 x, f j := by
  have he : Icc 1 x = insert 1 (Icc 2 x) := by ext j; simp only [mem_Icc, mem_insert]; omega
  rw [he, Finset.sum_insert (by simp)]

theorem carry_recursion (w : ℕ → ℤ) {x : ℕ} (hx : 0 < x) :
    C w x = ∑ j ∈ Icc 2 x, D w (x/j) := by
  unfold C
  rw [quotient_incidence, split_one _ hx, Nat.div_one]
  ring

theorem carry_closed_recursion (w : ℕ → ℤ) {x : ℕ} (hx : 0 < x) :
    C w x = ∑ j ∈ Icc 2 x, (W w (x/j) - C w (x/j)) := by
  rw [carry_recursion w hx]
  apply Finset.sum_congr rfl
  intro j hj
  unfold C
  ring

/-- The common quotient state space. -/
def V (N : ℕ) : Finset ℕ := (Icc 1 N).image (fun j => N/j)

theorem quotient_compose (N j k : ℕ) : N/j/k = N/(j*k) :=
  Nat.div_div_eq_div_mul N j k

theorem quotient_closed (N v k : ℕ) (hv : v ∈ V N) (hk : 0 < k)
    (h : 0 < v/k) : v/k ∈ V N := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
  have hj' := (Finset.mem_Icc.mp hj).1
  rw [quotient_compose] at h ⊢
  refine Finset.mem_image.mpr ⟨j*k, Finset.mem_Icc.mpr ⟨Nat.mul_pos hj' hk, ?_⟩, rfl⟩
  by_contra hn
  rw [Nat.div_eq_of_lt (by omega : N < j*k)] at h
  omega

theorem quotient_card_bound (N : ℕ) : (V N).card ≤ 2*N.sqrt := by
  let k := N.sqrt
  let s := Icc 1 k
  have hs : V N ⊆ s ∪ s.image (fun j => N/j) := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    have hj' := (Finset.mem_Icc.mp hj).1
    have hjN := (Finset.mem_Icc.mp hj).2
    by_cases h : j ≤ k
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj', h⟩, rfl⟩)
    · apply Finset.mem_union_left
      apply Finset.mem_Icc.mpr
      refine ⟨Nat.div_pos hjN hj', ?_⟩
      by_contra hbig
      have hprod : (k+1)*(k+1) ≤ N := by
        have hh : (k+1)*(k+1) ≤ (N/j)*j := Nat.mul_le_mul (by omega) (by omega)
        exact hh.trans (Nat.div_mul_le_self N j)
      have hlt : N < (k+1)*(k+1) := Nat.lt_succ_sqrt N
      omega
  calc
    _ ≤ (s ∪ s.image (fun j => N/j)).card := Finset.card_le_card hs
    _ ≤ s.card + (s.image (fun j => N/j)).card := Finset.card_union_le _ _
    _ ≤ s.card + s.card := Nat.add_le_add_left Finset.card_image_le _
    _ = _ := by simp [s, k, Nat.card_Icc]; omega

theorem quotient_antichain {N d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (hv : 0 < N/d) (hq : N/d = N/e) (hde : d ∣ e) : d = e := by
  obtain ⟨k, rfl⟩ := hde
  have hk : 0 < k := by
    by_contra hh
    have hz : k = 0 := by omega
    simp [hz] at he
  by_contra hn
  have hk2 : 2 ≤ k := by
    by_contra hh
    have hz : k = 1 := by omega
    simp [hz] at hn
  have ht : (N/d) * (d*k) ≤ N := (Nat.le_div_iff_mul_le he).mp hq.le
  have hu : N < (N/d+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (by omega)
  have hv' : N/d+1 ≤ (N/d)*k := by nlinarith
  have he' := Nat.mul_le_mul_right d hv'
  have hir : (N/d+1)*d ≤ (N/d)*(d*k) := by simpa [mul_assoc, mul_left_comm, mul_comm] using he'
  omega

/-- Exact transport in any signed count with the indicated elementary difference.
    This is a finite telescoping statement, not a bound on its amplitude. -/
theorem transport_telescope (g f : ℕ → ℤ) (q x r : ℕ)
    (h : ∀ v, f v = g v - g (v/q)) :
    ∑ j ∈ range r, f (x/q^j) = g x - g (x/q^r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, h, Nat.div_div_eq_div_mul, pow_succ]
    ring

theorem carry_transport_difference {A A' B B' : ℕ → ℤ} (q x : ℕ)
    (ha : ∀ v, A v = A' v - A' (v/q))
    (hb : ∀ v, B v = B' v - B' (v/q)) :
    A x - B x = (A' x - B' x) - (A' (x/q) - B' (x/q)) := by
  rw [ha, hb]; ring

/-- Lower bound on unmatched labels when many labels share a limited target set. -/
theorem matching_capacity {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s m : Finset α) (t : Finset β) (f : α → β)
    (hm : m ⊆ s) (hf : ∀ a ∈ m, f a ∈ t)
    (hinj : Set.InjOn f (m : Set α)) :
    s.card - t.card ≤ (s \ m).card := by
  have hsub : m.image f ⊆ t := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact hf a ha
  have hcard : m.card ≤ t.card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  rw [Finset.card_sdiff hm]
  omega


/-- Restricted signs of squarefree receiving labels. -/
def restrictedMu (P : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun b => if Nat.Coprime b P then ArithmeticFunction.moebius b else 0, by simp⟩

@[simp] theorem restrictedMu_apply (P b : ℕ) :
    restrictedMu P b = if Nat.Coprime b P then ArithmeticFunction.moebius b else 0 := rfl

theorem restricted_multiplicative (P : ℕ) : (restrictedMu P).IsMultiplicative := by
  constructor
  · simp
  · intro a b hab
    simp only [restrictedMu_apply, Nat.coprime_mul_iff_left,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab]
    by_cases ha : Nat.Coprime a P <;> by_cases hb : Nat.Coprime b P <;> simp [ha,hb]
    rw [if_pos ⟨ha,hb⟩, if_pos hb, if_pos ha]

/-- Every prime distinction of the occurrence is retained. -/
def Smooth (P m : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ m → q ∣ P
noncomputable local instance (P m : ℕ) : Decidable (Smooth P m) := Classical.propDecidable _

theorem smooth_mul (P a b : ℕ) : Smooth P (a*b) ↔ Smooth P a ∧ Smooth P b := by
  constructor
  · intro h
    exact ⟨fun q hq hd => h q hq (dvd_mul_of_dvd_left hd b),
           fun q hq hd => h q hq (dvd_mul_of_dvd_right hd a)⟩
  · rintro ⟨ha,hb⟩ q hq hd
    rcases hq.dvd_mul.mp hd with hd|hd
    · exact ha q hq hd
    · exact hb q hq hd

theorem smooth_prime_power {p n : ℕ} (P : ℕ) (hp : p.Prime) (hn : 0 < n) :
    Smooth P (p^n) ↔ p ∣ P := by
  constructor
  · intro h
    exact h p hp (dvd_pow_self p (by omega))
  · intro h q hq hd
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)
    simpa [hqp] using h

theorem restricted_divisor_prime_power (P p n : ℕ) (hp : p.Prime) (hn : 0 < n) :
    ∑ d ∈ (p^n).divisors, restrictedMu P d = (if p ∣ P then 1 else 0) := by
  rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ']
  simp only [pow_zero, restrictedMu_apply, Nat.coprime_one_left, if_true,
    ArithmeticFunction.moebius_apply_one]
  have hsum : ∑ k ∈ range n, (if Nat.Coprime (p^(k+1)) P then
       ArithmeticFunction.moebius (p^(k+1)) else 0) =
       if p ∣ P then 0 else -1 := by
    simp_rw [Nat.coprime_pow_left_iff (Nat.succ_pos _) p P,
      ArithmeticFunction.moebius_apply_prime_pow hp (Nat.succ_ne_zero _),
      Nat.succ_inj, hp.coprime_iff_not_dvd]
    by_cases h : p ∣ P
    · simp [h]
    · simp [h, hn]
  rw [hsum]
  have hcop : Nat.Coprime 1 P := by simp
  split_ifs <;> norm_num

theorem restricted_divisor_neutral (P m : ℕ) (hm : m ≠ 0) :
    ∑ b ∈ m.divisors, restrictedMu P b =
      (if Smooth P m then 1 else 0) := by
  classical
  let F : ArithmeticFunction ℤ := restrictedMu P * ArithmeticFunction.zeta
  have hf : F.IsMultiplicative :=
    (restricted_multiplicative P).mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have H : ∀ n : ℕ, n ≠ 0 → F n = if Smooth P n then 1 else 0 := by
    intro n
    refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_ n
    · intro p k hp hk _
      change (restrictedMu P * ArithmeticFunction.zeta) (p^k) = _
      rw [ArithmeticFunction.coe_mul_zeta_apply, restricted_divisor_prime_power P p k hp hk]
      simp [smooth_prime_power P hp hk]
    · simp
    · intro _
      have hs : Smooth P 1 := by
        intro q hq hd
        exact False.elim (hq.ne_one (Nat.dvd_one.mp hd))
      simp [hf.map_one, hs]
    · intro a b ha hb hab ha' hb' h
      rw [hf.map_mul_of_coprime hab, ha' (by omega), hb' (by omega)]
      simp only [smooth_mul]
      by_cases h₁ : Smooth P a <;> by_cases h₂ : Smooth P b <;> simp [h₁,h₂]
  rw [← ArithmeticFunction.coe_mul_zeta_apply]
  exact H m hm

/-- Count incidence pairs by their receiving labels rather than their occurrence. -/
theorem divisor_incidence (w : ℕ → ℤ) (x : ℕ) :
    ∑ m ∈ Icc 1 x, ∑ d ∈ m.divisors, w d = W w x := by
  calc
    _ = ∑ m ∈ Icc 1 x, ∑ d ∈ Icc 1 x, if d ∣ m then w d else 0 := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [← Finset.sum_filter]
      congr 1
      ext d
      have hm' := Finset.mem_Icc.mp hm
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro h
        exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 (by omega), (Nat.le_of_dvd (by omega) h.1).trans hm'.2⟩, h.1⟩
      · intro h
        exact ⟨h.2, by omega⟩
    _ = _ := by
      rw [Finset.sum_comm]
      unfold W
      apply Finset.sum_congr rfl
      intro d hd
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have he : Icc 1 x = Ioc 0 x := by ext j; simp only [mem_Icc,mem_Ioc]; omega
      rw [he, Nat.Ioc_filter_dvd_card_eq_div]

noncomputable def smoothCount (P x : ℕ) : ℤ := by
  classical exact ∑ m ∈ Icc 1 x, if Smooth P m then 1 else 0

theorem weighted_smooth_identity (P x : ℕ) :
    W (restrictedMu P) x = smoothCount P x := by
  classical
  rw [← divisor_incidence]
  unfold smoothCount
  apply Finset.sum_congr rfl
  intro m hm
  exact restricted_divisor_neutral P m (by have := (Finset.mem_Icc.mp hm).1; omega)

/-- An actual concentration obstruction. Distinct products of two or more selected
    large primes are above the cutoff. The class is therefore determined by cardinality. -/
def largeClass (N : ℕ) (A : Finset ℕ) : ℕ :=
  if A.card = 0 then N else if A.card = 1 then 1 else 0
def bin (s : Finset ℕ) (N v : ℕ) : ℤ :=
  ∑ A ∈ s.powerset.filter (fun A => largeClass N A = v), sign A

theorem large_class_one (s : Finset ℕ) {N : ℕ} (hN : 1 < N) :
    bin s N 1 = -(s.card : ℤ) := by
  unfold bin
  have he : s.powerset.filter (fun A => largeClass N A = 1) = s.powersetCard 1 := by
    rw [Finset.powersetCard_eq_filter]
    ext A
    by_cases h0 : A.card = 0
    · have hE : A = ∅ := Finset.card_eq_zero.mp h0
      subst A
      simp [largeClass,show N ≠ 1 by omega]
    · have hE : A ≠ ∅ := fun h => h0 (Finset.card_eq_zero.mpr h)
      by_cases h1 : A.card = 1 <;> simp [largeClass,h0,h1,hE]
  rw [he, Finset.powersetCard_one, Finset.sum_map]
  simp [sign]

theorem large_class_N (s : Finset ℕ) {N : ℕ} (hN : 1 < N) :
    bin s N N = 1 := by
  unfold bin
  have he : s.powerset.filter (fun A => largeClass N A = N) = {∅} := by
    ext A
    simp only [mem_filter, largeClass, mem_singleton]
    constructor
    · rintro ⟨hA,h⟩
      split_ifs at h with h0 h1
      · exact Finset.card_eq_zero.mp h0
      · omega
      · omega
    · rintro rfl
      simp
  rw [he]
  simp [sign]

theorem large_class_zero (s : Finset ℕ) {N : ℕ} (hN : 1 < N) (hs : s.Nonempty) :
    bin s N 0 = (s.card : ℤ) - 1 := by
  have hproj := projection_preserves_signed_mass s.powerset (largeClass N) sign
  have hsum : ∑ A ∈ s.powerset, sign A =
      bin s N N + bin s N 1 + bin s N 0 := by
    unfold bin
    simp_rw [Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro A hA
    by_cases h0 : A.card = 0
    · simp [largeClass,h0,show N ≠ 1 by omega,show N ≠ 0 by omega,show 1 ≠ N by omega,show 0 ≠ N by omega]
    · by_cases h1 : A.card = 1 <;> simp [largeClass,h0,h1,show N ≠ 1 by omega,show N ≠ 0 by omega,show 1 ≠ N by omega,show 0 ≠ N by omega]
  rw [cube_neutral hs, large_class_N s hN, large_class_one s hN] at hsum
  linarith

theorem large_prime_product_class {s A : Finset ℕ} {N : ℕ} (hN : 2 ≤ N)
    (hA : A ⊆ s) (hs : ∀ p ∈ s, N/2 < p ∧ p ≤ N) :
    N / (∏ p ∈ A, p) = largeClass N A := by
  classical
  unfold largeClass
  by_cases he : A.card = 0
  · rw [if_pos he, Finset.card_eq_zero.mp he]
    simp
  · rw [if_neg he]
    by_cases h1 : A.card = 1
    · rw [if_pos h1]
      obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
      simp only [Finset.prod_singleton]
      have hh := hs p (hA (by simp))
      exact Nat.div_eq_of_lt_le (by simpa using hh.2)
        (by have := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp hh.1
            omega)
    · rw [if_neg h1]
      have h2 : 2 ≤ A.card := by omega
      obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      have he' : 0 < (A.erase p).card := by rw [Finset.card_erase_of_mem hp]; omega
      obtain ⟨q,hq⟩ := Finset.card_pos.mp he'
      have hq' := Finset.mem_of_mem_erase hq
      have hn : q ≠ p := (Finset.mem_erase.mp hq).1
      have hpq : p*q ∣ ∏ i ∈ A, i := by
        have heq : ∏ i ∈ A, i = p * ∏ i ∈ A.erase p, i :=
          (Finset.mul_prod_erase A (fun i => i) hp).symm
        rw [heq]
        exact Nat.mul_dvd_mul_left p (Finset.dvd_prod_of_mem (fun i => i) hq)
      have hpos : 0 < ∏ i ∈ A, i := Finset.prod_pos fun i hi => by have := (hs i (hA hi)).1; omega
      have hp' := (hs p (hA hp)).1
      have hq'' := (hs q (hA hq')).1
      have hlt : N < p*q := by
        have hlt1 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp hp'
        have hq2 : 2 ≤ q := by omega
        exact hlt1.trans_le (Nat.mul_le_mul_left p hq2)
      exact Nat.div_eq_of_lt (hlt.trans_le (Nat.le_of_dvd hpos hpq))


/-- The Möbius weight differs by the shifted complementary class at a new prime. -/
theorem restricted_difference (P q d : ℕ) (hq : q.Prime) (hc : ¬ q ∣ P) :
    restrictedMu P d = restrictedMu (P*q) d -
      (if q ∣ d then restrictedMu (P*q) (d/q) else 0) := by
  have hqP : Nat.Coprime q P := hq.coprime_iff_not_dvd.mpr hc
  by_cases hd : q ∣ d
  · obtain ⟨b,rfl⟩ := hd
    rw [if_pos (dvd_mul_right q b), Nat.mul_div_cancel_left b hq.pos]
    have hqq : ¬ Nat.Coprime q q := by simp [hq.ne_one]
    have hqb : ¬ Nat.Coprime (q*b) (P*q) := by
      simp [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, hqq]
    simp only [restrictedMu_apply, hqb, if_false, Nat.coprime_mul_iff_left,
      hqP, true_and, Nat.coprime_mul_iff_right, zero_sub]
    by_cases hb : Nat.Coprime b q
    · have h := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hb.symm
      rw [h, ArithmeticFunction.moebius_apply_prime hq]
      by_cases hh : Nat.Coprime b P <;> simp [hh,hb,hqP]
      rw [if_pos ⟨hqP,hh⟩,if_pos ⟨hh,hb⟩]
    · have hdiv : q ∣ b := by
        by_cases h : q ∣ b
        · exact h
        · exact False.elim (hb (hq.coprime_iff_not_dvd.mpr h).symm)
      have hns : ¬ Squarefree (q*b) := by
        intro h
        exact (Nat.squarefree_iff_prime_squarefree.mp h q hq) (Nat.mul_dvd_mul_left q hdiv)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]
      simp [hb]
  · rw [if_neg hd, sub_zero]
    have h : Nat.Coprime d q := (hq.coprime_iff_not_dvd.mpr hd).symm
    simp only [restrictedMu_apply, Nat.coprime_mul_iff_right]
    by_cases hh : Nat.Coprime d P
    · rw [if_pos hh, if_pos ⟨hh,h⟩]
    · rw [if_neg hh, if_neg (fun h' => hh h'.1)]

/-- Reindex a sum on q-multiples by its receiving quotient. -/
theorem shifted_sum (f : ℕ → ℤ) (q x : ℕ) (hq : 0 < q) :
    ∑ d ∈ Icc 1 x, (if q ∣ d then f (d/q) else 0) =
    ∑ b ∈ Icc 1 (x/q), f b := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun b _ => q*b)
  · intro b hb
    obtain ⟨hb1,hb2⟩ := Finset.mem_Icc.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hq hb1,
      by simpa [mul_comm] using (Nat.le_div_iff_mul_le hq).mp hb2⟩,dvd_mul_right q b⟩
  · intro b hb c hc he
    exact Nat.eq_of_mul_eq_mul_left hq he
  · intro d hd
    obtain ⟨hd1,hd2⟩ := Finset.mem_filter.mp hd
    obtain ⟨hpos,hx⟩ := Finset.mem_Icc.mp hd1
    refine ⟨d/q, Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hx⟩, Nat.mul_div_cancel_left' hd2⟩
    exact Nat.div_pos (Nat.le_of_dvd hpos hd2) hq
  · intro b hb
    rw [Nat.mul_div_cancel_left b hq]

theorem D_retain_prime (P q x : ℕ) (hq : q.Prime) (hc : ¬ q ∣ P) :
    D (restrictedMu P) x =
      D (restrictedMu (P*q)) x - D (restrictedMu (P*q)) (x/q) := by
  unfold D
  simp_rw [restricted_difference P q _ hq hc]
  rw [Finset.sum_sub_distrib, shifted_sum _ q x hq.pos]

theorem W_retain_prime (P q x : ℕ) (hq : q.Prime) (hc : ¬ q ∣ P) :
    W (restrictedMu P) x =
      W (restrictedMu (P*q)) x - W (restrictedMu (P*q)) (x/q) := by
  unfold W
  simp_rw [restricted_difference P q _ hq hc, mul_sub]
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [← shifted_sum (fun b => ((x/q/b : ℕ) : ℤ) * restrictedMu (P*q) b) q x hq.pos]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases h : q ∣ d
  · obtain ⟨b,rfl⟩ := h
    rw [if_pos (dvd_mul_right q b), if_pos (dvd_mul_right q b),
      Nat.mul_div_cancel_left b hq.pos, quotient_compose]
  · simp [h]

theorem C_retain_prime (P q x : ℕ) (hq : q.Prime) (hc : ¬ q ∣ P) :
    C (restrictedMu P) x =
      C (restrictedMu (P*q)) x - C (restrictedMu (P*q)) (x/q) := by
  unfold C
  rw [W_retain_prime P q x hq hc, D_retain_prime P q x hq hc]
  ring

theorem carry_prime_power_telescope (P q x r : ℕ) (hq : q.Prime) (hc : ¬ q ∣ P) :
    ∑ j ∈ range r, C (restrictedMu P) (x/q^j) =
      C (restrictedMu (P*q)) x - C (restrictedMu (P*q)) (x/q^r) :=
  transport_telescope _ _ q x r (fun v => C_retain_prime P q v hq hc)

/-- Sharp bound for arbitrary signed linear response on a finite quotient domain;
    the upper estimate holds for every reading, and a sign reading attains it. -/
theorem response_bound (s : Finset ℕ) (K F : ℕ → ℤ)
    (hF : ∀ v ∈ s, |F v| ≤ 1) :
    |∑ v ∈ s, K v * F v| ≤ ∑ v ∈ s, |K v| := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro v hv
  rw [abs_mul]
  simpa using mul_le_mul_of_nonneg_left (hF v hv) (abs_nonneg (K v))

theorem response_attains (s : Finset ℕ) (K : ℕ → ℤ) :
    ∃ F : ℕ → ℤ, (∀ v ∈ s, |F v| ≤ 1) ∧
      (∑ v ∈ s, K v * F v) = ∑ v ∈ s, |K v| := by
  refine ⟨fun v => if 0 ≤ K v then 1 else -1, ?_, ?_⟩
  · intro v hv
    dsimp
    split_ifs <;> norm_num
  · apply Finset.sum_congr rfl
    intro v hv
    dsimp
    split_ifs with h
    · rw [abs_of_nonneg h, mul_one]
    · rw [abs_of_neg (lt_of_not_ge h), mul_neg_one]


/-- Reindex the enclosing incidence count by its product and divisor. -/
theorem product_incidence (F : ℕ → ℕ → ℤ) (N : ℕ) :
    ∑ d ∈ Icc 1 N, ∑ j ∈ Icc 1 (N/d), F d (d*j) =
      ∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, F d m := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_bij (fun a _ => ⟨a.1*a.2,a.1⟩)
  · intro a ha
    obtain ⟨hd,hj⟩ := Finset.mem_sigma.mp ha
    have hd' := Finset.mem_Icc.mp hd
    have hj' := Finset.mem_Icc.mp hj
    have hpos : 0 < a.1*a.2 := Nat.mul_pos hd'.1 hj'.1
    refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hpos,?_⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,Nat.ne_of_gt hpos⟩⟩
    simpa [mul_comm] using (Nat.le_div_iff_mul_le hd'.1).mp hj'.2
  · intro a ha b hb h
    have hd := congrArg (fun z : Sigma (fun _ : ℕ => ℕ) => z.2) h
    have hm := congrArg Sigma.fst h
    change a.1 = b.1 at hd
    change a.1*a.2 = b.1*b.2 at hm
    have hp := (Finset.mem_Icc.mp (Finset.mem_sigma.mp ha).1).1
    have hj : a.2 = b.2 := Nat.eq_of_mul_eq_mul_left hp (by simpa only [← hd] using hm)
    cases a
    cases b
    simp_all
  · intro a ha
    obtain ⟨hm,hd⟩ := Finset.mem_sigma.mp ha
    have hm' := Finset.mem_Icc.mp hm
    have hd' := Nat.mem_divisors.mp hd
    have hpos : 0 < a.2 := Nat.pos_of_dvd_of_pos hd'.1 hm'.1
    refine ⟨⟨a.2,a.1/a.2⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_Icc.mpr ⟨hpos,(Nat.le_of_dvd hm'.1 hd'.1).trans hm'.2⟩,
      Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm'.1 hd'.1) hpos,
        Nat.div_le_div_right hm'.2⟩⟩, ?_⟩
    cases a with
    | mk m d =>
      change (⟨d*(m/d),d⟩ : Sigma (fun _ : ℕ => ℕ)) = ⟨m,d⟩
      rw [Nat.mul_div_cancel_left' hd'.1]
  · intro a ha
    rfl

/-- Exact inverse of the quotient forcing recursion, stated at a single positive cutoff. -/
theorem quotient_inverse (F G : ℕ → ℤ) (N : ℕ) (hN : 0 < N)
    (h : ∀ v, F v = ∑ j ∈ Icc 1 v, G (v/j)) :
    ∑ d ∈ Icc 1 N, ArithmeticFunction.moebius d * F (N/d) = G N := by
  simp_rw [h, Finset.mul_sum, quotient_compose]
  rw [product_incidence (fun d m => ArithmeticFunction.moebius d * G (N/m)) N]
  simp_rw [← Finset.sum_mul]
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨by decide,hN⟩)]
  · simp
  · intro m hm hne
    rw [moebius_divisor_neutral m hne, zero_mul]


/-- Pairing one of each sign leaves precisely their absolute difference. -/
theorem min_unmatched (plus minus : ℕ) :
    plus + minus - 2 * min plus minus = (plus-minus) + (minus-plus) := by omega

/-- Group the exact inverse by the quotient receiving classification. -/
theorem quotient_inverse_grouped (F : ℕ → ℤ) (N : ℕ) :
    ∑ d ∈ Icc 1 N, ArithmeticFunction.moebius d * F (N/d) =
    ∑ v ∈ V N,
      (∑ d ∈ (Icc 1 N).filter (fun d => N/d = v), ArithmeticFunction.moebius d) * F v := by
  unfold V
  rw [← projection_preserves_signed_mass (Icc 1 N) (fun d => N/d)
    (fun d => ArithmeticFunction.moebius d * F (N/d))]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  rw [(Finset.mem_filter.mp hd).2]

end R2D205
