import R2D247.Reciprocity
import R2D247.PrimeFlip
import R2D247.Samples
import R2D247.TwoReadings

/-! Connections between the classification theorem, the arithmetic inputs and the examples. -/

namespace R2D247

/-- Any finite state that predicts every additive continuation has at least
the distinctions made by reduction modulo the least period. -/
theorem state_refines_residue {A X : Type} {F : Nat → A} {M : Nat}
    (h : LeastPeriod F M) (state : Nat → X) (advance : X → X) (report : X → A)
    (step : ∀ n, 0 < n → state (n+1) = advance (state n))
    (out : ∀ n, 0 < n → report (state n) = F n) {i j : Nat} (hi : 0 < i) (hj : 0 < j)
    (he : state i = state j) : i % M = j % M := by
  have eq : ∀ t, state (i+t) = state (j+t) := by
    intro t
    induction t with
    | zero => exact he
    | succ t ih =>
      rw [← Nat.add_assoc, ← Nat.add_assoc, step _ (by omega), step _ (by omega), ih]
  apply (h.profile_iff hi hj).mp
  funext t
  unfold profile
  rw [← out _ (by omega), ← out (j+t) (by omega), eq]

theorem finite_states_give_finite_profiles {A X : Type} {F : Nat → A}
    (state : Nat → X) (advance : X → X) (report : X → A)
    (step : ∀ n, 0 < n → state (n+1) = advance (state n))
    (out : ∀ n, 0 < n → report (state n) = F n)
    (cover : ∃ xs : List X, ∀ n, 0 < n → state n ∈ xs) :
    FiniteProfiles F := by
  obtain ⟨xs, hx⟩ := cover
  let path (x : X) (t : Nat) := Nat.rec (motive := fun _ => X) x (fun _ z => advance z) t
  have run (n : Nat) (hn : 0 < n) (t : Nat) : path (state n) t = state (n+t) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      change advance (path (state n) t) = state (n+t+1)
      rw [ih, step _ (by omega)]
  refine ⟨xs.map (fun x t => report (path x t)), ?_⟩
  intro n hn
  refine List.mem_map.mpr ⟨state n, hx n hn, ?_⟩
  funext t
  change report (path (state n) t) = F (n+t)
  rw [run n hn, out _ (by omega)]

/-- Continuations themselves supply the states of a deterministic unit advance. -/
theorem profiles_are_states {A : Type} {F : Nat → A} (h : FiniteProfiles F) :
    ∃ (state : Nat → (Nat → A)) (advance : (Nat → A) → (Nat → A))
      (report : (Nat → A) → A) (xs : List (Nat → A)),
      (∀ n, 0 < n → state n ∈ xs) ∧ (∀ n, 0 < n → state (n+1) = advance (state n)) ∧
      (∀ n, 0 < n → report (state n) = F n) := by
  obtain ⟨xs, cover⟩ := h
  refine ⟨profile F, fun r t => r (1+t), fun r => r 0, xs, cover, ?_, fun _ _ => rfl⟩
  intro n _
  funext t
  exact congrArg F (Nat.add_assoc n 1 t)

theorem finite_to_power_matching {A X Γ : Type} [Zero A] [OfNat A 1] [Mul A] [Mul Γ]
    {F : Nat → A} (s : Scalar F) (c : Continues F) (h : FiniteProfiles F) :
    ∃ M, LeastPeriod F M ∧ Realized F M ∧
      ∀ P : TwoReadings.Powers Γ X M, ∃ ρ : Γ → A,
        (∀ g k, ρ (g*k) = ρ g * ρ k) ∧
        (∀ g p, 0 < p → P.act g (P.root 1) = P.root p → ρ g = F p) := by
  obtain ⟨M, hp⟩ := s.least c h
  exact ⟨M, hp, s.to_table hp, fun P => TwoReadings.cyclotomic_match P F
    (fun _ _ hi hj e => hp.1.congruent hi hj e) (fun _ _ hi hj => s.mul hi hj)⟩

/-- The sole normalized scalar example that vanishes after its first entry. -/
def isolated (n : Nat) : Int := if n = 1 then 1 else 0

theorem isolated_scalar : Scalar isolated := by
  refine ⟨rfl, by decide, ?_, Int.mul_zero, fun h e => Int.eq_of_mul_eq_mul_left h e⟩
  intro a b ha hb
  have le := Nat.le_mul_of_pos_left b ha
  have le' := Nat.le_mul_of_pos_right a hb
  unfold isolated
  split
  · rw [show a = 1 by omega, show b = 1 by omega]
    decide
  · by_cases h : a = 1
    · subst a
      simp_all
    · rw [if_neg h, Int.zero_mul]

theorem isolated_exception :
    FiniteProfiles isolated ∧ ¬ Continues isolated ∧ ¬ ∃ M, Realized isolated M := by
  refine ⟨⟨[profile isolated 1, fun _ => 0], ?_⟩, ?_, ?_⟩
  · intro n hn
    by_cases he : n = 1
    · simp [he]
    · have e : profile isolated n = (fun _ => 0) := by
        funext t
        exact if_neg (show n+t ≠ 1 by omega)
      simp [e]
  · rintro ⟨b, hb, he⟩
    exact he (if_neg (by omega))
  · rintro ⟨M, h⟩
    have hm := h.period.1
    have e := h.period.2 1 (by decide)
    unfold isolated at e
    rw [if_neg (by omega), if_pos rfl] at e
    contradiction

namespace PrimeFlip

/-- Two starts agree under all further multiplications exactly when their signs agree. -/
theorem product_profiles_iff {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    (∀ k, 0 < k → sign (m*k) = sign (n*k)) ↔ sign m = sign n := by
  constructor
  · intro h
    simpa using h 1 (by decide)
  · intro he k hk
    rw [sign_mul hm hk, sign_mul hn hk, he]

/-- Every pair of distinct starts is distinguished by some additive continuation. -/
theorem additive_profiles_iff (m n : Nat) : profile sign m = profile sign n ↔ m = n := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy m n with hlt | heq | hgt
    · exact False.elim (sign_no_tail (show 0 < n-m by omega) (from_equal_profiles hlt h))
    · exact heq
    · exact False.elim (sign_no_tail (show 0 < m-n by omega) (from_equal_profiles hgt h.symm))
  · intro e
    rw [e]

theorem infinitely_many_additive_profiles : ¬ FiniteProfiles sign := by
  intro h
  obtain ⟨_, _, _, hd, p⟩ := finite_implies_eventual h
  exact sign_no_tail hd p

theorem masked_scalar (B : Nat) : Scalar (masked B) :=
  ⟨masked_one B, by decide, fun hm hn => masked_mul B hm hn, Int.mul_zero,
    fun h e => Int.eq_of_mul_eq_mul_left h e⟩

theorem masked_continues {B : Nat} (hB : 0 < B) : Continues (masked B) := by
  refine ⟨1+B, by omega, fun hz => (masked_zero_iff B _).mp hz ?_⟩
  rw [Nat.gcd_add_self_left, Nat.gcd_one_left]

theorem masked_infinite (hpr : PrimesOneMod) {B : Nat} (hB : 0 < B) :
    ¬ FiniteProfiles (masked B) := by
  intro hf
  obtain ⟨_, h⟩ := (masked_scalar B).least (masked_continues hB) hf
  exact masked_no_period hpr hB h.1.1 h.1.2

theorem no_global_match (hpr : PrimesOneMod) {B : Nat} (hB : 0 < B)
    {M : Nat} {F : Nat → Int} (r : Realized F M) :
    ∃ p, Prime p ∧ Nat.gcd p B = 1 ∧ F p ≠ sign p := by
  obtain ⟨p, k, hp, he, hg, _⟩ := masked_witness hpr hB r.period.1
  have h1 : F 1 = 1 := by
    obtain ⟨C, h⟩ := r
    exact (h 1 Nat.zero_lt_one).symm.trans C.one
  refine ⟨p, hp, hg, ?_⟩
  rw [sign_prime hp, he, r.period.2.multiples Nat.zero_lt_one, h1]
  decide

end PrimeFlip

end R2D247
