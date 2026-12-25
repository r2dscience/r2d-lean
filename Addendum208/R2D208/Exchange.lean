import R2D208.Scaling

/-!
# Redistribution and the exchanged-endpoint clock test

The conclusion of Addendum 198's redistribution_real is proved here by a
finite integer floor estimate. The clock's rate domain is the positive axis.
A shift by one lets us compare differences without assuming a zero-rate clock.
-/
namespace R2D208.Exchange
noncomputable section
open scoped Real
open R2D208.Scaling
set_option autoImplicit false

def AdditiveOnPositive (E : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 < x → 0 < y → E (x+y) = E x + E y

theorem nonnegative_add {E : ℝ → ℝ} (h0 : E 0 = 0) (ha : AdditiveOnPositive E)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : E (x+y) = E x + E y := by
  rcases hx.eq_or_lt with h|h
  · simp [← h, h0]
  rcases hy.eq_or_lt with h'|h'
  · simp [← h', h0]
  exact ha x y h h'

theorem multiple {E : ℝ → ℝ} (h0 : E 0 = 0) (ha : AdditiveOnPositive E)
    (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : E (n*x) = n*E x := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,nonnegative_add h0 ha (by positivity) hx,ih]
    ring

theorem monotone {E : ℝ → ℝ} (h0 : E 0 = 0) (ha : AdditiveOnPositive E)
    (hp : ∀ t : ℝ, 0 < t → 0 ≤ E t) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    E x ≤ E y := by
  rcases h.eq_or_lt with eq|lt
  · exact eq ▸ le_rfl
  have he := nonnegative_add h0 ha hx (sub_nonneg.mpr h)
  rw [add_sub_cancel] at he
  linarith [hp (y-x) (by linarith)]

/-- The calibration discrepancy amplified by any natural n fits in one unit. -/
theorem floor_bound {E : ℝ → ℝ} (h0 : E 0 = 0) (ha : AdditiveOnPositive E)
    (hp : ∀ t : ℝ, 0 < t → 0 ≤ E t) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    n * |E x - x * E 1| ≤ E 1 := by
  let k := ⌊(n:ℝ)*x⌋₊
  have hl : (k:ℝ) ≤ n*x := Nat.floor_le (by positivity)
  have hu : (n:ℝ)*x < k+1 := Nat.lt_floor_add_one _
  have el := monotone h0 ha hp (Nat.cast_nonneg k) hl
  have eu := monotone h0 ha hp (show 0 ≤ (n:ℝ)*x by positivity) hu.le
  have hk : E (k:ℝ) = k*E 1 := by simpa using multiple h0 ha k (by norm_num : (0:ℝ) ≤ 1)
  rw [hk, multiple h0 ha n hx] at el
  rw [nonnegative_add h0 ha (Nat.cast_nonneg k) (by norm_num), hk, multiple h0 ha n hx] at eu
  have hc := hp 1 (by norm_num)
  rw [← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n), ← abs_mul, abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_right hu.le hc]
  · linarith [mul_le_mul_of_nonneg_right hl hc]

theorem linear {E : ℝ → ℝ} (h0 : E 0 = 0) (ha : AdditiveOnPositive E)
    (hp : ∀ t : ℝ, 0 < t → 0 ≤ E t) {x : ℝ} (hx : 0 ≤ x) :
    E x = x * E 1 := by
  by_contra ne
  have h := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n,hn⟩ := exists_nat_gt (E 1 / |E x - x * E 1|)
  exact (not_lt_of_ge (floor_bound h0 ha hp n hx)) ((div_lt_iff₀ h).mp hn)

/-- All redistributions force a common fraction without a limit at infinity. -/
theorem redistribution {f : ℝ → ℝ} (hf : ∀ x : ℝ, 0 < x → 0 ≤ f x) :
    AdditiveOnPositive (support f) ↔ ∀ x : ℝ, 0 < x → f x = f 1 := by
  constructor
  · intro h x hx
    have hp : ∀ s : ℝ, 0 < s → 0 ≤ support f s :=
      fun s hs => mul_nonneg (by positivity) (hf s hs)
    have he := linear (by simp [support] : support f 0 = 0) h hp hx.le
    unfold support at he
    exact mul_left_cancel₀ (by positivity : 4*π*x ≠ 0)
      (show 4*π*x*f x = 4*π*x*f 1 by rw [he]; ring)
  · intro h x y hx hy
    unfold support
    rw [h x hx, h y hy, h (x+y) (by positivity)]
    ring

def Mixture (F : ℝ → ℝ) (M : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 < x → 0 < y → 0 < M x y ∧ F (M x y) = (F x + F y)/2

def Pass (M : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 < x → 0 < y → M x y + M y x = x+y

def AffineClock (F : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ ∀ x : ℝ, 0 < x → F x = a*x + b

variable {F : ℝ → ℝ} {M : ℝ → ℝ → ℝ}

theorem symmetric (hF : StrictMonoOn F (Set.Ioi 0)) (hM : Mixture F M)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : M y x = M x y := by
  apply hF.injOn (hM y x hy hx).1 (hM x y hx hy).1
  rw [(hM y x hy hx).2, (hM x y hx hy).2, add_comm (F y)]

theorem half_sum (hF : StrictMonoOn F (Set.Ioi 0)) (hM : Mixture F M) (h : Pass M)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : M x y = (x+y)/2 := by
  linarith [symmetric hF hM hx hy, h x y hx hy]

theorem rate_sum (hF : StrictMonoOn F (Set.Ioi 0)) (hM : Mixture F M) (h : Pass M)
    {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (hs : x+y = u+v) : F x + F y = F u + F v := by
  have a := (hM x y hx hy).2
  have b := (hM u v hu hv).2
  rw [half_sum hF hM h hx hy, hs] at a
  rw [half_sum hF hM h hu hv] at b
  linarith

theorem exchange_iff (hF : StrictMonoOn F (Set.Ioi 0)) (hM : Mixture F M) :
    Pass M ↔ AffineClock F := by
  constructor
  · intro h
    let g := fun t => F (1+t) - F 1
    have h0 : g 0 = 0 := by simp [g]
    have ha : AdditiveOnPositive g := by
      intro x y hx hy
      have he := rate_sum hF hM h (x:=1+x) (y:=1+y) (u:=1) (v:=1+(x+y))
        (by positivity) (by positivity) (by norm_num) (by positivity) (by ring)
      unfold g
      linarith
    have hp (t : ℝ) (ht : 0 < t) : 0 < g t :=
      sub_pos.mpr (hF (show (0:ℝ)<1 by norm_num) (show 0 < 1+t by positivity) (by linarith))
    refine ⟨g 1,F 1-g 1,hp 1 (by norm_num),?_⟩
    intro x hx
    have he := rate_sum hF hM h (x:=x) (y:=1+1) (u:=1+x) (v:=1)
      hx (by norm_num) (by positivity) (by norm_num) (by ring)
    have hg := linear h0 ha (fun t ht => (hp t ht).le) hx.le
    unfold g at hg ⊢
    linarith
  · rintro ⟨a,b,ha,h⟩ x y hx hy
    have hxy := (hM x y hx hy).2
    have hyx := (hM y x hy hx).2
    rw [h _ (hM x y hx hy).1, h x hx, h y hy] at hxy
    rw [h _ (hM y x hy hx).1, h y hy, h x hx] at hyx
    apply mul_left_cancel₀ ha.ne'
    linarith

def quadratic (x : ℝ) := x^2
def rms (x y : ℝ) := √((x^2+y^2)/2)

theorem quadratic_increasing : StrictMonoOn quadratic (Set.Ioi 0) := by
  intro x hx y _ h
  exact pow_lt_pow_left₀ h (show 0 ≤ x from (show 0 < x from hx).le) (by decide : 2 ≠ 0)

theorem quadratic_mixture : Mixture quadratic rms := by
  intro x y hx hy
  unfold quadratic rms
  exact ⟨by positivity, Real.sq_sqrt (by positivity)⟩

/-- Every unequal pair overcounts the combined ticks under quadratic calibration. -/
theorem quadratic_excess {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    x+y < rms x y + rms y x := by
  rw [symmetric quadratic_increasing quadratic_mixture hx hy]
  have hm := quadratic_mixture x y hx hy
  have hh := hm.2
  unfold quadratic at hh
  have hg := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  by_contra! hu
  have hle := mul_self_le_mul_self (add_pos hm.1 hm.1).le hu
  nlinarith only [hle, hg, hh]

theorem quadratic_fails : ¬ Pass rms := by
  intro h
  have hx : (0:ℝ)<1/5 := by norm_num
  have hy : (0:ℝ)<2/5 := by norm_num
  exact (quadratic_excess hx hy (by norm_num)).ne (h _ _ hx hy).symm

theorem arithmetic_passes : Pass (fun x y => (x+y)/2) := by
  intro x y _ _
  ring

end
end R2D208.Exchange
