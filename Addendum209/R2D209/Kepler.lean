import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import R2D209.Marks
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Sampling the receiving measure and reusing a mark -/
namespace R2D209.Kepler
noncomputable section
open Real R2D209.Marks
set_option autoImplicit false

def weight (a e : ℝ) (m : T) : ℝ := a * (1-e*m.cos)
def samples (a e : ℝ) (m : T) := (weight a e m, weight a e (m+quarter))
def gap (a e : ℝ) (m t : T) : ℝ :=
  (weight a e m - weight a e (m+half))^2 +
  (weight a e (m+t) - weight a e (m+t+half))^2

variable {a e : ℝ}

theorem opening : samples 10 (3/5) 0 = (4,10) ∧ samples 10 (3/5) half = (16,10) := by
  norm_num [samples,weight,half,quarter,Angle.cos_add_pi_div_two,Angle.cos_coe_pi,
    Angle.sin_coe_pi,Angle.cos_zero,Angle.sin_zero,Real.cos_pi_div_two]

theorem four_total (a e : ℝ) (m : T) :
    weight a e m + weight a e (m+quarter) + weight a e (m+half) +
      weight a e (m+half+quarter) = 4*a := by
  simp only [weight,quarter,half,Angle.cos_add_pi_div_two,Angle.cos_add_pi,Angle.sin_add_pi]
  ring

theorem area (a e j : ℝ) (m : T) :
    (a*(m.cos-e))*(a*j*m.cos) - (a*j*m.sin)*(-a*m.sin) =
      a*j*weight a e m := by
  unfold weight
  linear_combination a^2*j * (Angle.cos_sq_add_sin_sq m)

theorem radius (a e j : ℝ) (m : T) (h : e^2+j^2 = 1) :
    (a*(m.cos-e))^2 + (a*j*m.sin)^2 = weight a e m ^ 2 := by
  unfold weight
  linear_combination a^2*m.sin^2*h + a^2*(1-e^2)*(Angle.cos_sq_add_sin_sq m)

theorem separation (a e : ℝ) (m t : T) :
    gap a e m t = 4*a^2*e^2 * (1 + t.cos * (m+m+t).cos) := by
  unfold gap weight half
  rw [Angle.cos_add_pi,Angle.cos_add_pi,Angle.cos_add m t,Angle.cos_add (m+m) t,
    Angle.cos_add m m, Angle.sin_add]
  linear_combination 4*a^2*e^2*((Angle.cos_sq_add_sin_sq m) +
    m.sin^2*(Angle.cos_sq_add_sin_sq t))

theorem quarter_gap (a e : ℝ) (m : T) :
    gap a e m quarter = 4*a^2*e^2 := by
  rw [separation,quarter, Angle.cos_coe, Real.cos_pi_div_two,zero_mul,add_zero,mul_one]

theorem gap_lower (a e : ℝ) (m t : T) :
    4*a^2*e^2 * (1 - |t.cos|) ≤ gap a e m t := by
  rw [separation]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h (x : T) : |x.cos| ≤ 1 := by
    simpa only [← Angle.cos_coe,Angle.coe_toReal] using Real.abs_cos_le_one x.toReal
  have k := mul_le_mul_of_nonneg_left (h (m+m+t)) (abs_nonneg t.cos)
  rw [← abs_mul, mul_one] at k
  linarith [neg_le_abs (t.cos*(m+m+t).cos)]

theorem attained (a e : ℝ) (t : T) :
    ∃ m, gap a e m t = 4*a^2*e^2 * (1 - |t.cos|) := by
  rcases le_total 0 t.cos with h|h
  · obtain ⟨m,hm⟩ := root (half-t)
    refine ⟨m, ?_⟩
    rw [separation,hm, sub_add_cancel,half, Angle.cos_coe_pi,abs_of_nonneg h]
    ring
  · obtain ⟨m,hm⟩ := root (-t)
    refine ⟨m, ?_⟩
    rw [separation,hm,neg_add_cancel,Angle.cos_zero,abs_of_nonpos h]
    ring

theorem optimal (ha : 0 < a) (he : 0 < e) (t : T) :
    (∀ m, 4*a^2*e^2 ≤ gap a e m t) ↔ t = quarter ∨ t = -quarter := by
  have hz : t.cos = 0 ↔ t = quarter ∨ t = -quarter := by
    rw [Angle.cos_eq_zero_iff, quarter, neg_div, Angle.coe_neg]
  rw [← hz]
  constructor
  · intro h
    obtain ⟨m,hm⟩ := attained a e t
    have k := h m
    rw [hm] at k
    have hn : 0 < 4*a^2*e^2 := by positivity
    have l := le_of_mul_le_mul_left
      (show 4*a^2*e^2*1 ≤ 4*a^2*e^2*(1-|t.cos|) by simpa using k) hn
    exact abs_eq_zero.mp (by linarith [abs_nonneg t.cos])
  · intro h m
    rw [separation,h,zero_mul,add_zero,mul_one]

theorem separate (ha : 0 < a) (he : 0 < e) (m : T) :
    samples a e (m+half) ≠ samples a e m := by
  intro h
  have hg := quarter_gap a e m
  have hf : weight a e (m+half) = weight a e m := congrArg Prod.fst h
  have hs : weight a e (m+half+quarter) = weight a e (m+quarter) := congrArg Prod.snd h
  rw [show m+half+quarter=m+quarter+half by abel] at hs
  rw [gap,hf,hs,sub_self,sub_self] at hg
  have hp : 0 < 4*a^2*e^2 := by positivity
  linarith

theorem joint (ha : 0 < a) (he : 0 < e) (p q : Pair) :
    (report q = report p ∧ samples a e (read q).1 = samples a e (read p).1) ↔
    read q = read p := by
  rw [report_iff]
  constructor
  · rintro ⟨h|h,k⟩
    · exact h
    · rw [h] at k
      exact (separate ha he _ k).elim
  · intro h
    exact ⟨Or.inl h,by rw [h]⟩

theorem equal_min (ha : 0 < a) (he : 0 < e) (m : T) :
    weight a e m = weight a e 0 ↔ m = 0 := by
  simp only [weight, mul_right_inj' ha.ne',sub_right_inj,mul_right_inj' he.ne',
    Angle.cos_eq_iff_eq_or_eq_neg, neg_zero, or_self]

theorem crossed (ha : 0 < a) (he : 0 < e) (u v : T) :
    samples a e ((u+half)+v) ≠ samples a e (u+v) ∧
    samples a e ((u+half)+(v+half)) = samples a e (u+v) := by
  rw [add_add_add_comm u half v half, twice,add_zero,show u+half+v=u+v+half by abel]
  exact ⟨separate ha he _,rfl⟩

/-- A partner can always move a proposed mark to the unique zero-position
reading. This version works for a finite clock as well as the full circle. -/
theorem partner_iff {M X Y Z : Type*} [AddCommGroup M]
    (L : M → Z) (hL : ∀ u, L u = L 0 ↔ u = 0) (f : M → X) (g : M → Y) :
    (∃ G : X → Y → Z, ∀ u v, L (u+v) = G (f u) (g v)) ↔
      Function.Injective f ∧ Function.Injective g := by
  constructor
  · rintro ⟨G,rule⟩
    constructor
    · intro u w eq
      have h := rule u (-w)
      rw [eq,← rule,add_neg_cancel] at h
      exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact (hL _).mp h)
    · intro v w eq
      have h := rule (-w) v
      rw [eq,← rule,neg_add_cancel] at h
      exact sub_eq_zero.mp (by rw [sub_eq_add_neg,add_comm]; exact (hL _).mp h)
  · rintro ⟨hf,hg⟩
    refine ⟨fun x y => L (Function.invFun f x + Function.invFun g y),?_⟩
    intro u v
    change L (u+v) = L (Function.invFun f (f u) + Function.invFun g (g v))
    rw [Function.leftInverse_invFun hf u, Function.leftInverse_invFun hg v]

theorem separate_iff {X Y : Type*} (ha : 0 < a) (he : 0 < e)
    (f : T → X) (g : T → Y) :
    (∃ G : X → Y → ℝ, ∀ u v, weight a e (u+v) = G (f u) (g v)) ↔
    Function.Injective f ∧ Function.Injective g :=
  partner_iff _ (equal_min ha he) f g

theorem independent {X Y : Type*} (ha : 0 < a) (he : 0 < e)
    (f : T → X) (g : T → Y) (G : X → Y → ℝ)
    (rule : ∀ u v, weight a e (u+v) = G (f u) (g v)) :
    Function.Injective f ∧ Function.Injective g :=
  (separate_iff ha he f g).mp ⟨G,rule⟩

theorem finite_partners {X Y Z : Type*} (K : ℕ) [NeZero K]
    (L : ZMod (2*K) → Z) (hL : ∀ u, L u = L 0 ↔ u = 0)
    (f : ZMod (2*K) → X) (g : ZMod (2*K) → Y)
    (G : X → Y → Z) (rule : ∀ u v, L (u+v) = G (f u) (g v)) :
    Nat.card (Set.range f) = 2*K ∧ Nat.card (Set.range g) = 2*K := by
  obtain ⟨hf,hg⟩ := (partner_iff L hL f g).mp ⟨G,rule⟩
  rw [← Nat.card_congr (Equiv.ofInjective f hf),← Nat.card_congr (Equiv.ofInjective g hg),
    Nat.card_eq_fintype_card,ZMod.card]
  exact ⟨rfl,rfl⟩

/-- The four possible input signs give precisely two distinct crossed sample pairs. -/
theorem crossed_count (ha : 0 < a) (he : 0 < e) (u v : T) :
    ({samples a e (u+v), samples a e ((u+half)+v), samples a e (u+(v+half)),
      samples a e ((u+half)+(v+half))} : Finset (ℝ × ℝ)).card = 2 := by
  obtain ⟨hne,heq⟩ := crossed ha he u v
  rw [heq,show u+(v+half)=u+half+v by abel]
  simp only [Finset.insert_idem,Finset.insert_comm (samples a e (u+v))
    (samples a e (u+half+v)),Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
  exact Finset.card_pair hne

end
end R2D209.Kepler
