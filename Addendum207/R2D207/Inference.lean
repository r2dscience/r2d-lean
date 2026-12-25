import R2D207.Regions
import R2D207.Observation
import R2D207.Triangles

/-! # Optimal inference of the area spread from a retained comparison -/
namespace R2D207.Inference
open R2D207.Catalogs R2D207.States R2D207.Regions R2D207.Observation R2D207.Triangles
set_option autoImplicit false
noncomputable section

def sigmaPossible (s : ℝ) :=
  ∃ w, uniform w ∧ Real.sqrt (variance w) = s

theorem sigma_bounds {w : Triple → ℝ} (h : uniform w) :
    15/16 ≤ Real.sqrt (variance w) ∧ Real.sqrt (variance w) ≤ 21/16 := by
  obtain ⟨hl,hu⟩ := contrast_bounds h
  rw [variance_of_uniform h,Real.sqrt_le_iff,
    Real.le_sqrt (by norm_num) (by linarith)]
  exact ⟨by linarith,by norm_num,by linarith⟩

theorem sigma_minimax (g d : ℝ) :
    Safe sigmaPossible g d ↔ 3/16 + |g - 9/8| ≤ d := by
  have low : sigmaPossible (15/16) := by
    refine ⟨cells 1,uniform_cells (by norm_num) (by norm_num),?_⟩
    rw [variance_cells,show (333-108*(1:ℝ))/256 = (15/16:ℝ)^2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have high : sigmaPossible (21/16) := by
    refine ⟨cells (-1),uniform_cells (by norm_num) (by norm_num),?_⟩
    rw [variance_cells,show (333-108*(-1:ℝ))/256 = (21/16:ℝ)^2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have bound : ∀ s, sigmaPossible s → 15/16 ≤ s ∧ s ≤ 21/16 := by
    rintro s ⟨w,h,rfl⟩
    exact sigma_bounds h
  rw [best_iff low high bound,show ((21:ℝ)/16 - 15/16)/2 = 3/16 by norm_num,
    show ((21:ℝ)/16 + 15/16)/2 = 9/8 by norm_num]

def code (x : Triple) : Word 3 :=
  (if x.1 then {0} else ∅) ∪ (if x.2.1 then {1} else ∅) ∪
  (if x.2.2 then {2} else ∅)

theorem code_bijective : Function.Bijective code := by
  apply (Fintype.bijective_iff_injective_and_card code).mpr
  constructor
  · exact (show ∀ a b : Triple, code a = code b → a = b by decide)
  · rw [word_card]
    decide

theorem encoded_parity (x : Triple) :
    parity (code x) = if odd x then -1 else 1 := by
  have h : (code x).card = (if x.1 then 1 else 0) + (if x.2.1 then 1 else 0)
      + (if x.2.2 then 1 else 0) := by
    rcases x with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> decide
  rw [parity,h]
  rcases x with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> norm_num [odd]

def observed (K : Kernel 3) (x : Triple) := diag K (code x)
def V (K : Kernel 3) := variance (observed K)

theorem observed_eq {K : Kernel 3} (h : Flat K) :
    observed K = cells (parMean K) := by
  funext x
  rw [observed,flat_diag (by decide) h, law, encoded_parity,cells,table]
  cases odd x <;> norm_num [mass]
  ring

theorem variance_in_state {K : Kernel 3} (h : Flat K) :
    V K = (333-108*parMean K)/256 := by
  rw [V,observed_eq h,variance_cells]

def Possible (f v : ℝ) :=
  ∃ K : Kernel 3, State K ∧ Flat K ∧ V K = v ∧ flipMean K = f

theorem area_region (f v : ℝ) :
    Possible f v ↔ ((333-256*v)/108)^2 + f^2 ≤ 1 := by
  rw [← odd_iff (n:=3) (by decide) (by norm_num)]
  constructor
  · rintro ⟨K,h,hf,rfl,rfl⟩
    refine ⟨K,h,hf,?_,rfl⟩
    rw [variance_in_state hf]
    ring
  · rintro ⟨K,h,hf,hp,rfl⟩
    refine ⟨K,h,hf,?_,rfl⟩
    rw [variance_in_state hf,hp]
    ring


def center : ℝ := 333/256
def widthAt (f : ℝ) := (27/64) * Real.sqrt (1-f^2)

theorem exact_interval {f : ℝ} (hf : f^2 ≤ 1) (v : ℝ) :
    Possible f v ↔ center - widthAt f ≤ v ∧ v ≤ center + widthAt f := by
  have e : ((333-256*v)/108)^2 + f^2 ≤ 1 ↔
      |(333-256*v)/108| ≤ Real.sqrt (1-f^2) := by
    rw [Real.le_sqrt (abs_nonneg _) (sub_nonneg.mpr hf),sq_abs]
    constructor <;> intro h <;> linarith
  rw [area_region,e,abs_le]
  unfold center widthAt
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

/-- The radius bound includes every real-valued estimate and is attained. -/
theorem conditional_minimax {f : ℝ} (hf : f^2 ≤ 1) (g d : ℝ) :
    Safe (Possible f) g d ↔ widthAt f + |g-center| ≤ d := by
  have hw : 0 ≤ widthAt f := by unfold widthAt; positivity
  have hl := (exact_interval hf _).mpr
    (show center - widthAt f ≤ center - widthAt f ∧
      center - widthAt f ≤ center + widthAt f from ⟨le_rfl,by linarith⟩)
  have hu := (exact_interval hf _).mpr
    (show center - widthAt f ≤ center + widthAt f ∧
      center + widthAt f ≤ center + widthAt f from ⟨by linarith, le_rfl⟩)
  rw [best_iff hl hu (fun z => (exact_interval hf z).mp),
      show (center + widthAt f - (center - widthAt f))/2 = widthAt f by ring,
      show (center + widthAt f + (center - widthAt f))/2 = center by ring]

theorem certain_variance (v : ℝ) : Possible 1 v ↔ v = center := by
  rw [exact_interval (by norm_num : (1:ℝ)^2 ≤ 1)]
  simp only [widthAt,one_pow,sub_self, Real.sqrt_zero,mul_zero,sub_zero,add_zero]
  exact ⟨fun h => h.2.antisymm h.1,fun e => by rw [e]; exact ⟨le_rfl,le_rfl⟩⟩

theorem full_radius : widthAt 0 = 27/64 := by norm_num [widthAt]

end
end R2D207.Inference
