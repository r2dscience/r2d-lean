import R2D207.Catalogs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Sqrt

/-! # Real symmetric states for the two joint readings

The matrix is an entry function. Positivity is tested on all real vectors.
Taking real parts of a complex density matrix preserves these two means.
-/
namespace R2D207.States
open R2D207.Catalogs Finset
set_option autoImplicit false
noncomputable section
variable {n : ℕ}
abbrev Kernel (n : ℕ) := Word n → Word n → ℝ

def diag (K : Kernel n) (x : Word n) := K x x
def flipMean (K : Kernel n) := ∑ x, K x xᶜ
def parMean (K : Kernel n) := mean (diag K) parity

def form (K : Kernel n) (v : Word n → ℝ) :=
  ∑ x, v x * ∑ y, K x y * v y

structure State (K : Kernel n) : Prop where
  symm : ∀ x y, K x y = K y x
  pos : ∀ v, 0 ≤ form K v
  trace : ∑ x, diag K x = 1

/-- Trace out one site in the standard basis. The remaining strings omit i. -/
def Flat (K : Kernel n) : Prop :=
  ∀ (i : Fin n) (x y : Word n), i ∉ x → i ∉ y →
    K x y + K (insert i x) (insert i y) = if x = y then 2 / mass n else 0

theorem flat_diag (hn : 0 < n) {K : Kernel n} (h : Flat K) :
    diag K = law n (parMean K) := by
  apply (uniform_iff hn (diag K)).mp
  intro i x hx
  rw [law_omission _ i x hx]
  simpa only [diag, if_true] using h i x x hx hx

/-- The two-coordinate test includes a zero diagonal entry. -/
theorem block_iff (a b c : ℝ) :
    (∀ r s : ℝ, 0 ≤ a*r^2 + 2*c*r*s + b*s^2) ↔
      0 ≤ a ∧ 0 ≤ b ∧ c^2 ≤ a*b := by
  constructor
  · intro h
    have ha : 0 ≤ a := by simpa using h 1 0
    have hb : 0 ≤ b := by simpa using h 0 1
    refine ⟨ha,hb,?_⟩
    rcases ha.eq_or_lt with rfl|hp
    · have e := h (-(b+1)) (2*c)
      nlinarith [sq_nonneg c]
    · have p : 0 ≤ a * (a*b-c^2) := by
        convert h (-c) a using 1
        ring
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right p hp)
  · rintro ⟨ha,hb,hc⟩ r s
    rcases ha.eq_or_lt with h0|hp
    · have he : c = 0 := by nlinarith [sq_nonneg c]
      rw [← h0,he]
      simpa using mul_nonneg hb (sq_nonneg s)
    · apply nonneg_of_mul_nonneg_right _ hp
      have e : a*(a*r^2 + 2*c*r*s+b*s^2) = (a*r+c*s)^2+(a*b-c^2)*s^2 := by ring
      rw [e]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg _))

def vector (x y : Word n) (r s : ℝ) (z : Word n) :=
  (if x = z then r else 0) + (if y = z then s else 0)

theorem two_columns (K : Kernel n) (x y z : Word n) (r s : ℝ) :
    ∑ w, K z w * vector x y r s w = K z x * r + K z y * s := by
  simp [vector,mul_add,mul_ite,sum_add_distrib]

theorem two_rows {K : Kernel n} (h : State K) (x y : Word n) (r s : ℝ) :
    form K (vector x y r s) = K x x*r^2 + 2*K x y*r*s + K y y*s^2 := by
  simp_rw [form,two_columns]
  simp [vector,add_mul,ite_mul,sum_add_distrib]
  rw [h.symm y x]
  ring

theorem entries {K : Kernel n} (h : State K) (x y : Word n) :
    0 ≤ K x x ∧ 0 ≤ K y y ∧ (K x y)^2 ≤ K x x * K y y := by
  apply (block_iff _ _ _).mp
  intro r s
  rw [← two_rows h]
  exact h.pos _

/-- Keep only diagonal and complementary pairs. -/
def sparse (w c : Word n → ℝ) (x y : Word n) :=
  (if x = y then w x else 0) + (if xᶜ = y then c x else 0)

theorem sparse_diag (hn : 0 < n) (w c : Word n → ℝ) : diag (sparse w c) = w := by
  ext x
  simp [diag,sparse,compl_ne hn]

theorem sparse_flip (hn : 0 < n) (w c : Word n → ℝ) :
    flipMean (sparse w c) = ∑ x, c x := by
  simp [flipMean,sparse,fun x : Word n => (compl_ne hn x).symm]

theorem row (w c : Word n → ℝ) (v : Word n → ℝ) (x : Word n) :
    (∑ y, sparse w c x y * v y) = w x * v x + c x * v xᶜ := by
  simp [sparse,add_mul,ite_mul,sum_add_distrib]


theorem sparse_pos {w c : Word n → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hs : ∀ x, c xᶜ = c x) (hc : ∀ x, (c x)^2 ≤ w x * w xᶜ)
    (v : Word n → ℝ) : 0 ≤ form (sparse w c) v := by
  let L (x : Word n) := v x * (w x * v x + c x * v xᶜ)
  have h (x : Word n) : 0 ≤ L x + L xᶜ := by
    have b := (block_iff _ _ _).mpr ⟨hw x,hw xᶜ,hc x⟩ (v x) (v xᶜ)
    simp only [L,compl_compl,hs x]
    linarith
  have hh := sum_nonneg (s := univ) (fun x _ => h x)
  rw [sum_add_distrib,sum_compl L] at hh
  simp_rw [form,row]
  change 0 ≤ ∑ x, L x
  linarith

theorem sparse_state (hn : 0 < n) {w c : Word n → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hs : ∀ x, c xᶜ = c x) (hc : ∀ x, (c x)^2 ≤ w x * w xᶜ)
    (ht : ∑ x, w x = 1) : State (sparse w c) := by
  refine ⟨?_,sparse_pos hw hs hc,by rw [sparse_diag hn, ht]⟩
  intro x y
  by_cases h : x = y
  · rw [h]
  by_cases e : xᶜ = y
  · subst y
    simp [sparse,h,Ne.symm h,hs x]
  have e' : yᶜ ≠ x := fun r => e (by rw [← r,compl_compl])
  simp [sparse,h,Ne.symm h,e,e']

theorem sparse_flat (t : ℝ) (c : Word n → ℝ) : Flat (sparse (law n t) c) := by
  intro i x y hx hy
  have hf : xᶜ ≠ y := by
    intro h
    exact hy (h ▸ (show i ∈ xᶜ from mem_compl.mpr hx))
  have hg : (insert i x : Word n)ᶜ ≠ insert i y := by
    intro h
    have h' : i ∈ (insert i x : Word n)ᶜ := by rw [h]; simp
    exact mem_compl.mp h' (mem_insert_self _ _)
  have he : insert i x = insert i y ↔ x = y := by
    constructor
    · intro h
      simpa [hx,hy] using congrArg (fun s : Word n => s.erase i) h
    · exact fun h => h ▸ rfl
  simp only [sparse, if_neg hf, if_neg hg, add_zero,he]
  split
  · exact law_omission t i x hx
  · exact zero_add _
end
end R2D207.States
