import R2D189.Average
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp

/-! Products of the same domain and an integer alphabet close to the geometric mean. -/
noncomputable section
open scoped Classical
open Real Filter Topology
namespace R2D189
open Average

variable {Ω α : Type} [Fintype Ω]

def copies (n : ℕ) (X : Ω → α) (v : Fin n → Ω) : Fin n → α := X ∘ v

def logSize (X : Ω → α) (a : Ω) : ℝ := log (size X a)

/-- A fibre in a product classification is exactly the product of its fibres. -/
theorem copies_size (n : ℕ) (X : Ω → α) (v : Fin n → Ω) :
    size (copies n X) v = ∏ i, size X (v i) := by
  let e : {u // copies n X u = copies n X v} ≃
      ((i : Fin n) → {b // X b = X (v i)}) :=
    { toFun := fun u i => ⟨u.val i, congrFun u.property i⟩
      invFun := fun h => ⟨fun i => (h i).val, funext (fun i => (h i).property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold size
  convert (Fintype.card_congr e).trans Fintype.card_pi using 1
  congr! 2

theorem copies_log (n : ℕ) (X : Ω → α) :
    logSize (copies n X) = stock n (logSize X) := by
  funext v
  simp only [logSize, copies_size, Nat.cast_prod, stock]
  exact Real.log_prod _ _ (fun i _ => Nat.cast_ne_zero.mpr (size_pos X (v i)).ne')

theorem copies_entropy [Nonempty Ω] (n : ℕ) (X : Ω → α) :
    entropy (copies n X) = n * entropy X := by
  change log (Fintype.card (Fin n → Ω)) - avg (logSize (copies n X)) =
    (n : ℝ) * (log (Fintype.card Ω) - avg (logSize X))
  rw [copies_log, stock_mean, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
      Real.log_pow, mul_sub]

theorem mean_nonneg (X : Ω → α) : 0 ≤ avg (logSize X) :=
  avg_nonneg fun a => Real.log_nonneg (by exact_mod_cast size_pos X a)

def alphabet (h : ℝ) (n : ℕ) : ℕ := ⌈Real.exp (n * h)⌉₊

theorem alphabet_pos (h : ℝ) (n : ℕ) : 0 < alphabet h n :=
  Nat.ceil_pos.mpr (exp_pos _)

theorem alphabet_bounds {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    n*h ≤ log (alphabet h n) ∧ log (alphabet h n) ≤ n*h + log 2 := by
  have hpos := exp_pos ((n:ℝ)*h)
  have hlo : exp (n*h) ≤ (alphabet h n : ℝ) := Nat.le_ceil _
  have hhi : (alphabet h n : ℝ) ≤ exp (n*h)*2 := by
    have h1 : 1 ≤ exp (n*h) := Real.one_le_exp_iff.mpr (by positivity)
    unfold alphabet
    linarith [Nat.ceil_lt_add_one hpos.le]
  have hl := log_le_log hpos hlo
  have hu := log_le_log (hpos.trans_le hlo) hhi
  rw [log_exp] at hl
  rw [log_mul hpos.ne' (by norm_num), log_exp] at hu
  exact ⟨hl,hu⟩

/-- The mean mismatch grows at most as the square root of the number of copies. -/
theorem label_error [Nonempty Ω] (n : ℕ) (X : Ω → α) :
    log 3 + avg (fun v => |log (size (copies n X) v) -
      log (alphabet (avg (logSize X)) n)|) ≤
      log 6 + √((n : ℝ) * variance (logSize X)) := by
  let g := logSize X
  let M := alphabet (avg g) n
  have hm : (n:ℝ)*avg g ≤ log M ∧ log M ≤ (n:ℝ)*avg g + log 2 :=
    alphabet_bounds (mean_nonneg X) n
  have he : avg (fun v => |logSize (copies n X) v - log M|) ≤
      avg (fun v => |stock n g v - n*avg g| + log 2) := by
    rw [copies_log]
    apply avg_mono
    intro v
    change |stock n g v - log M| ≤ _
    apply abs_le.mpr
    constructor
    · linarith [neg_le_abs (stock n g v - n*avg g),hm.2]
    · linarith [le_abs_self (stock n g v - n*avg g),hm.1,log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]
  rw [avg_add, avg_const] at he
  have h6 : log 6 = log 3 + log 2 := by
    rw [← log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
    norm_num
  change log 3 + avg (fun v => |logSize (copies n X) v - log M|) ≤ log 6 + √(n*variance g)
  linarith [stock_abs n g]

end R2D189
