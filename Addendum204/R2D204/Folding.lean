import R2D204.Distinction
import R2D204.Example

/-!
# Folding the third difference

Taking the absolute value leaves both ordered reports unchanged. Thus
any separate replacement tests based on those reports remain valid.
The folded reading never exhibits the distinction in Theorem 204.4.
-/
noncomputable section
namespace R2D204.Folding
open Complex R2D204.Distinction R2D204.Hopf195 R2D204.Replacement

def fold (p : ℂ × ℝ) : ℂ × ℝ := (⟨p.1.re, |p.1.im|⟩, p.2)

theorem fold_continuous : Continuous fold := by
  have h : Continuous (fun z : ℂ × ℝ => z.1) := continuous_fst
  have hre := Complex.continuous_re.comp h
  have him := (Complex.continuous_im.comp h).abs
  exact ((Complex.continuous_ofReal.comp hre).add
    ((Complex.continuous_ofReal.comp him).mul (continuous_const (y := I)))).prodMk continuous_snd
    |> fun hc => by
      convert hc using 1
      funext p
      apply Prod.ext
      · apply Complex.ext <;> simp [fold]
      · rfl

theorem same_shell {m : ℝ} {p : ℂ × ℝ} (h : OnShell m p) :
    OnShell m (fold p) := by
  simpa only [OnShell, fold, normSq_apply, ← sq, sq_abs] using h

theorem same_reports (s r m : ℝ) (p : ℂ × ℝ) :
    report s r m (fold p) = report s r m p := rfl

theorem no_unresolved {G : Type*} {M : G → ℝ} {F : G → ℂ × ℝ}
    {s : ℝ} (r : ℝ) (hs : 0 < s) (h : ∀ z, OnShell (M z) (F z)) :
    ¬ Unresolved s r M (fold ∘ F) :=
  folded_no_witness hs (fun z => same_shell (h z)) (fun _ => abs_nonneg _)

theorem folded_reports (x : Example.G) :
    report 1 0 (Marks.total x.toAdd) (fold (hopf x.toAdd)) =
    ((Example.first x, Example.second x), (Example.plus x, Example.minus x)) := by
  simp [same_reports, report, split, fold, hopf, Marks.total, Example.first,
    Example.second, Example.plus, Example.minus, Marks.split, normSq_apply]
  constructor <;> ring

def readFold (x : Example.G) := report 1 0 (Marks.total x.toAdd) (fold (hopf x.toAdd))

theorem both_pass_without_distinction :
    Pass (fun x => (readFold x).1.1) (fun x => (readFold x).1.2) ∧
    Pass (fun x => (readFold x).2.1) (fun x => (readFold x).2.2) ∧
    ¬ Unresolved 1 0 Marks.total (fold ∘ hopf) := by
  simp only [readFold, folded_reports]
  exact ⟨Example.axes_pass,Example.diagonals_pass,
    no_unresolved 0 zero_lt_one (fun z => hopf_norm z)⟩

end R2D204.Folding
