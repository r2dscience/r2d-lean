import R2DProofs.BridgeObserver

/-!
# One substitution throughout a family of finite comparisons

Keep both the exterior profile and the branch fixed as the integer
ratio n grows. A joint record of this experiment retains every scale.
Cross-scale tests that access more than this record are extra settings.
-/
set_option autoImplicit false
noncomputable section
namespace R2D.Proofs.RepeatedBoundary
open R2D.PartI R2D.PartI.Carry BridgeObserver JointContinuations OppositeLimits
open ThreeLevels PairIntervals Filter
variable {P X A : Type} [Fintype P] (b : Menu P X) (w : ℕ → Ways A P Bool)

def stage (k : ℕ) : Menu P X :=
  { b with size := fun _ => k+2, size_pos := fun _ => by omega }

def whole (x : P × Bool) := fun k => observed (stage b k) (w k) x

/-- The stronger receiver stores the count ratio for each comparison
and the full sequence of counted responses to its own settings. -/
theorem whole_iff (h : ∀ k, Balanced (w k)) (x y : P × Bool) :
    whole b w x = whole b w y ↔ x.1 = y.1 := by
  constructor
  · intro e
    exact remembers (stage b 0) (w 0) _ _ (congrFun e 0)
  · exact fun e => funext fun k => ((test (stage b k) (w k)).mpr (h k) x y).mpr e

def lowerAll : Limits.Resolution (P × Bool) (ℕ → ℕ → P × Bool → Prop) ℝ (ℕ → ℝ) :=
  ⟨whole b w, sub b, fun _ k => innerRatio (k+2)⟩

def upperAll : Limits.Resolution (P × Bool) (ℕ → ℕ → P × Bool → Prop) ℝ (ℕ → ℝ) :=
  ⟨whole b w,fun x => b.scale x.1,fun x k => outerRatio (k+2) x.2⟩

theorem fixed_pair (h : ∀ k, Balanced (w k)) (p : P) :
    whole b w (p,false) = whole b w (p,true) ∧
    sub b (p,false) ≠ sub b (p,true) ∧
    ∀ k : ℕ, outerRatio (k+2) false ≠ outerRatio (k+2) true :=
  ⟨(whole_iff b w h _ _).mpr rfl,(changes b p).1,fun _ => split_G (by omega)⟩

theorem through_all (h : ∀ k, Balanced (w k)) (p : P) (i : Bool) :
    (lowerAll b w).recurrenceHorizon (fun k => innerH (b.scale p) i (k+2)) ∧
    (upperAll b w).distinctionHorizon (fun k => outerH (b.scale p) i (k+2)) := by
  obtain ⟨neg,pos⟩ := opposite (b.scale_pos p) i i
  obtain ⟨e,s,t⟩ := fixed_pair b w h p
  refine ⟨⟨neg.comp (tendsto_add_atTop_nat 2),
    (determines_iff _ _).mpr (fun _ _ _ => rfl),?_⟩,
    ⟨pos.comp (tendsto_add_atTop_nat 2),
    (determines_iff _ _).mpr (fun x y r => congrArg b.scale ((whole_iff b w h x y).mp r)),?_⟩⟩
  · exact fun d => s ((determines_iff (whole b w) (sub b)).mp d _ _ e)
  · intro d
    have k := (determines_iff (whole b w)
      (fun x k => outerRatio (k+2) x.2)).mp d _ _ e
    exact t 0 (congrFun k 0)

/-- A concrete choice of scale for the response equations. With
u = log 2, the two directional possibilities used in ThreeLevels.two_legs
are logs of positive ratios of integer counts. This identity alone
does not realize a physical occurrence law. -/
theorem log_offsets (i : Bool) :
    let u := Real.log 2
    let s := interval u i
    s + u = Real.log ((2:ℝ)^(gap i + 1)) ∧
    -s = Real.log (1 / ((2:ℝ)^gap i)) := by
  simp only [interval,Real.log_pow, one_div,Real.log_inv,Nat.cast_add,Nat.cast_one]
  constructor <;> ring
end R2D.Proofs.RepeatedBoundary
