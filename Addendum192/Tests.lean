import R2D192

/-! Independent instantiations of Addendum 192. -/
noncomputable section
open R2D192 Finset Real

example (p : Fin 3 → Fin 3 → ℝ) :
    ¬ (∀ Y : Fin 3 → Bool, Three.cost p Y = Three.total Y) :=
  fun h => Three.no_fixed_weights ⟨p,h⟩

example : Three.total Three.allOne < 3 * Three.total (Three.alone 0) := by
  have e := Three.strict_gap
  simp only [Three.two_total] at e ⊢
  linarith

example : mark 15 15 = -1 ∧ mark 30 15 = 1 := changed_orientation (by decide)
example : mark 30 15 = mark 60 15 :=
  no_second_flip (w := 15) (by decide) (by decide) (by norm_num [mark])

example : Ico (15:ℕ) 30 ∪ Ico 30 60 = Ico 15 60 ∧
    Disjoint (Ico (15:ℕ) 30) (Ico 30 60) := chain_support (by decide) (by decide)

example : ∑ j ∈ Ico 15 30, stepWeight j = log 2 := by
  rw [width_ratio (by decide) (by decide)]
  norm_num

example : ∑ j ∈ Ico 30 60, stepWeight j = log 2 := by
  rw [width_ratio (by decide) (by decide)]
  norm_num

example (J : ℝ → ℝ → ℝ) (q g : ℝ) :
    allTestResponse J q g 60 15 30 = (J q g - J (-q) g) * log 2 := by
  rw [all_tests_response J q g (by decide) (by decide) (by decide)]
  norm_num

example : scoreDiff 1 1 1 2 2 4 = scoreDiff 2 (1/2) 1 2 2 4 ∧
    scoreDiff 1 1 1 2 2 4 ≠ scoreDiff (1/2) 2 1 2 2 4 := by
  norm_num [scoreDiff]

example : SameAfter (joint 1) 1 := (duplicate_iff (by norm_num)).mpr rfl
example : ¬SameAfter (joint (1/2)) 1 := by
  rw [duplicate_iff (by norm_num)]
  norm_num

example : varying (-1) 1 = 0 ∧ ¬SameAfter varying 1 :=
  ⟨varying_cancels, varying_not_same⟩

example (J : ℝ → ℝ → ℝ) (r : ℝ) (s : Calibrated J 1 r) :
    J (-1) 1 = 0 ↔ SameAfter J 1 := cancellation_iff_same (by norm_num) s

example (a b : ℝ) : joint (1/2) a b = (3*(a+b)^2+(a-b)^2)/4 := four_records a b

def forgetBit (_ : Bool) := ()
theorem doubledBit : ∀ i, width (forgetBit ∘ id) i = 2 * width id i := by decide
example : logLoss (id : Bool → Bool) (forgetBit ∘ id) = log 2 :=
  log_loss_doubling id forgetBit doubledBit
example (q g : ℝ) : meanResponse (fun a b => (a+b)^2) q g id (forgetBit ∘ id) =
    4*(q*g)*log 2 := square_doubling q g id forgetBit doubledBit
example (q g : ℝ) : meanResponse (joint (1/2)) q g id (forgetBit ∘ id) =
    2*(q*g)*log 2 := half_doubling q g id forgetBit doubledBit
example (J : ℝ → ℝ → ℝ) (r : ℝ) (s : Calibrated J 1 r) :
    meanResponse J 1 1 id (forgetBit ∘ id) = 4*1^2*log 2 ↔ SameAfter J 1 :=
  four_iff_same (by norm_num) s (by norm_num) (by norm_num) (by norm_num)
    id forgetBit doubledBit


example (J : ℝ → ℝ → ℝ) (P q g : ℝ)
    (bal : J P P + J (-P) P = 4*P^2)
    (h : J q g - J (-q) g = J P P - J (-P) P) :
    meanResponse J q g id (forgetBit ∘ id) = 4*P^2*log 2 ↔ J (-P) P = 0 :=
  area_from_contrast bal h id forgetBit doubledBit _ rfl
