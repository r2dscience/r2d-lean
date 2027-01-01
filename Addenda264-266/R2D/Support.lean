import R2D.A265
/-! The background coordinates here are the sites other than the tested center.
A positive ratio consists of the counts at the center readings 1 and 0. -/
namespace R2D.Support
open R2D.A265
variable {V : Type} (R : (V → Bool) → Ratio)

/-- The two backgrounds agree at every position other than j.
The comparison can be read directly as inequality of the two cross products. -/
def Essential (j : V) : Prop :=
  ∃ x y : V → Bool, (∀ i, i ≠ j → x i = y i) ∧ ¬ (R x).Same (R y)

def Determines (S : V → Prop) : Prop :=
  ∀ x y : V → Bool, (∀ j, S j → x j = y j) → (R x).Same (R y)

theorem necessary (S : V → Prop) (hS : Determines R S) (j : V)
    (hj : Essential R j) : S j := by
  obtain ⟨x,y,hxy,hne⟩ := hj
  apply Classical.byContradiction
  intro hn
  exact hne (hS x y (fun i hi => hxy i (fun e => hn (e ▸ hi))))

/-- Change the finitely many possible disagreements one at a time. -/
theorem sufficient (L : List V) (x y : V → Bool)
    (outside : ∀ j, j ∉ L → x j = y j)
    (agree : ∀ j, Essential R j → x j = y j) : (R x).Same (R y) := by
  classical
  induction L generalizing x with
  | nil =>
    have : x = y := funext (fun j => outside j (by simp))
    rw [this]
    exact Ratio.Same.refl _
  | cons j js ih =>
    let z := fun i => if i = j then y i else x i
    have off : ∀ i, i ≠ j → x i = z i := by
      intro i hi
      simp [z, hi]
    have step : (R x).Same (R z) := by
      by_cases he : Essential R j
      · have hx : x = z := by
          funext i
          by_cases hij : i = j
          · subst i
            simp [z, agree j he]
          · exact off i hij
        rw [hx]
        exact Ratio.Same.refl _
      · exact Classical.byContradiction (fun h => he ⟨x,z,off,h⟩)
    apply step.trans
    apply ih z
    · intro i hi
      by_cases e : i = j
      · simp [z,e]
      · rw [← off i e]
        exact outside i (by simp [hi,e])
    · intro i h
      by_cases e : i = j
      · simp [z,e]
      · exact (off i e).symm.trans (agree i h)

theorem minimal_iff (L : List V) (all : ∀ j, j ∈ L) (S : V → Prop) :
    Determines R S ↔ ∀ j, Essential R j → S j := by
  refine ⟨necessary R S, ?_⟩
  intro covers x y h
  exact sufficient R L x y (fun j hj => False.elim (hj (all j)))
    (fun j hj => h j (covers j hj))

/-- Swapping the two test sites reorders the same diagonal product. -/
theorem reciprocal (w00 w01 w10 w11 : Nat) :
    w00*w11 = w01*w10 ↔ w00*w11 = w10*w01 := by rw [Nat.mul_comm w01 w10]

/-- Summing just one binary reading can induce a previously absent interaction. -/
theorem hidden_reading :
    1*1 = 1*1 ∧ 36*1296 = 216*216 ∧
      (1+36)*(1+1296) = (1+216)*(1+216) + 900 := by decide

end R2D.Support
