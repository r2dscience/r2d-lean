import R2D.Reference

/-! Two-coordinate reference charts with weights (-1, 0).
The three constructors exhaust the coefficient tests at these weights.
This is separate from the zero *event* cut and its rank. -/
namespace R2D.Addendum259.Thresholds
open Reference

inductive Range where
  | both     -- a ≤ -1
  | high     -- -1 < a ≤ 0
  | neither  -- 0 < a

def agrees (low high : Reading) : Range → State → State → Prop
  | .both, x, y => low x = low y ∧ high x = high y
  | .high, x, y => high x = high y
  | .neither, _, _ => True

/-- The readings identify all four positions with the two-by-two grid. -/
structure Grid (low high : Reading) : Prop where
  separate : ∀ x y, low x = low y → high x = high y → x = y
  realize : ∀ i j, ∃ x, low x = i ∧ high x = j

def inside (q : Reading) : Reading := if q A == q B then col else row

theorem grid (q : Reading) (h : Admissible q) : Grid (inside q) q := by
  rcases h with rfl|rfl|rfl
  · exact ⟨fun _ _ a b => Prod.ext b a, fun i j => ⟨(j,i),rfl,rfl⟩⟩
  · exact ⟨fun _ _ a b => Prod.ext a b, fun i j => ⟨(i,j),rfl,rfl⟩⟩
  · constructor
    · rintro ⟨u,v⟩ ⟨w,z⟩
      cases u <;> cases v <;> cases w <;> cases z <;> decide
    · intro i j
      refine ⟨(i,xor i j),rfl,?_⟩
      cases i <;> cases j <;> rfl

theorem moved_grid {l q : Reading} (g : Grid l q) {p : State → State}
    (h : Involution p) : Grid (l ∘ p) (q ∘ p) := by
  constructor
  · intro x y a b
    have e := congrArg p (g.separate (p x) (p y) a b)
    rwa [h,h] at e
  · intro i j
    obtain ⟨x,a,b⟩ := g.realize i j
    exact ⟨p x,by simp only [Function.comp_apply,h,a],by simp only [Function.comp_apply,h,b]⟩

theorem all_thresholds {l q k r : Reading} (g : Grid l q) (g' : Grid k r)
    (h : ∀ x y, q x = q y ↔ r x = r y) (a : Range) (x y : State) :
    agrees l q a x y ↔ agrees k r a x y := by
  cases a with
  | both =>
    constructor
    · rintro ⟨u,v⟩
      rw [g.separate x y u v]
      exact ⟨rfl,rfl⟩
    · rintro ⟨u,v⟩
      rw [g'.separate x y u v]
      exact ⟨rfl,rfl⟩
  | high => exact h x y
  | neither => exact Iff.rfl

/-- Restriction of the two chart laws to these weights, grids and involutions. -/
structure Laws (F : Type) where
  chart : Reading → Reading → F
  move : (State → State) → F → F
  congr : ∀ l q k r, Grid l q → Grid k r →
    (∀ a x y, agrees l q a x y ↔ agrees k r a x y) → chart l q = chart k r
  relabel : ∀ p l q, Involution p → Grid l q →
    move p (chart l q) = chart (l ∘ p) (q ∘ p)

variable {F : Type} (S : Laws F)

theorem within_class {l k q : Reading} (g : Grid l q) (g' : Grid k q) :
    S.chart l q = S.chart k q :=
  S.congr _ _ _ _ g g' (all_thresholds g g' (fun _ _ => Iff.rfl))

def inducedChart : Chart F where
  flag q := S.chart (inside q) q
  move := S.move
  transport p q r hq hr hp c := by
    have g := grid q hq
    rw [S.relabel p (inside q) q hp g]
    apply S.congr _ _ _ _ (moved_grid g hp) (grid r hr)
    apply all_thresholds (moved_grid g hp) (grid r hr)
    intro x y
    simpa only [beq_iff_eq,Function.comp_apply] using
      (show (q (p x) == q (p y)) = true ↔ (r x == r y) = true by rw [c x y])

theorem row_reference : (inducedChart S).flag row = S.chart col row := rfl
theorem column_reference : (inducedChart S).flag col = S.chart row col := rfl

theorem chart_ranks (z : ZeroCut (inducedChart S)) :
    S.chart col row ≠ S.chart row col :=
  different_flags z

end R2D.Addendum259.Thresholds
