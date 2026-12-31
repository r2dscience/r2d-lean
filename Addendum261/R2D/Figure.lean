import R2D.Counting

/-! Figure 261.1. Indices start at zero. An index is local to its parent. -/
namespace R2D.Addendum261.Figure

abbrev Red := Fin 5
abbrev Green := Red × Fin 3
abbrev Dot := Green × Fin 6

def reds : List Red := List.finRange 5
def greens : List Green := extend reds (List.finRange 3)
def dots : List Dot := extend greens (List.finRange 6)

def blueOf (_ : Red) : Unit := ()
def redOf (g : Green) : Red := g.1
def greenOf (d : Dot) : Green := d.1
def outerRed (d : Dot) : Red := redOf (greenOf d)

theorem reds_once : Once reds := by
  unfold Once reds
  decide

theorem greens_once : Once greens := by
  apply once_extend reds_once
  unfold Once
  decide

theorem dots_once : Once dots := by
  apply once_extend greens_once
  unfold Once
  decide

theorem blue_counts_five : W reds blueOf () = 5 := by
  exact (one_identity reds).trans List.length_finRange

theorem red_counts_three (r : Red) : W greens redOf r = 3 :=
  (per_parent reds_once (List.finRange 3) r).trans List.length_finRange

theorem green_counts_six (g : Green) : W dots greenOf g = 6 :=
  (per_parent greens_once (List.finRange 6) g).trans List.length_finRange

theorem all_greens : greens.length = 5 * 3 := by
  rw [greens, length_extend, reds, List.length_finRange, List.length_finRange]

theorem dots_per_red (r : Red) : W dots outerRed r = 18 := by
  change W (extend greens (List.finRange 6)) (redOf ∘ Prod.fst) r = 18
  rw [through_intermediate, red_counts_three, List.length_finRange]

theorem all_dots : dots.length = 90 := by
  rw [dots, length_extend, all_greens, List.length_finRange]

theorem each_red_has_three_and_eighteen (r : Red) :
    W greens redOf r = 3 ∧ W dots outerRed r = 18 :=
  ⟨red_counts_three r, dots_per_red r⟩

theorem change_dot (g : Green) {i j : Fin 6} (h : i ≠ j) :
    (g,i) ≠ (g,j) ∧ greenOf (g,i) = greenOf (g,j) ∧ outerRed (g,i) = outerRed (g,j) :=
  ⟨fun e => h (congrArg Prod.snd e), rfl, rfl⟩

theorem change_green (r : Red) {i j : Fin 3} (h : i ≠ j) (k l : Fin 6) :
    greenOf ((r,i),k) ≠ greenOf ((r,j),l) ∧ outerRed ((r,i),k) = outerRed ((r,j),l) :=
  ⟨fun e => h (congrArg Prod.snd e), rfl⟩

/-- No function of the enclosing red identity recovers the selected green. -/
theorem red_does_not_select_green :
    ¬ ∃ f : Red → Green, ∀ d, f (outerRed d) = greenOf d := by
  rintro ⟨f,h⟩
  exact (change_green 0 (i := 0) (j := 1) (by decide) 0 0).1
    ((h ((0,0),0)).symm.trans (h ((0,1),0)))

theorem figure_counts :
    W reds blueOf () = 5 ∧ (∀ r, W greens redOf r = 3) ∧
    (∀ g, W dots greenOf g = 6) ∧ dots.length = 90 ∧ Once dots :=
  ⟨blue_counts_five, red_counts_three, green_counts_six, all_dots, dots_once⟩

end R2D.Addendum261.Figure
