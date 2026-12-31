import R2D.Figure

/-! The sizes of the classes do not specify which pairs belong together.
Exchange the assigned green circles of two individually marked dots. -/
namespace R2D.Addendum261.Figure

variable {X : Type} [DecidableEq X]

def exchange (a b x : X) : X :=
  if x = a then b else if x = b then a else x

theorem exchange_twice (a b x : X) : exchange a b (exchange a b x) = x := by
  by_cases h : x = a
  · subst x
    by_cases e : b = a <;> simp [exchange,e]
  · by_cases k : x = b
    · subst x
      simp [exchange,h]
    · simp [exchange,h,k]

theorem exchange_preserves_counts {I : Type} [BEq I] (xs : List X) (one : Once xs)
    (a b : X) (π : X → I) (i : I) :
    W xs (π ∘ exchange a b) i = W xs π i := by
  have once' : Once (xs.map (exchange a b)) := by
    intro x
    rw [List.count_eq_countP, List.countP_map, ← one (exchange a b x), List.count_eq_countP]
    apply List.countP_congr
    intro y _
    simp only [Function.comp_apply, beq_iff_eq]
    constructor
    · intro h
      rw [← h, exchange_twice]
    · intro h
      rw [h, exchange_twice]
  have e := enumeration_independent once' one π i
  unfold W at *
  rw [List.countP_map] at e
  exact e

def A : Dot := ((0,0),0)
def B : Dot := ((0,0),1)
def C : Dot := ((0,1),0)
def reassigned : Dot → Green := greenOf ∘ exchange A C

theorem red_unchanged (d : Dot) : redOf (reassigned d) = outerRed d := by
  unfold reassigned Function.comp exchange
  split
  · subst d
    rfl
  · split
    · subst d
      rfl
    · rfl

-- The structural equality test on nested pairs and the test constructed
-- from DecidableEq agree. The permutation lemma uses the latter.
theorem same_enumeration :
    @Once Dot (instBEqOfDecidableEq (α := Dot)) dots := by
  intro x
  have eq := dots_once x
  rw [List.count_eq_countP] at eq
  rw [@List.count_eq_countP Dot (instBEqOfDecidableEq (α := Dot)) x dots]
  refine Eq.trans (List.countP_congr ?_) eq
  intro y _
  simp only [beq_iff_eq]

theorem sizes_preserved (g : Green) : W dots reassigned g = 6 :=
  (exchange_preserves_counts dots same_enumeration A C greenOf g).trans (green_counts_six g)

theorem different_pair : greenOf A = greenOf B ∧ reassigned A ≠ reassigned B := by
  decide

/-- A function given the full vector of fiber sizes and two marked dots
cannot always determine whether they share a green parent. -/
theorem sizes_do_not_decide :
    ¬ ∃ f : (Green → Nat) → Dot → Dot → Prop,
      ∀ π : Dot → Green, (∀ d, redOf (π d) = outerRed d) →
        ∀ x y, f (W dots π) x y ↔ π x = π y := by
  rintro ⟨f,h⟩
  have e : W dots greenOf = W dots reassigned :=
    funext fun g => (green_counts_six g).trans (sizes_preserved g).symm
  have same := (h greenOf (fun _ => rfl) A B).mpr different_pair.1
  rw [e] at same
  exact different_pair.2 ((h reassigned red_unchanged A B).mp same)

end R2D.Addendum261.Figure
