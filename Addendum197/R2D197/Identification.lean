import Std

/-!
Event identification, shared readings and the two correspondence examples.
No time coordinate is assumed. A signed contrast can be represented with
two strictly positive multiplicities, as in Section 197.4.
-/

namespace R2D197

/-- A question descends to a record precisely when it is constant on every
nonempty record fiber. None can be returned on records that do not arise. -/
theorem recoverable_iff {Ω D Q : Type} (record : Ω → D) (question : Ω → Q) :
    (∃ f : D → Option Q, ∀ x, f (record x) = some (question x)) ↔
    ∀ x y, record x = record y → question x = question y := by
  constructor
  · rintro ⟨f,hf⟩ x y h
    apply Option.some.inj
    rw [← hf, ← hf, h]
  · intro h
    classical
    let f (d : D) : Option Q := if a : ∃ x, record x = d then
      some (question a.choose) else none
    refine ⟨f, ?_⟩
    intro x
    have a : ∃ y, record y = record x := ⟨x,rfl⟩
    simp only [f, dif_pos a]
    exact congrArg some (h _ _ a.choose_spec)

/-- Agreement of the retained test answers is exactly what makes every
test well defined on the replacement classes. -/
theorem all_tests_descend {Ω D T Q : Type} (record : Ω → D) (test : Ω → T → Q) :
    (∀ t, ∃ f : D → Option Q, ∀ x, f (record x) = some (test x t)) ↔
    ∀ x y, record x = record y → ∀ t, test x t = test y t := by
  constructor
  · intro h x y eq t
    exact (recoverable_iff record (fun x => test x t)).mp (h t) x y eq
  · intro h t
    apply (recoverable_iff record (fun x => test x t)).mpr
    exact fun x y eq => h x y eq t

/-- Every signed contrast is a difference of two positive integer counts. -/
theorem positive_pair (u : Int) : ∃ a b : Nat, 0 < a ∧ 0 < b ∧ (a : Int) - b = u := by
  exact ⟨u.toNat+1, (-u).toNat+1, by omega, by omega, by omega⟩

/-- Coincident middle marks force exactly one of two strict ranks or a tie. -/
theorem aligned (u v : Int) :
    (-u-v < 0 ∧ 0 < u+v) ∨ (u+v < 0 ∧ 0 < -u-v) ∨ (-u-v = 0 ∧ u+v = 0) := by
  omega

/-- A common pair of contrasts in the second matching realizes any
three target scores, up to a shared shift and positive scale. -/
theorem crossed (a b c : Int) :
    ∃ u v t : Int, -u-v = 3*a-t ∧ v = 3*b-t ∧ u = 3*c-t := by
  exact ⟨2*c-a-b, 2*b-a-c, a+b+c, by omega, by omega, by omega⟩

end R2D197
