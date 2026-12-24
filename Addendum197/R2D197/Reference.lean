import R2D197.Identification
import R2D197.Rank

/-! # What one shared reference determines -/

namespace R2D197

/-- A complete grouping is recovered exactly when every same-occurrence
question survives replacement. No names have to agree between accounts. -/
theorem grouping_iff {Ω D A E : Type} (R : Ω → D) (k : Ω → A → E) :
    (∃ f : D → Option (A → A → Prop),
      ∀ x, f (R x) = some (fun i j => k x i = k x j)) ↔
    ∀ x y, R x = R y → ∀ i j, (k x i = k x j ↔ k y i = k y j) := by
  rw [recoverable_iff R (fun x i j => k x i = k x j)]
  constructor
  · intro h x y he i j
    exact Iff.of_eq (congrFun (congrFun (h x y he) i) j)
  · intro h x y he
    exact funext fun i => funext fun j => propext (h x y he i j)

/-- All comparisons of successive entries are made at the same reference. -/
def successive {E : Type} (r : E → E → Prop) : List E → Prop
  | [] | [_] => True
  | a :: b :: rest => r a b ∧ successive r (b :: rest)

theorem successive_iff {E : Type} (r : E → E → Prop)
    (ht : ∀ a b c, r a b → r b c → r a c) (w : List E) :
    successive r w ↔ w.Pairwise r := by
  induction w with
  | nil => simp [successive]
  | cons a l ih =>
    cases l with
    | nil => simp [successive]
    | cons b l =>
      rw [successive, ih]
      conv => rhs; rw [List.pairwise_cons]
      constructor
      · rintro ⟨ab,hl⟩
        refine ⟨?_,hl⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | h
        · exact ab
        · exact ht a b c ab ((List.pairwise_cons.mp hl).1 c h)
      · rintro ⟨h,hl⟩
        exact ⟨h _ (List.mem_cons_self ..),hl⟩

theorem one_reference_iff {E D : Type} (r : D → E → E → Prop)
    (ht : ∀ d a b c, r d a b → r d b c → r d a c) (w : List E) :
    (∃ d, w.Pairwise (r d)) ↔ ∃ d, successive (r d) w :=
  exists_congr fun d => (successive_iff _ (ht d) w).symm

/-- The constant setting and its single-coordinate increments suffice. -/
theorem all_scores_equal_iff {ι : Type} [DecidableEq ι] (labels : List ι)
    (nd : labels.Nodup) (cover : ∀ i, i ∈ labels) (x y : ι → Nat) :
    (∀ w : ι → Nat, (∀ i, 0 < w i) → score labels w x = score labels w y) ↔ x = y := by
  constructor
  · intro h
    funext i
    have base := h (fun _ => 1) (fun _ => Nat.zero_lt_one)
    have eq := h (emphasize i 1) (by intro j; unfold emphasize; split <;> decide)
    rw [score_emphasize labels nd, score_emphasize labels nd, if_pos (cover i),
      if_pos (cover i), base, Nat.one_mul, Nat.one_mul] at eq
    exact Nat.add_left_cancel eq
  · rintro rfl w _
    rfl

end R2D197
