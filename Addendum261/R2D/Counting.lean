import Std

/-! A finite calculation of Part I, Appendix A, Definitions 7–8.
A list enumerates realizations. Each is included once. -/
namespace R2D.Addendum261

variable {X Y I : Type}

/-- A complete enumeration with no repeated realization. -/
def Once [BEq X] (xs : List X) : Prop :=
  ∀ x, xs.count x = 1

/-- Size of the fiber at i in the specified enumeration. -/
def W [BEq I] (xs : List X) (π : X → I) (i : I) : Nat :=
  xs.countP (fun x => π x == i)

theorem fiber_size [BEq I] (xs : List X) (π : X → I) (i : I) :
    W xs π i = (xs.filter (fun x => π x == i)).length :=
  List.countP_eq_length_filter

theorem enumeration_independent [DecidableEq X] [BEq I] {xs ys : List X}
    (hx : Once xs) (hy : Once ys) (π : X → I) (i : I) :
    W xs π i = W ys π i := by
  have h : xs.Perm ys := List.perm_iff_count.mpr fun a => (hx a).trans (hy a).symm
  exact h.countP_eq _

theorem rename [BEq I] [LawfulBEq I] [BEq Y] [LawfulBEq Y] (xs : List X) (π : X → I)
    (f : I → Y) (faithful : ∀ i j, f i = f j → i = j) (i : I) :
    W xs (f ∘ π) (f i) = W xs π i := by
  apply List.countP_congr
  intro a _
  simp only [Function.comp_apply, beq_iff_eq]
  exact ⟨faithful _ _, congrArg f⟩

theorem one_identity (xs : List X) :
    W xs (fun _ => ()) () = xs.length :=
  List.countP_eq_length.mpr (by intros; rfl)

/-- Attach each local label to each of the given addresses, once per pair. -/
def extend (xs : List X) (ys : List Y) : List (X × Y) :=
  xs.flatMap (fun x => ys.map (Prod.mk x))

theorem length_extend (xs : List X) (ys : List Y) :
    (extend xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [extend]
  | cons x xs ih =>
    change (ys.map (Prod.mk x) ++ extend xs ys).length = _
    rw [List.length_append, List.length_map, ih, List.length_cons, Nat.add_mul,
      Nat.one_mul, Nat.add_comm]

theorem pair_count [BEq X] [LawfulBEq X] [BEq Y] [LawfulBEq Y] (xs : List X) (ys : List Y)
    (x : X) (y : Y) :
    (extend xs ys).count (x,y) = xs.count x * ys.count y := by
  induction xs with
  | nil => simp [extend]
  | cons a xs ih =>
    change (ys.map (Prod.mk a) ++ extend xs ys).count (x,y) = _
    rw [List.count_append, ih, List.count_cons, Nat.add_mul, Nat.add_comm]
    apply Nat.add_left_cancel_iff.mpr
    rw [List.count_eq_countP, List.countP_map]
    by_cases h : a = x
    · subst a
      rw [if_pos (by simp), Nat.one_mul, List.count_eq_countP]
      apply List.countP_congr
      simp
    · rw [if_neg (by simpa using h), Nat.zero_mul]
      apply List.countP_eq_zero.mpr
      simp [h]

theorem once_extend [BEq X] [LawfulBEq X] [BEq Y] [LawfulBEq Y] {xs : List X} {ys : List Y}
    (hx : Once xs) (hy : Once ys) : Once (extend xs ys) := by
  rintro ⟨x,y⟩
  rw [pair_count, hx x, hy y]

/-- Uniform conversion through an intermediate boundary, Addendum 172 §172.7. -/
theorem through_intermediate [BEq I] [LawfulBEq I] (xs : List X) (ys : List Y)
    (π : X → I) (i : I) :
    W (extend xs ys) (π ∘ Prod.fst) i = W xs π i * ys.length := by
  unfold W
  induction xs with
  | nil => simp [extend]
  | cons x xs ih =>
    change List.countP _ (ys.map (Prod.mk x) ++ extend xs ys) = _
    rw [List.countP_append, ih, List.countP_cons, Nat.add_mul, Nat.add_comm]
    apply Nat.add_left_cancel_iff.mpr
    rw [List.countP_map]
    by_cases h : π x = i
    · rw [if_pos (by simpa using h), Nat.one_mul]
      exact List.countP_eq_length.mpr (by simp [h])
    · rw [if_neg (by simpa using h), Nat.zero_mul]
      exact List.countP_eq_zero.mpr (by simp [h])

theorem per_parent [BEq X] [LawfulBEq X] {xs : List X} (hx : Once xs) (ys : List Y) (x : X) :
    W (extend xs ys) Prod.fst x = ys.length := by
  have step := through_intermediate xs ys id x
  have eq : W xs id x = 1 := by
    change xs.countP (fun a => a == x) = 1
    rw [← List.count_eq_countP, hx x]
  rw [eq, Nat.one_mul] at step
  exact step

end R2D.Addendum261
