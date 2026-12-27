import Std

/-!
# R²D Addendum 217. Counts in one class of common readings
Josh E. Baker. All rights reserved.

Each pair occurs at most once. Its first and second coordinates are local
names for a human and a machine reading respectively. A link is a finite
chain of admitted pairs, with at least one matching coordinate at each step.
All counts below are computed from the list of admitted pairs.
-/

namespace R2D.Addendum217

abbrev Pair217 := Nat × Nat

inductive Link217 (E : List Pair217) (x : Pair217) : Pair217 → Prop where
  | refl : Link217 E x x
  | step {y z : Pair217} : Link217 E x y → z ∈ E →
      (y.1 = z.1 ∨ y.2 = z.2) → Link217 E x z

def Connected217 (E : List Pair217) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, Link217 E x y

/-- A list of *distinct* attained values of a given coordinate. -/
def labels217 (f : Pair217 → Nat) : List Pair217 → List Nat
  | [] => []
  | x :: xs =>
    let seen := labels217 f xs
    if f x ∈ seen then seen else f x :: seen

def left217 := labels217 Prod.fst
def right217 := labels217 Prod.snd

theorem mem_labels217 {f : Pair217 → Nat} {z : Nat} {E : List Pair217} :
    z ∈ labels217 f E ↔ ∃ x ∈ E, f x = z := by
  induction E with
  | nil => simp [labels217]
  | cons x xs ih =>
    rw [labels217]
    change (z ∈ if f x ∈ labels217 f xs then _ else _) ↔ _
    by_cases hx : f x ∈ labels217 f xs
    · rw [if_pos hx]
      constructor
      · intro h
        obtain ⟨y, hy, he⟩ := ih.mp h
        exact ⟨y, List.mem_cons_of_mem _ hy, he⟩
      · rintro ⟨y, hy, he⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact he ▸ hx
        · exact ih.mpr ⟨y, hy, he⟩
    · rw [if_neg hx, List.mem_cons, ih]
      constructor
      · rintro (he | ⟨y, hy, he⟩)
        · exact ⟨x, by simp, he.symm⟩
        · exact ⟨y, List.mem_cons_of_mem _ hy, he⟩
      · rintro ⟨y, hy, he⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Or.inl he.symm
        · exact Or.inr ⟨y, hy, he⟩

theorem nodup_labels217 (f : Pair217 → Nat) (E : List Pair217) :
    (labels217 f E).Nodup := by
  induction E with
  | nil => simp [labels217]
  | cons x xs ih =>
    simp only [labels217]
    split
    · exact ih
    · apply List.nodup_cons.mpr
      exact ⟨by assumption, ih⟩

theorem mem_left217 {z : Nat} {E : List Pair217} :
    z ∈ left217 E ↔ ∃ x ∈ E, x.1 = z := mem_labels217

theorem mem_right217 {z : Nat} {E : List Pair217} :
    z ∈ right217 E ↔ ∃ x ∈ E, x.2 = z := mem_labels217

theorem nodup_left217 (E : List Pair217) : (left217 E).Nodup :=
  nodup_labels217 _ _

theorem nodup_right217 (E : List Pair217) : (right217 E).Nodup :=
  nodup_labels217 _ _

/-- An injection by inclusion for enumerations with no repetitions. -/
theorem count_subset217 {α : Type} [DecidableEq α] {A B : List α}
    (hd : A.Nodup) (hs : A ⊆ B) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hnew, hd'⟩ := List.nodup_cons.mp hd
    have hx : x ∈ B := hs (by simp)
    have hsub : xs ⊆ B.erase x := by
      intro y hy
      have hne : y ≠ x := by rintro rfl; exact hnew hy
      exact (List.mem_erase_of_ne hne).mpr (hs (List.mem_cons_of_mem x hy))
    have h := ih hd' hsub
    rw [List.length_erase_of_mem hx] at h
    have hb := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

private theorem labels_mono217 (f : Pair217 → Nat) {E F : List Pair217}
    (hs : E ⊆ F) : (labels217 f E).length ≤ (labels217 f F).length := by
  apply count_subset217 (nodup_labels217 f E)
  intro z hz
  obtain ⟨x, hx, he⟩ := mem_labels217.mp hz
  exact mem_labels217.mpr ⟨x, hs hx, he⟩

private theorem labels_add217 (f : Pair217 → Nat) (x : Pair217) (E : List Pair217) :
    (labels217 f (x :: E)).length ≤ (labels217 f E).length + 1 := by
  simp only [labels217]
  split <;> simp

private theorem labels_old217 (f : Pair217 → Nat) {x y : Pair217} {E : List Pair217}
    (hy : y ∈ E) (he : f y = f x) :
    (labels217 f (x :: E)).length = (labels217 f E).length := by
  have hx : f x ∈ labels217 f E := mem_labels217.mpr ⟨y, hy, he⟩
  simp [labels217, hx]

/-- From a linked pair outside the partial list, recover the first step out. -/
private theorem crossing217 {E P : List Pair217} {x y : Pair217}
    (hx : x ∈ P) (link : Link217 E x y) (hy : y ∉ P) :
    ∃ u ∈ P, ∃ v ∈ E, v ∉ P ∧ (u.1 = v.1 ∨ u.2 = v.2) := by
  induction link with
  | refl => exact False.elim (hy hx)
  | @step u v _ hv same ih =>
    by_cases hu : u ∈ P
    · exact ⟨u, hu, v, hv, hy, same⟩
    · exact ih hu

/-- Grow any nonempty connected prefix one edge at a time. The length
of the original list supplies fuel. No spanning order is assumed. -/
private theorem grow217 (E : List Pair217) (hc : Connected217 E)
    (P : List Pair217) (fuel : Nat) (hf : E.length ≤ P.length + fuel)
    (hs : P ⊆ E) (hd : P.Nodup) (hw : ∃ x, x ∈ P)
    (cnt : (left217 P).length + (right217 P).length ≤ P.length + 1) :
    (left217 E).length + (right217 E).length ≤ E.length + 1 := by
  induction fuel generalizing P with
  | _ =>
    by_cases missing : ∃ y ∈ E, y ∉ P
    · obtain ⟨x, hx⟩ := hw
      obtain ⟨y, hy, hy'⟩ := missing
      obtain ⟨u, hu, v, hv, hv', same⟩ := crossing217 hx (hc x (hs hx) y hy) hy'
      have hs' : v :: P ⊆ E := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hv
        · exact hs hz
      have hd' : (v :: P).Nodup := List.nodup_cons.mpr ⟨hv', hd⟩
      have hlen := count_subset217 hd' hs'
      have cnt' : (left217 (v :: P)).length + (right217 (v :: P)).length ≤
          (v :: P).length + 1 := by
        unfold left217 right217 at cnt ⊢
        rw [List.length_cons]
        rcases same with l | r
        · rw [labels_old217 Prod.fst hu l]
          have := labels_add217 Prod.snd v P
          omega
        · rw [labels_old217 Prod.snd hu r]
          have := labels_add217 Prod.fst v P
          omega
      first
      | rw [List.length_cons] at hlen; omega
      | rename_i n ih
        exact ih (v :: P) (by rw [List.length_cons]; omega) hs' hd' ⟨v, by simp⟩ cnt'
    · have back : E ⊆ P := by
        intro y hy
        by_cases h : y ∈ P
        · exact h
        · exact False.elim (missing ⟨y, hy, h⟩)
      have h1 := labels_mono217 Prod.fst back
      have h2 := labels_mono217 Prod.snd back
      have h3 := count_subset217 hd hs
      unfold left217 right217 at cnt ⊢
      omega

private def rectangle217 (L R : List Nat) : List Pair217 :=
  L.flatMap (fun i => R.map (fun j => (i,j)))

private theorem rectangle_length217 (L R : List Nat) :
    (rectangle217 L R).length = L.length * R.length := by
  induction L with
  | nil => simp [rectangle217]
  | cons i L ih =>
    unfold rectangle217 at *
    simp [ih, Nat.add_mul, Nat.add_comm]

private theorem mem_rectangle217 {L R : List Nat} {x : Pair217} :
    x ∈ rectangle217 L R ↔ x.1 ∈ L ∧ x.2 ∈ R := by
  constructor
  · intro h
    obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
    exact ⟨hi, hj⟩
  · rintro ⟨hi, hj⟩
    exact List.mem_flatMap.mpr ⟨x.1, hi, List.mem_map.mpr ⟨x.2, hj, rfl⟩⟩

/-- The two one-component inequalities, with counts at reached labels. -/
theorem component_bounds217 (E : List Pair217) (hne : E ≠ []) (hd : E.Nodup)
    (hc : Connected217 E) :
    0 < (left217 E).length ∧ 0 < (right217 E).length ∧
    (left217 E).length + (right217 E).length ≤ E.length + 1 ∧
    E.length ≤ (left217 E).length * (right217 E).length := by
  obtain ⟨x, hx⟩ : ∃ x, x ∈ E := by cases E <;> simp_all
  refine ⟨List.length_pos_of_mem (mem_left217.mpr ⟨x,hx,rfl⟩),
    List.length_pos_of_mem (mem_right217.mpr ⟨x,hx,rfl⟩), ?_, ?_⟩
  · exact grow217 E hc [x] E.length (by omega) (by simpa using hx)
        (by simp) ⟨x, by simp⟩ (by simp [left217,right217,labels217])
  · rw [← rectangle_length217]
    apply count_subset217 hd
    intro y hy
    exact mem_rectangle217.mpr
      ⟨mem_left217.mpr ⟨y,hy,rfl⟩, mem_right217.mpr ⟨y,hy,rfl⟩⟩

private theorem rectangle_nodup217 {L R : List Nat} (hl : L.Nodup) (hr : R.Nodup) :
    (rectangle217 L R).Nodup := by
  induction L with
  | nil => simp [rectangle217]
  | cons i L ih =>
    obtain ⟨fresh, ht⟩ := List.nodup_cons.mp hl
    change ((R.map (fun j => (i, j))) ++ rectangle217 L R).Nodup
    apply List.pairwise_append.mpr
    refine ⟨?_, ih ht, ?_⟩
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (by intro j k h; simp [h]) hr
    · intro x hx y hy he
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      subst y
      exact fresh (mem_rectangle217.mp hy).1

private theorem positive_range217 (n : Nat) : 0 ∉ List.range' 1 n := by
  simp [List.mem_range']
  omega

/-- The first row and first column cover all labels and meet at (0,0).
All additional entries lie strictly away from both axes. -/
private def grid217 (L R : List Nat) (n : Nat) : List Pair217 :=
  rectangle217 (0 :: L) [0] ++
  (rectangle217 [0] R ++ (rectangle217 L R).take n)

private theorem grid_nodup217 {L R : List Nat} (hl : (0 :: L).Nodup)
    (hr : (0 :: R).Nodup) (n : Nat) : (grid217 L R n).Nodup := by
  obtain ⟨freshL, hL⟩ := List.nodup_cons.mp hl
  obtain ⟨freshR, hR⟩ := List.nodup_cons.mp hr
  apply List.pairwise_append.mpr
  refine ⟨rectangle_nodup217 hl (by simp), ?_, ?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨rectangle_nodup217 (by simp) hR, (List.take_sublist _ _).nodup
      (rectangle_nodup217 hL hR), ?_⟩
    intro x hx y hy he
    subst y
    have e : x.1 = 0 := List.mem_singleton.mp (mem_rectangle217.mp hx).1
    exact freshL (e ▸ (mem_rectangle217.mp (List.mem_of_mem_take hy)).1 : 0 ∈ L)
  · intro x hx y hy he
    subst y
    have e : x.2 = 0 := List.mem_singleton.mp (mem_rectangle217.mp hx).2
    have m : x.2 ∈ R := by
      rcases List.mem_append.mp hy with h | h
      · exact (mem_rectangle217.mp h).2
      · exact (mem_rectangle217.mp (List.mem_of_mem_take h)).2
    exact freshR (e ▸ m)

private theorem grid_axes217 (L R : List Nat) (n : Nat) :
    (∀ x ∈ grid217 L R n, x.1 ∈ 0 :: L ∧ x.2 ∈ 0 :: R) ∧
    (∀ i ∈ 0 :: L, (i, 0) ∈ grid217 L R n) ∧
    (∀ j ∈ 0 :: R, (0, j) ∈ grid217 L R n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with ax | more
    · obtain ⟨h1, h2⟩ := mem_rectangle217.mp ax
      exact ⟨h1, List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h2))⟩
    · rcases List.mem_append.mp more with ax | inn
      · obtain ⟨h1, h2⟩ := mem_rectangle217.mp ax
        exact ⟨List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h1)),
          List.mem_cons_of_mem _ h2⟩
      · obtain ⟨h1, h2⟩ := mem_rectangle217.mp (List.mem_of_mem_take inn)
        exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
  · intro i hi
    exact List.mem_append.mpr (Or.inl (mem_rectangle217.mpr ⟨hi, by simp⟩))
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact List.mem_append.mpr (Or.inl (mem_rectangle217.mpr ⟨by simp, by simp⟩))
    · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr
        (Or.inl (mem_rectangle217.mpr ⟨by simp, hj⟩))))

/-- Every integer between the two component bounds is realized. The
parameters r and s count labels *in addition to* the first on each side. -/
theorem component_interval217 (r s k : Nat) (lo : r+s+1 ≤ k)
    (hi : k ≤ (r+1)*(s+1)) :
    ∃ E : List Pair217, E ≠ [] ∧ E.Nodup ∧ Connected217 E ∧
      (left217 E).length = r+1 ∧ (right217 E).length = s+1 ∧ E.length = k := by
  let L := List.range' 1 r
  let R := List.range' 1 s
  let n := k - (r+s+1)
  let E := grid217 L R n
  have hl : (0 :: L).Nodup := List.nodup_cons.mpr
    ⟨positive_range217 _, List.nodup_range'⟩
  have hr : (0 :: R).Nodup := List.nodup_cons.mpr
    ⟨positive_range217 _, List.nodup_range'⟩
  have hll : (0 :: L).length = r+1 := by simp [L]
  have hrr : (0 :: R).length = s+1 := by simp [R]
  obtain ⟨domain, first, second⟩ := grid_axes217 L R n
  have origin : (0,0) ∈ E := first 0 (by simp)
  refine ⟨E, List.ne_nil_of_mem origin, grid_nodup217 hl hr n, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    have start : Link217 E x (x.1, 0) :=
      .step .refl (first x.1 (domain x hx).1) (Or.inl rfl)
    have mid : Link217 E x (0, 0) := .step start origin (Or.inr rfl)
    have last : Link217 E x (0, y.2) :=
      .step mid (second y.2 (domain y hy).2) (Or.inl rfl)
    exact .step last hy (Or.inr rfl)
  · rw [← hll]
    apply Nat.le_antisymm
    · apply count_subset217 (nodup_left217 E)
      intro i hi
      obtain ⟨x, hx, rfl⟩ := mem_left217.mp hi
      exact (domain x hx).1
    · apply count_subset217 hl
      intro i hi
      exact mem_left217.mpr ⟨(i,0), first i hi, rfl⟩
  · rw [← hrr]
    apply Nat.le_antisymm
    · apply count_subset217 (nodup_right217 E)
      intro j hj
      obtain ⟨x, hx, rfl⟩ := mem_right217.mp hj
      exact (domain x hx).2
    · apply count_subset217 hr
      intro j hj
      exact mem_right217.mpr ⟨(0,j), second j hj, rfl⟩
  · have bound : n ≤ r*s := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hi
      unfold n
      omega
    simp only [E, grid217, List.length_append, List.length_take, rectangle_length217,
      List.length_cons, List.length_nil, L, R, List.length_range', Nat.one_mul,
      Nat.mul_one, Nat.min_eq_left bound]
    unfold n
    omega

theorem component_min217 (r s : Nat) :
    ∃ E : List Pair217, E ≠ [] ∧ E.Nodup ∧ Connected217 E ∧
      (left217 E).length = r+1 ∧ (right217 E).length = s+1 ∧ E.length = r+s+1 := by
  apply component_interval217 r s _ (Nat.le_refl _)
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

theorem component_max217 (r s : Nat) :
    ∃ E : List Pair217, E ≠ [] ∧ E.Nodup ∧ Connected217 E ∧
      (left217 E).length = r+1 ∧ (right217 E).length = s+1 ∧ E.length = (r+1)*(s+1) := by
  apply component_interval217 r s _ _ (Nat.le_refl _)
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

end R2D.Addendum217
