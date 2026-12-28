/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
Hall's theorem for two finite lists of occurrences with equal totals.
A repeated label represents separate copies. A pairing is a list of
permitted pairs that uses both lists in full, up to permutation.
The induction splits at a tight proper subset when one exists.
-/
namespace R2D231.Hall

variable {A B : Type} {R : A → B → Prop}
variable {xs x₁ x₂ : List A} {ys y₁ y₂ : List B}

def Pairing (R : A → B → Prop) (xs : List A) (ys : List B) : Prop :=
  ∃ pairs : List (A × B), (pairs.map Prod.fst).Perm xs ∧
    (pairs.map Prod.snd).Perm ys ∧ ∀ e ∈ pairs, R e.1 e.2

def DisjointEdges (R : A → B → Prop) (xs : List A) (ys : List B) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, ¬ R x y

/-- If a has no edge into d, all of a must fit into c. The lists a and
    b may contain different copies of the same label, and so may c and d. -/
def Cuts (R : A → B → Prop) (xs : List A) (ys : List B) : Prop :=
  ∀ a b c d, xs.Perm (a ++ b) → ys.Perm (c ++ d) →
    DisjointEdges R a d → a.length ≤ c.length

def Tight (R : A → B → Prop) (xs : List A) (ys : List B) : Prop :=
  ∃ a b c d, xs.Perm (a ++ b) ∧ ys.Perm (c ++ d) ∧
    DisjointEdges R a d ∧ a.length = c.length ∧ 0 < a.length ∧ 0 < b.length

theorem combine (left : Pairing R x₁ y₁) (right : Pairing R x₂ y₂)
    (px : xs.Perm (x₁ ++ x₂)) (py : ys.Perm (y₁ ++ y₂)) : Pairing R xs ys := by
  obtain ⟨s,hx,hy,hs⟩ := left
  obtain ⟨t,kx,ky,ht⟩ := right
  refine ⟨s ++ t,?_,?_,List.forall_mem_append.mpr ⟨hs,ht⟩⟩
  · rw [List.map_append]
    exact (hx.append kx).trans px.symm
  · rw [List.map_append]
    exact (hy.append ky).trans py.symm

theorem split_cuts (h : Cuts R xs ys) (px : xs.Perm (x₁ ++ x₂))
    (py : ys.Perm (y₁ ++ y₂)) (none : DisjointEdges R x₁ y₂)
    (eq : x₁.length = y₁.length) : Cuts R x₁ y₁ ∧ Cuts R x₂ y₂ := by
  constructor
  · intro a b c d p q no
    have u := px.trans (p.append_right x₂)
    have v := py.trans (q.append_right y₂)
    rw [List.append_assoc] at u v
    apply h _ _ _ _ u v
    intro x hx y hy
    rcases List.mem_append.mp hy with e | e
    · exact no x hx y e
    · exact none x (p.mem_iff.mpr (List.mem_append.mpr (.inl hx))) y e
  · intro a b c d p q no
    have u := px.trans (p.append_left x₁)
    have v := py.trans (q.append_left y₁)
    rw [← List.append_assoc] at u v
    have k := h _ _ _ _ u v (by
      intro x hx y hy
      rcases List.mem_append.mp hx with e | e
      · exact none x e y (q.mem_iff.mpr (List.mem_append.mpr (.inr hy)))
      · exact no x e y hy)
    rw [List.length_append,List.length_append] at k
    omega

theorem choose_edge {x : A} (h : Cuts R (x :: xs) ys) : ∃ y ∈ ys, R x y := by
  apply Classical.byContradiction
  intro absent
  have none : DisjointEdges R [x] ys := by
    intro a ha b hb e
    rw [List.mem_singleton] at ha
    exact absent ⟨b,hb,ha ▸ e⟩
  exact Nat.not_succ_le_zero 0 (h [x] xs [] ys (.refl _) (.refl _) none)

/-- With no proper nonempty tight subset, deleting one row occurrence
    and one column occurrence preserves the cut inequalities. -/
theorem delete_pair {x : A} {y : B} (h : Cuts R (x :: xs) ys)
    (loose : ¬ Tight R (x :: xs) ys) (py : ys.Perm (y :: y₂)) :
    Cuts R xs y₂ := by
  intro a b c d p q no
  have u : (x :: xs).Perm (a ++ x :: b) := (p.cons x).trans List.perm_middle.symm
  have v : ys.Perm ((y :: c) ++ d) := py.trans (q.cons y)
  have k := h _ _ _ _ u v no
  rw [List.length_cons] at k
  apply Classical.byContradiction
  intro tooMany
  exact loose ⟨a,x :: b,y :: c,d,u,v,no,by rw [List.length_cons]; omega,
    by omega,by simp⟩

theorem pairing_of_cuts {xs : List A} {ys : List B} (h : Cuts R xs ys) (eq : xs.length = ys.length) :
    Pairing R xs ys := by
  classical
  by_cases tight : Tight R xs ys
  · obtain ⟨a,b,c,d,px,py,no,e,pa,pb⟩ := tight
    obtain ⟨left,right⟩ := split_cuts h px py no e
    have lx := px.length_eq
    have ly := py.length_eq
    rw [List.length_append] at lx ly
    exact combine (pairing_of_cuts left e) (pairing_of_cuts right (by omega)) px py
  · cases xs with
    | nil =>
      have z : ys = [] := List.length_eq_zero_iff.mp eq.symm
      subst ys
      exact ⟨[],.nil,.nil,by simp⟩
    | cons x xs =>
      obtain ⟨y,hy,e⟩ := choose_edge h
      have py := List.perm_cons_erase hy
      have tails := delete_pair h tight py
      have len := py.length_eq
      rw [List.length_cons] at eq len
      have rest := pairing_of_cuts tails (by omega)
      have first : Pairing R [x] [y] := ⟨[(x,y)],.refl _,.refl _,by simpa using e⟩
      exact combine first rest (.refl _) py
termination_by xs.length
decreasing_by
  all_goals subst_vars
  all_goals simp only [List.length_cons,List.length_append] at * <;> omega

/-- The neighbors of the selected row labels among the available columns. -/
noncomputable def neighbor (R : A → B → Prop) (xs : List A)
    (p : A → Bool) (y : B) : Bool := by
  classical
  exact decide (∃ x ∈ xs, p x = true ∧ R x y)

theorem neighbor_iff {p : A → Bool} {y : B} :
    neighbor R xs p y = true ↔ ∃ x ∈ xs, p x = true ∧ R x y := by
  classical
  simp [neighbor]

def Coverage (R : A → B → Prop) (xs : List A) (ys : List B) : Prop :=
  ∀ p : A → Bool, xs.countP p ≤ ys.countP (neighbor R xs p)

theorem count_monotone {p q : A → Bool}
    (cover : ∀ x ∈ xs, p x = true → q x = true) :
    xs.countP p ≤ xs.countP q := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have tail := ih (fun a e => cover a (List.mem_cons_of_mem _ e))
    have head := cover x (List.mem_cons_self ..)
    rw [List.countP_cons,List.countP_cons]
    by_cases h : p x = true
    · rw [if_pos h,if_pos (head h)]
      omega
    · rw [if_neg h]
      omega

theorem coverage_of_pairing (h : Pairing R xs ys) :
    xs.length = ys.length ∧ Coverage R xs ys := by
  obtain ⟨pairs,px,py,allowed⟩ := h
  constructor
  · have a := px.length_eq
    have b := py.length_eq
    rw [List.length_map] at a b
    exact a.symm.trans b
  · intro p
    rw [← px.countP_eq p,← py.countP_eq (neighbor R xs p),List.countP_map,List.countP_map]
    apply count_monotone
    intro e he pe
    have hx : e.1 ∈ xs := px.mem_iff.mp (List.mem_map.mpr ⟨e,he,rfl⟩)
    exact neighbor_iff.mpr ⟨e.1,hx,pe,allowed e he⟩

/-- A cut can split identical copies. Selecting every occurrence of each
    represented row label only enlarges the demand and adds no neighbors. -/
theorem cuts_of_coverage (h : Coverage R xs ys) : Cuts R xs ys := by
  classical
  intro a b c d px py no
  let p := fun x => decide (x ∈ a)
  have full : a.countP p = a.length :=
    List.countP_eq_length.mpr fun _ ha => decide_eq_true ha
  have empty : d.countP (neighbor R xs p) = 0 := by
    apply List.countP_eq_zero.mpr
    intro y hy hit
    obtain ⟨x,_,selected,edge⟩ := neighbor_iff.mp hit
    exact no x (of_decide_eq_true selected) y hy edge
  have bound := h p
  rw [px.countP_eq p,py.countP_eq (neighbor R xs p),
    List.countP_append,List.countP_append,full,empty] at bound
  have := List.countP_le_length (l := c) (p := neighbor R xs p)
  omega

/-- Finite Hall theorem, in the balanced form. -/
theorem marriage : Pairing R xs ys ↔ xs.length = ys.length ∧ Coverage R xs ys :=
  ⟨coverage_of_pairing,fun h => pairing_of_cuts (cuts_of_coverage h.2) h.1⟩

def copies (u : Nat) (xs : List A) := xs.flatMap (List.replicate u)

theorem length_copies (u : Nat) (xs : List A) :
    (copies u xs).length = u * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (List.replicate u x ++ copies u xs).length = u * (xs.length + 1)
    rw [List.length_append,List.length_replicate,ih,Nat.mul_succ,Nat.add_comm]

theorem selected_copies (u : Nat) (xs : List A) (p : A → Bool) :
    (copies u xs).countP p = u * xs.countP p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (List.replicate u x ++ copies u xs).countP p = u * (x :: xs).countP p
    rw [List.countP_append,List.countP_replicate,ih,List.countP_cons,Nat.mul_add]
    by_cases hp : p x = true <;> simp [hp,Nat.add_comm]

theorem copy_membership {x : A} {u : Nat} (pos : 0 < u) :
    x ∈ copies u xs ↔ x ∈ xs := by
  rw [copies,List.mem_flatMap]
  constructor
  · rintro ⟨a,ha,h⟩
    exact (List.mem_replicate.mp h).2.symm ▸ ha
  · intro h
    exact ⟨x,h,List.mem_replicate.mpr ⟨Nat.ne_of_gt pos,rfl⟩⟩

theorem same_neighbors {u : Nat} (pos : 0 < u) (p : A → Bool) :
    neighbor R (copies u xs) p = neighbor R xs p := by
  funext y
  apply Bool.eq_iff_iff.mpr
  simp only [neighbor_iff,copy_membership pos]

/-- The unexpanded inequalities on labels. The label lists are normally
    enumerations without repetitions. -/
def Weighted (R : A → B → Prop) (xs : List A) (ys : List B) (u v : Nat) : Prop :=
  ∀ p : A → Bool, u * xs.countP p ≤ v * ys.countP (neighbor R xs p)

theorem copy_coverage (u v : Nat) :
    Coverage R (copies u xs) (copies v ys) ↔ Weighted R xs ys u v := by
  unfold Coverage Weighted
  by_cases hu : u = 0
  · simp [hu,selected_copies]
  · simp only [selected_copies,same_neighbors (Nat.pos_of_ne_zero hu)]

/-- Whole occurrence counts, equal total and the weighted neighborhood
    inequalities are exactly the conditions for an exhaustive pairing. -/
theorem repeated_marriage (u v : Nat) :
    Pairing R (copies u xs) (copies v ys) ↔
    u * xs.length = v * ys.length ∧ Weighted R xs ys u v := by
  rw [marriage,length_copies,length_copies,copy_coverage]

/- The matrix statement. The two lists here enumerate the labels.
   An entry is an unrestricted nonnegative whole number on an allowed pair. -/
def total (xs : List A) (f : A → Nat) := (xs.map f).sum

def Realized (R : A → B → Prop) (xs : List A) (ys : List B) (u v : Nat) : Prop :=
  ∃ M : A → B → Nat, (∀ x ∈ xs, total ys (M x) = u) ∧
    (∀ y ∈ ys, total xs (fun x => M x y) = v) ∧
    (∀ x y, 0 < M x y → R x y)

theorem total_congr {f g : A → Nat} (h : ∀ a ∈ xs, f a = g a) :
    total xs f = total xs g := by
  unfold total
  rw [List.map_congr_left h]

theorem total_mono {f g : A → Nat} (h : ∀ a ∈ xs, f a ≤ g a) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem total_add (xs : List A) (f g : A → Nat) :
    total xs (fun a => f a + g a) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem total_const (xs : List A) (k : Nat) :
    total xs (fun _ => k) = k * xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at ih ⊢
    omega

theorem total_swap (xs : List A) (ys : List B) (M : A → B → Nat) :
    total xs (fun i => total ys (M i)) =
    total ys (fun j => total xs (fun i => M i j)) := by
  induction xs with
  | nil =>
    change 0 = total ys (fun _ => 0)
    rw [total_const,Nat.zero_mul]
  | cons a xs ih =>
    change total ys (M a) + total xs (fun i => total ys (M i)) =
      total ys (fun j => M a j + total xs (fun i => M i j))
    rw [total_add,ih]

theorem selected_margin {M : A → B → Nat} {u : Nat} (p : A → Bool)
    (rows : ∀ x ∈ xs, total ys (M x) = u) :
    total xs (fun x => total ys (fun y => if p x then M x y else 0)) =
      u * xs.countP p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have t := ih (fun a ha => rows a (List.mem_cons_of_mem _ ha))
    have e := rows x (List.mem_cons_self ..)
    change total ys (fun y => if p x then M x y else 0) +
      total xs (fun a => total ys (fun y => if p a then M a y else 0)) =
      u * (x :: xs).countP p
    rw [t,List.countP_cons,Nat.mul_add]
    by_cases h : p x = true
    · simp only [h,if_true,Nat.mul_one]
      rw [Nat.add_comm]
      exact congrArg (fun n => u * xs.countP p + n) e
    · simp [h,total_const]

theorem weighted_of_matrix {u v : Nat} (h : Realized R xs ys u v) :
    u * xs.length = v * ys.length ∧ Weighted R xs ys u v := by
  obtain ⟨M,rows,cols,ok⟩ := h
  constructor
  · have e := total_swap xs ys M
    rw [total_congr rows,total_congr cols,total_const,total_const] at e
    exact e
  · intro p
    let q := neighbor R xs p
    rw [← selected_margin p rows,
      ← selected_margin (M := fun y x => M x y) q cols,
      total_swap ys xs (fun y x => if q y then M x y else 0)]
    apply total_mono
    intro x hx
    apply total_mono
    intro y _
    by_cases hit : p x = true
    · by_cases pos : 0 < M x y
      · have e : q y = true := neighbor_iff.mpr ⟨x,hx,hit,ok x y pos⟩
        rw [if_pos hit,if_pos e]
        exact Nat.le_refl _
      · simp [Nat.eq_zero_of_not_pos pos]
    · rw [if_neg hit]
      exact Nat.zero_le _

theorem count_once [DecidableEq A] {a : A} (nd : xs.Nodup) (mem : a ∈ xs) :
    xs.count a = 1 := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with e | m
    · subst a
      rw [List.count_cons_self,List.count_eq_zero.mpr fresh]
    · rw [List.count_cons_of_ne (by rintro rfl; exact fresh m)]
      exact ih tail m

theorem copies_count [DecidableEq A] (u : Nat) {a : A} (nd : xs.Nodup)
    (mem : a ∈ xs) : (copies u xs).count a = u := by
  rw [List.count_eq_countP,selected_copies,← List.count_eq_countP,
    count_once nd mem,Nat.mul_one]

theorem copy_origin {u : Nat} {a : A} (mem : a ∈ copies u xs) : a ∈ xs := by
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp mem
  exact (List.mem_replicate.mp h).2.symm ▸ hx

theorem count_as_sum [DecidableEq A] (xs : List A) (a : A) :
    total xs (fun x => if x = a then 1 else 0) = xs.count a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (if x = a then 1 else 0) + total xs (fun y => if y = a then 1 else 0) =
      (x :: xs).count a
    rw [ih,List.count_cons,Nat.add_comm]
    simp only [beq_iff_eq]

theorem pair_margin {E : Type} [DecidableEq A] [DecidableEq B]
    (pairs : List E) (left : E → A) (right : E → B) (a : A)
    (nd : ys.Nodup) (allRight : ∀ e ∈ pairs, right e ∈ ys) :
    total ys (fun y => total pairs (fun e =>
      if left e = a ∧ right e = y then 1 else 0)) =
    (pairs.map left).count a := by
  rw [total_swap ys pairs (fun y e => if left e = a ∧ right e = y then 1 else 0),
      ← count_as_sum]
  unfold total
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  change total ys (fun y => if left e = a ∧ right e = y then 1 else 0) =
    (if left e = a then 1 else 0)
  by_cases t : left e = a
  · rw [if_pos t]
    calc
      _ = total ys (fun y => if y = right e then 1 else 0) := by
        apply total_congr
        intro y _
        simp [t,eq_comm]
      _ = 1 := by rw [count_as_sum,count_once nd (allRight e he)]
  · simp only [t,false_and,if_false,total_const,Nat.zero_mul]

theorem matrix_of_pairing {u v : Nat} (dx : xs.Nodup) (dy : ys.Nodup)
    (h : Pairing R (copies u xs) (copies v ys)) : Realized R xs ys u v := by
  classical
  obtain ⟨pairs,px,py,ok⟩ := h
  have allLeft : ∀ e ∈ pairs, e.1 ∈ xs := fun e he =>
    copy_origin (px.mem_iff.mp (List.mem_map.mpr ⟨e,he,rfl⟩))
  have allRight : ∀ e ∈ pairs, e.2 ∈ ys := fun e he =>
    copy_origin (py.mem_iff.mp (List.mem_map.mpr ⟨e,he,rfl⟩))
  let M (x : A) (y : B) := total pairs (fun e => if e.1 = x ∧ e.2 = y then 1 else 0)
  refine ⟨M,?_,?_,?_⟩
  · intro x hx
    exact (pair_margin pairs Prod.fst Prod.snd x dy allRight).trans
      ((px.count_eq x).trans (copies_count u dx hx))
  · intro y hy
    calc
      _ = total xs (fun x => total pairs (fun e =>
          if e.2 = y ∧ e.1 = x then 1 else 0)) := by
        apply total_congr
        intro x _
        apply total_congr
        intro e _
        simp [and_comm]
      _ = (pairs.map Prod.snd).count y := pair_margin pairs Prod.snd Prod.fst y dx allLeft
      _ = v := (py.count_eq y).trans (copies_count v dy hy)
  · intro x y pos
    apply Classical.byContradiction
    intro bad
    have zero : M x y = total pairs (fun _ => 0) := by
      apply total_congr
      intro e he
      apply if_neg
      rintro ⟨rfl,rfl⟩
      exact bad (ok e he)
    rw [zero,total_const,Nat.zero_mul] at pos
    exact Nat.lt_irrefl _ pos

/-- Hall's theorem with repeated labels, in matrix form. The set of
    permitted positions may already exclude disagreements of answers. -/
theorem uniform_matrix (dx : xs.Nodup) (dy : ys.Nodup) (u v : Nat) :
    Realized R xs ys u v ↔
    u * xs.length = v * ys.length ∧ Weighted R xs ys u v :=
  ⟨weighted_of_matrix,fun h => matrix_of_pairing dx dy ((repeated_marriage u v).mpr h)⟩

theorem separated_block {u v : Nat} (h : Realized R (x₁ ++ x₂) (y₁ ++ y₂) u v)
    (none : DisjointEdges R x₁ y₂) : u * x₁.length ≤ v * y₁.length := by
  have pair := (repeated_marriage u v).mpr (weighted_of_matrix h)
  have cuts := cuts_of_coverage (coverage_of_pairing pair).2
  have no : DisjointEdges R (copies u x₁) (copies v y₂) :=
    fun x hx y hy => none x (copy_origin hx) y (copy_origin hy)
  rw [← length_copies,← length_copies]
  exact cuts _ (copies u x₂) (copies v y₁) _ (by simp [copies]) (by simp [copies]) no

/-- Four rows of weight one, with three confined to the first column.
    Equal totals at v = 2 fail the cut. Larger uniform margins leave
    unfilled positions and fail the total. -/
theorem four_rows_obstruction (v : Nat) :
    ¬ Realized (fun x y : Nat => x = 3 ∨ y = 0) [0,1,2,3] [0,1] 1 v := by
  intro h
  have e := (weighted_of_matrix h).1
  have b := separated_block (x₁ := [0,1,2]) (x₂ := [3]) (y₁ := [0]) (y₂ := [1])
    h (by unfold DisjointEdges; decide)
  simp only [List.length_cons,List.length_nil,Nat.mul_one,Nat.one_mul] at e b
  omega

end R2D231.Hall
