/-
Copyright (c) 2026 Josh E. Baker. All rights reserved.
R²D Addendum 217. From an unsorted table of admitted pairs to its actual counts.
-/
import R2D.Bounds217
import R2D.Components217
import R2D.Readings217

namespace R2D.Addendum217

/-- A label exactly identifies the connected class of an admitted pair. -/
def Classifies217 (E : List Pair217) (s : Pair217 → Nat) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, s x = s y ↔ Link217 E x y

private theorem follow217 {E : List Pair217} {x y z : Pair217}
    (p : Link217 E x y) (q : Link217 E y z) : Link217 E x z := by
  induction q with
  | refl => exact p
  | step _ hm he ih => exact .step ih hm he

private theorem endpoint217 {E : List Pair217} {x y : Pair217}
    (hx : x ∈ E) (p : Link217 E x y) : y ∈ E := by
  cases p with
  | refl => exact hx
  | step _ hm _ => exact hm

private theorem reverse217 {E : List Pair217} {x y : Pair217}
    (hx : x ∈ E) (p : Link217 E x y) : Link217 E y x := by
  induction p with
  | refl => exact .refl
  | step prev _ e ih =>
    exact follow217 (.step .refl (endpoint217 hx prev) (e.imp Eq.symm Eq.symm)) ih

private theorem index_eq217 {E : List Pair217} {x y : Pair217}
    (hx : x ∈ E) (hy : y ∈ E) (e : E.idxOf x = E.idxOf y) : x = y := by
  induction E with
  | nil => simp at hx
  | cons z zs ih =>
    by_cases ex : z = x
    · by_cases ey : z = y
      · exact ex.symm.trans ey
      · simp [List.idxOf_cons, ← ex, show (z == y) = false from beq_eq_false_iff_ne.mpr ey] at e
    · by_cases ey : z = y
      · simp [List.idxOf_cons, ← ey, show (z == x) = false from beq_eq_false_iff_ne.mpr ex] at e
      · simp [List.idxOf_cons, show (z == x) = false from beq_eq_false_iff_ne.mpr ex, show (z == y) = false from beq_eq_false_iff_ne.mpr ey] at e
        exact ih ((List.mem_cons.mp hx).resolve_left (Ne.symm ex))
          ((List.mem_cons.mp hy).resolve_left (Ne.symm ey)) e

private noncomputable def choosePair217 (p : Pair217 → Prop) : Pair217 := by
  classical
  exact if h : ∃ z, p z then Classical.choose h else (0,0)

private theorem chosen217 {p : Pair217 → Prop} (w : ∃ z, p z) :
    p (choosePair217 p) := by
  classical
  rw [choosePair217,dif_pos w]
  exact Classical.choose_spec w

/-- Number a common class by the index of a representative in the table. -/
noncomputable def tag217 (E : List Pair217) (x : Pair217) : Nat :=
  E.idxOf (choosePair217 (Link217 E x))

theorem tag_correct217 (E : List Pair217) : Classifies217 E (tag217 E) := by
  intro x hx y hy
  constructor
  · intro e
    have p := chosen217 (p := Link217 E x) ⟨x,.refl⟩
    have q := chosen217 (p := Link217 E y) ⟨y,.refl⟩
    have t := index_eq217 (endpoint217 hx p) (endpoint217 hy q) e
    exact follow217 (t ▸ p : Link217 E x (choosePair217 (Link217 E y))) (reverse217 hy q)
  · intro p
    have same : Link217 E x = Link217 E y := by
      funext z
      exact propext ⟨follow217 (reverse217 hx p),follow217 p⟩
    unfold tag217
    rw [same]

/-- Repeating an admitted report pair does not create a new common class.
The comparison domain X need not be finite. Only the image is enumerated. -/
theorem link_chain217 {X : Type} (h a : X → Nat) (E : List Pair217)
    (image : ∀ p, p ∈ E ↔ ∃ x, (h x,a x) = p) (x y : X) :
    Link217 E (h x,a x) (h y,a y) ↔ Chain h a x y := by
  constructor
  · intro w
    have lift : ∀ z, Link217 E (h x,a x) z → ∃ v, (h v,a v) = z ∧ Chain h a x v := by
      intro z p
      induction p with
      | refl => exact ⟨x,rfl,.start⟩
      | step _ hz dup ih =>
        obtain ⟨v,rfl,prev⟩ := ih
        obtain ⟨u,rfl⟩ := (image _).mp hz
        exact ⟨u,rfl,.step prev dup⟩
    obtain ⟨v,e,p⟩ := lift _ w
    exact .step p (.inl (congrArg Prod.fst e))
  · intro w
    induction w with
    | start => exact .refl
    | @step _ z _ dup ih => exact .step ih ((image _).mpr ⟨z,rfl⟩) dup

private theorem union_count217 {α : Type} [DecidableEq α] (E F G : List α)
    (de : E.Nodup) (df : F.Nodup) (dg : G.Nodup)
    (all : ∀ x, x ∈ E ↔ x ∈ F ∨ x ∈ G)
    (disj : ∀ x ∈ F, ∀ y ∈ G, x ≠ y) : E.length = F.length + G.length := by
  have dd : (F ++ G).Nodup := List.pairwise_append.mpr ⟨df,dg,disj⟩
  have left : E ⊆ F ++ G := fun _ hx => List.mem_append.mpr ((all _).mp hx)
  have right : F ++ G ⊆ E := fun _ hx => (all _).mpr (List.mem_append.mp hx)
  have eq := Nat.le_antisymm (count_subset217 de left) (count_subset217 dd right)
  exact eq.trans (List.length_append)

private theorem split_labels217 (f : Pair217 → Nat) {E F G : List Pair217}
    (all : ∀ x, x ∈ E ↔ x ∈ F ∨ x ∈ G)
    (disj : ∀ x ∈ F, ∀ y ∈ G, f x ≠ f y) :
    (labels217 f E).length = (labels217 f F).length + (labels217 f G).length := by
  apply union_count217 _ _ _ (nodup_labels217 _ _) (nodup_labels217 _ _) (nodup_labels217 _ _)
  · intro k
    simp only [mem_labels217]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ((all x).mp hx).imp (fun p => ⟨x,p,rfl⟩) (fun p => ⟨x,p,rfl⟩)
    · rintro (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
      · exact ⟨x,(all x).mpr (.inl hx),rfl⟩
      · exact ⟨x,(all x).mpr (.inr hx),rfl⟩
  · intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_labels217.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_labels217.mp hy
    exact disj u hu v hv

private theorem lift_link217 {E F : List Pair217} {x y : Pair217}
    (sub : F ⊆ E) (l : Link217 F x y) : Link217 E x y := by
  induction l with
  | refl => exact .refl
  | step _ hm e ih => exact .step ih (sub hm) e

private theorem restrict_link217 {E F : List Pair217} {x y : Pair217}
    (hx : x ∈ F)
    (cl : ∀ u ∈ F, ∀ v ∈ E, (u.1 = v.1 ∨ u.2 = v.2) → v ∈ F)
    (p : Link217 E x y) : Link217 F x y := by
  induction p with
  | refl => exact .refl
  | step _ hm e ih => exact .step ih (cl _ (endpoint217 hx ih) _ hm e) e

private theorem singleton_length217 {L : List Nat} {v : Nat} (hd : L.Nodup)
    (he : ∀ z, z ∈ L ↔ z = v) : L.length = 1 := by
  have h₁ : L ⊆ [v] := fun z hz => List.mem_singleton.mpr ((he z).mp hz)
  have h₂ : [v] ⊆ L := fun z hz => (he z).mpr (List.mem_singleton.mp hz)
  exact Nat.le_antisymm (count_subset217 hd h₁) (count_subset217 (by simp) h₂)

/-- Decompose any distinct pair table, removing one complete fibre at
a time. Both projections and the component count are computed on that table. -/
theorem decompose217 (E : List Pair217) (s : Pair217 → Nat)
    (hd : E.Nodup) (classif : Classifies217 E s) :
    ∃ bs : List ComponentSize, bs.length = (labels217 s E).length ∧
      hTotal bs = (left217 E).length ∧ aTotal bs = (right217 E).length ∧
      jTotal bs = E.length ∧ ∀ b ∈ bs, b.Valid := by
  suffices aux : ∀ n, E.length ≤ n → ∃ bs : List ComponentSize,
      bs.length = (labels217 s E).length ∧ hTotal bs = (left217 E).length ∧
      aTotal bs = (right217 E).length ∧ jTotal bs = E.length ∧
      ∀ b ∈ bs, b.Valid from aux _ (Nat.le_refl _)
  intro n
  induction n generalizing E with
  | zero =>
    intro e
    rw [List.length_eq_zero_iff.mp (by omega : E.length = 0)]
    exact ⟨[],by simp [labels217,left217,right217,hTotal,aTotal,jTotal]⟩
  | succ n ih =>
    intro fuel
    by_cases empty : E = []
    · subst E
      exact ⟨[],by simp [labels217,left217,right217,hTotal,aTotal,jTotal]⟩
    obtain ⟨x,hx⟩ : ∃ x, x ∈ E := by cases E with
      | nil => contradiction
      | cons x xs => exact ⟨x,by simp⟩
    let F := E.filter (fun u => decide (s u = s x))
    let G := E.filter (fun u => decide (s u ≠ s x))
    have ff : ∀ u, u ∈ F ↔ u ∈ E ∧ s u = s x := by simp [F]
    have gg : ∀ u, u ∈ G ↔ u ∈ E ∧ s u ≠ s x := by simp [G]
    have fx := (ff x).mpr ⟨hx,rfl⟩
    have df : F.Nodup := hd.sublist List.filter_sublist
    have dg : G.Nodup := hd.sublist List.filter_sublist
    have pairwise : ∀ u, u ∈ E ↔ u ∈ F ∨ u ∈ G := by
      intro u
      rw [ff, gg]
      by_cases he : s u = s x <;> simp [he]
    have apart : ∀ u ∈ F, ∀ v ∈ G, s u ≠ s v := by
      intro u hu v hv same
      exact ((gg v).mp hv).2 (same.symm.trans ((ff u).mp hu).2)
    have sep : ∀ u ∈ F, ∀ v ∈ G, ¬ (u.1 = v.1 ∨ u.2 = v.2) := by
      intro u hu v hv e
      have ve := ((gg v).mp hv).1
      exact apart u hu v hv ((classif u ((ff u).mp hu).1 v ve).mpr (.step .refl ve e))
    have je := union_count217 E F G hd df dg pairwise
      (fun u hu v hv e => apart u hu v hv (congrArg s e))
    have he := split_labels217 Prod.fst pairwise (fun u hu v hv e => sep u hu v hv (.inl e))
    have ae := split_labels217 Prod.snd pairwise (fun u hu v hv e => sep u hu v hv (.inr e))
    have ce := split_labels217 s pairwise apart
    have one : (labels217 s F).length = 1 := by
      apply singleton_length217 (v := s x) (nodup_labels217 _ _)
      intro v
      rw [mem_labels217]
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact ((ff u).mp hu).2
      · rintro rfl
        exact ⟨x,fx,rfl⟩
    have conn : Connected217 F := by
      intro u hu v hv
      obtain ⟨ue,su⟩ := (ff u).mp hu
      obtain ⟨ve,sv⟩ := (ff v).mp hv
      apply restrict_link217 hu _ ((classif u ue v ve).mp (su.trans sv.symm))
      intro z hz w hw e
      obtain ⟨ze,sz⟩ := (ff z).mp hz
      have st := (classif z ze w hw).mpr (.step .refl hw e)
      exact (ff w).mpr ⟨hw,st.symm.trans sz⟩
    have gc : Classifies217 G s := by
      intro u hu v hv
      obtain ⟨ue,_⟩ := (gg u).mp hu
      obtain ⟨ve,_⟩ := (gg v).mp hv
      rw [classif u ue v ve]
      constructor
      · intro p
        apply restrict_link217 hu _ p
        intro z hz w hw e
        obtain ⟨ze,sz⟩ := (gg z).mp hz
        have st := (classif z ze w hw).mpr (.step .refl hw e)
        exact (gg w).mpr ⟨hw,fun m => sz (st.trans m)⟩
      · exact lift_link217 (fun w hw => ((gg w).mp hw).1)
    have pos := List.length_pos_of_mem fx
    obtain ⟨bs,bc,bh,ba,bj,hv⟩ := ih G dg gc (by omega)
    let b : ComponentSize := ⟨(left217 F).length,(right217 F).length,F.length⟩
    have valid : b.Valid := by
      obtain ⟨l,r,lo,hi⟩ := component_bounds217 F (by intro e; simp [e] at fx) df conn
      exact ⟨l,r,by dsimp [b]; omega,hi⟩
    refine ⟨b :: bs, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons,bc,ce,one,Nat.add_comm]
    · rw [show hTotal (b::bs) = b.rows + hTotal bs by simp [hTotal],bh]
      exact he.symm
    · rw [show aTotal (b::bs) = b.cols + aTotal bs by simp [aTotal],ba]
      exact ae.symm
    · rw [show jTotal (b::bs) = b.edges + jTotal bs by simp [jTotal],bj]
      exact je.symm
    · intro d hd'
      rcases List.mem_cons.mp hd' with rfl | hm
      · exact valid
      · exact hv d hm

/-- Counts from an arbitrary nonempty table, with no assumed component partition. -/
theorem table_bounds217 (E : List Pair217) (hd : E.Nodup) (hn : E ≠ []) :
    let h := (left217 E).length
    let a := (right217 E).length
    let c := (labels217 (tag217 E) E).length
    let j := E.length
    0 < c ∧ c ≤ h ∧ c ≤ a ∧ h + a - c ≤ j ∧
      j ≤ (h - c + 1) * (a - c + 1) + c - 1 ∧
      ((h < j ∧ a < j) ↔ (c < h ∧ c < a)) := by
  obtain ⟨bs,bc,bh,ba,bj,hv⟩ := decompose217 E _ hd (tag_correct217 E)
  have ne : bs ≠ [] := by
    rintro rfl
    exact hn (List.length_eq_zero_iff.mp bj.symm)
  dsimp only
  rw [← bc, ← bh, ← ba, ← bj]
  obtain ⟨hh,ha,_,_⟩ := excess_bounds bs hv
  obtain ⟨lo,hi⟩ := joint_bounds bs ne hv
  exact ⟨by cases bs <;> simp at ne ⊢,hh,ha,lo,hi,strict_joint_gain bs ne hv⟩

end R2D.Addendum217
