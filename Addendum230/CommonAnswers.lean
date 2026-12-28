/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
Common answers of two readings of one collection of cases.
The row relation below is connectivity in the incidence graph, restricted
to row vertices. A step passes through a column meeting both rows.
Every column is required to occur when constructing its decoder.
-/
namespace R2D230

variable {R C A B : Type} {d n : Nat}

def Agrees (M : R → C → Nat) (f : R → A) (g : C → A) : Prop :=
  ∀ i j, 0 < M i j → f i = g j

def Survives (M : R → C → Nat) (f : R → A) : Prop :=
  ∃ g : C → A, Agrees M f g

inductive Chain (M : R → C → Nat) : R → R → Prop
  | refl (i : R) : Chain M i i
  | step {i k : R} (j : C) : 0 < M i j → 0 < M k j → Chain M i k
  | trans {i k l : R} : Chain M i k → Chain M k l → Chain M i l

variable {M : R → C → Nat} {f : R → A} {g : C → A} {i k : R}

theorem chain_symm (h : Chain M i k) : Chain M k i := by
  induction h with
  | refl => exact .refl _
  | step j x y => exact .step j y x
  | trans _ _ a b => exact .trans b a

theorem constant_on_chains (h : Agrees M f g) (p : Chain M i k) :
    f i = f k := by
  induction p with
  | refl => rfl
  | step j x y => exact (h _ j x).trans (h _ j y).symm
  | trans _ _ a b => exact a.trans b

theorem survival_iff (used : ∀ j, ∃ i, 0 < M i j) :
    Survives M f ↔ ∀ i k, Chain M i k → f i = f k := by
  constructor
  · rintro ⟨_,h⟩ i k p
    exact constant_on_chains h p
  · intro h
    refine ⟨fun j => f (Classical.choose (used j)), ?_⟩
    intro i j e
    exact h _ _ (.step j e (Classical.choose_spec (used j)))

/-- The full component of a row, regarded as a predicate on rows. -/
def component (M : R → C → Nat) (i : R) : R → Prop := Chain M i

theorem same_component : component M i = component M k ↔ Chain M i k := by
  constructor
  · intro h
    have e : component M k k := .refl _
    rw [← h] at e
    exact e
  · intro h
    exact funext fun _ => propext
      ⟨fun p => .trans (chain_symm h) p, fun p => .trans h p⟩

theorem component_survives (used : ∀ j, ∃ i, 0 < M i j) :
    Survives M (component M) :=
  (survival_iff used).mpr fun _ _ h => same_component.mpr h

def Onto (f : R → A) : Prop := ∀ y, ∃ x, f x = y

/-- Each index denotes exactly one component, and none is unused. -/
def Components (M : R → C → Nat) (d : Nat) : Prop :=
  ∃ f : R → Fin d, Onto f ∧ ∀ i k, f i = f k ↔ Chain M i k

def Answers (M : R → C → Nat) (n : Nat) : Prop :=
  ∃ f : R → Fin n, Onto f ∧ Survives M f

def MaximumAnswers (M : R → C → Nat) (d : Nat) : Prop :=
  Answers M d ∧ ∀ n, Answers M n → n ≤ d

theorem factor_through_components {label : R → B} (used : Onto label)
    (exactly : ∀ i k, label i = label k ↔ Chain M i k)
    (h : Survives M f) :
    ∃ decode : B → A, ∀ i, decode (label i) = f i := by
  obtain ⟨g,hg⟩ := h
  refine ⟨fun b => f (Classical.choose (used b)), ?_⟩
  intro i
  exact constant_on_chains hg ((exactly _ _).mp (Classical.choose_spec (used (label i))))

theorem list_cover {xs ys : List Nat} (nd : xs.Nodup)
    (h : ∀ i ∈ xs, i ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have mem := h x (List.mem_cons_self ..)
    have bound := ih (ys := ys.erase x) tail (by
      intro y hy
      have ne : y ≠ x := by rintro rfl; exact fresh hy
      exact (List.mem_erase_of_ne ne).mpr (h y (List.mem_cons_of_mem _ hy)))
    rw [List.length_erase_of_mem mem] at bound
    have := List.length_pos_of_mem mem
    rw [List.length_cons]
    omega

theorem onto_bound {p : Fin d → Fin n} (h : Onto p) : n ≤ d := by
  have z := list_cover List.nodup_range (xs := List.range n)
    (ys := List.ofFn fun x => (p x).val) (by
      intro i hi
      obtain ⟨x,hx⟩ := h ⟨i, List.mem_range.mp hi⟩
      exact List.mem_ofFn.mpr ⟨x, congrArg Fin.val hx⟩)
  simpa using z

/-- The finite maximum is attained by the component labels. -/
theorem maximum_of_components (used : ∀ j, ∃ i, 0 < M i j)
    (parts : Components M d) : MaximumAnswers M d := by
  obtain ⟨label,allLabels,exactly⟩ := parts
  refine ⟨⟨label,allLabels,(survival_iff used).mpr fun i k => (exactly i k).mpr⟩, ?_⟩
  rintro n ⟨answer,allAnswers,h⟩
  obtain ⟨p,hp⟩ := factor_through_components allLabels exactly h
  apply onto_bound (p := p)
  intro a
  obtain ⟨i,rfl⟩ := allAnswers a
  exact ⟨label i,hp i⟩

/-- A convenient finite certificate. Within a proposed component,
    every column can reach its chosen column by way of a single row. -/
theorem chains_from_hubs {label : R → Fin d} {tag : C → Fin d}
    (hub : Fin d → C)
    (rows : ∀ i, ∃ j, 0 < M i j) (same : Agrees M label tag)
    (bridge : ∀ j, ∃ i, 0 < M i j ∧ 0 < M i (hub (tag j))) :
    ∀ i k, label i = label k ↔ Chain M i k := by
  intro i k
  refine ⟨?_,constant_on_chains same⟩
  intro e
  obtain ⟨j,a⟩ := rows i
  obtain ⟨l,b⟩ := rows k
  obtain ⟨x,c,hx⟩ := bridge j
  obtain ⟨y,t,hy⟩ := bridge l
  have h : tag j = tag l := (same i j a).symm.trans (e.trans (same k l b))
  rw [h] at hx
  exact .trans (.step j a c) (.trans (.step _ hx hy) (.step l t b))

theorem components_from_hubs {label : R → Fin d} {tag : C → Fin d}
    (hub : Fin d → C) (allLabels : Onto label)
    (rows : ∀ i, ∃ j, 0 < M i j) (same : Agrees M label tag)
    (bridge : ∀ j, ∃ i, 0 < M i j ∧ 0 < M i (hub (tag j))) :
    Components M d :=
  ⟨label,allLabels,chains_from_hubs hub rows same bridge⟩

theorem maximum_from_hubs {label : R → Fin d} {tag : C → Fin d}
    (hub : Fin d → C) (allLabels : Onto label)
    (rows : ∀ i, ∃ j, 0 < M i j) (same : Agrees M label tag)
    (bridge : ∀ j, ∃ i, 0 < M i j ∧ 0 < M i (hub (tag j))) :
    MaximumAnswers M d := by
  apply maximum_of_components _ (components_from_hubs hub allLabels rows same bridge)
  intro j
  obtain ⟨i,e,_⟩ := bridge j
  exact ⟨i,e⟩

/-- A finite list admits an enumeration of its distinct entries. -/
theorem enumerate_distinct (xs : List A) :
    ∃ d, ∃ code : Fin d → A,
      (∀ i k, code i = code k → i = k) ∧
      (∀ a, a ∈ xs ↔ ∃ i, code i = a) := by
  induction xs with
  | nil =>
    refine ⟨0,Fin.elim0,fun i => Fin.elim0 i,?_⟩
    intro a
    simp
    exact fun i => Fin.elim0 i
  | cons x xs ih =>
    obtain ⟨d,code,inj,all⟩ := ih
    by_cases e : x ∈ xs
    · refine ⟨d,code,inj,?_⟩
      intro a
      rw [← all,List.mem_cons]
      exact ⟨fun h => h.elim (fun eq => eq.symm ▸ e) id,Or.inr⟩
    · let nextCode : Fin (d+1) → A := Fin.cases x code
      refine ⟨d+1,nextCode,?_,?_⟩
      · intro i k
        cases i using Fin.cases <;> cases k using Fin.cases
        · exact fun _ => rfl
        · intro p
          exact False.elim (e ((all _).mpr ⟨_,p.symm⟩))
        · intro p
          exact False.elim (e ((all _).mpr ⟨_,p⟩))
        · exact fun p => congrArg Fin.succ (inj _ _ p)
      · intro a
        rw [List.mem_cons,all]
        constructor
        · rintro (rfl | ⟨i,hi⟩)
          · exact ⟨0,rfl⟩
          · exact ⟨i.succ,hi⟩
        · rintro ⟨i,hi⟩
          cases i using Fin.cases with
          | zero => exact Or.inl hi.symm
          | succ j => exact Or.inr ⟨j,hi⟩

theorem finite_components (M : R → C → Nat) (rs : List R)
    (allRows : ∀ i, i ∈ rs) : ∃ d, Components M d := by
  obtain ⟨d,code,inj,all⟩ := enumerate_distinct (rs.map (component M))
  have seen : ∀ i, ∃ a, code a = component M i :=
    fun i => (all _).mp (List.mem_map.mpr ⟨i,allRows i,rfl⟩)
  let label (i : R) := Classical.choose (seen i)
  have spec (i : R) : code (label i) = component M i := Classical.choose_spec (seen i)
  refine ⟨d,label,?_,?_⟩
  · intro a
    obtain ⟨i,_,hi⟩ := List.mem_map.mp ((all _).mpr ⟨a,rfl⟩)
    exact ⟨i,inj _ _ ((spec i).trans hi)⟩
  · intro i k
    rw [← same_component,← spec,← spec]
    exact ⟨congrArg code,inj _ _⟩

/-- On a finite table with every column present, enumerating components
    and maximizing the number of common answers give the same count. -/
theorem maximum_iff_components (rs : List R) (allRows : ∀ i, i ∈ rs)
    (used : ∀ j, ∃ i, 0 < M i j) : MaximumAnswers M d ↔ Components M d := by
  refine ⟨?_,maximum_of_components used⟩
  intro h
  obtain ⟨k,parts⟩ := finite_components M rs allRows
  have h' := maximum_of_components used parts
  have eq : k = d := Nat.le_antisymm (h.2 k h'.1) (h'.2 d h.1)
  exact eq ▸ parts

end R2D230
