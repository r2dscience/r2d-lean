import Std

/-!
# Agreements in a finite catalogue
Copyright © 2026 Josh E. Baker. All rights reserved.

The list of labels is the comparison domain. A profile gives the number
of entries with each label. Only values on that finite list matter. In
the manuscript the labels are distinct, but the lemmas here even allow
a repeated label as an additional weight in the comparison.
-/
namespace R2D219.Profiles

variable {α : Type}

/-- Number of ordered matches from two separate copies. -/
def agree (labels : List α) (v w : α → Nat) : Nat :=
  (labels.map fun a => v a * w a).sum

/-- Totals in the already specified partition. -/
def whole (vs : List (α → Nat)) (i : α) : Nat :=
  (vs.map fun v => v i).sum

def Active (labels : List α) (vs : List (α → Nat)) : Prop :=
  ∀ v ∈ vs, ∃ i ∈ labels, 0 < v i

def Separate (labels : List α) (vs : List (α → Nat)) : Prop :=
  vs.Pairwise (fun v w => ∀ i ∈ labels, v i = 0 ∨ w i = 0)

theorem agree_cons (i : α) (is : List α) (v w : α → Nat) :
    agree (i::is) v w = v i * w i + agree is v w := by
  simp [agree]

theorem symmetric (is : List α) (v w : α → Nat) :
    agree is v w = agree is w v := by
  simp only [agree, Nat.mul_comm]

theorem agrees_zero (is : List α) (v w : α → Nat) :
    agree is v w = 0 ↔ ∀ i ∈ is, v i = 0 ∨ w i = 0 := by
  induction is with
  | nil => simp [agree]
  | cons i is ih => rw [agree_cons]; simp [Nat.mul_eq_zero, ih]

theorem self_positive (is : List α) (v : α → Nat) (h : ∃ i ∈ is, 0 < v i) :
    0 < agree is v v := by
  obtain ⟨i,hi,hv⟩ := h
  apply Nat.pos_of_ne_zero
  intro hz
  have h0 := (agrees_zero is v v).mp hz i hi
  omega

theorem agree_whole_cons (is : List α) (v u : α → Nat) (vs : List (α → Nat)) :
    agree is v (whole (u::vs)) = agree is v u + agree is v (whole vs) := by
  induction is with
  | nil => simp [agree]
  | cons i is ih =>
    rw [agree_cons, agree_cons, agree_cons, ih]
    have h : whole (u::vs) i = u i + whole vs i := by simp [whole]
    rw [h, Nat.mul_add]
    omega

theorem agree_whole (is : List α) (v : α → Nat) (vs : List (α → Nat)) :
    agree is v (whole vs) = (vs.map fun w => agree is v w).sum := by
  induction vs with
  | nil => simp [agrees_zero, whole]
  | cons u vs ih => rw [agree_whole_cons, ih]; simp

theorem total_agreement (is : List α) (vs : List (α → Nat)) :
    (vs.map fun v => agree is v (whole vs)).sum = agree is (whole vs) (whole vs) := by
  rw [agree_whole]
  exact congrArg List.sum (List.map_congr_left fun v _ => symmetric is v (whole vs))

theorem within_le (is : List α) (vs : List (α → Nat)) (v : α → Nat) (hv : v ∈ vs) :
    agree is v v ≤ agree is v (whole vs) := by
  induction vs with
  | nil => simp at hv
  | cons u vs ih =>
    rw [agree_whole_cons]
    rcases List.mem_cons.mp hv with h | h
    · subst u; omega
    · have := ih h; omega

theorem cross_zero (is : List α) (v : α → Nat) (vs : List (α → Nat)) :
    agree is v (whole vs) = 0 ↔ ∀ w ∈ vs, agree is v w = 0 := by
  induction vs with
  | nil => simp [agrees_zero, whole]
  | cons u vs ih => rw [agree_whole_cons]; simp [ih]

/-- No part gains an agreement by admitting all partners precisely when
the supports of distinct parts are disjoint, including repeated rows. -/
theorem no_gain_iff (is : List α) (vs : List (α → Nat)) :
    (∀ v ∈ vs, agree is v (whole vs) = agree is v v) ↔ Separate is vs := by
  induction vs with
  | nil => simp [Separate]
  | cons u vs ih =>
    unfold Separate
    rw [List.pairwise_cons]
    constructor
    · intro h
      have h0 := h u (by simp)
      rw [agree_whole_cons] at h0
      have hz : agree is u (whole vs) = 0 := by omega
      constructor
      · intro w hw
        exact (agrees_zero is u w).mp ((cross_zero is u vs).mp hz w hw)
      · apply ih.mp
        intro v hv
        have he := h v (List.mem_cons_of_mem _ hv)
        rw [agree_whole_cons] at he
        have := within_le is vs v hv
        omega
    · rintro ⟨head,tail⟩ v hv
      rw [agree_whole_cons]
      rcases List.mem_cons.mp hv with he | he
      · subst v
        have hz := (cross_zero is u vs).mpr fun w hw => (agrees_zero is u w).mpr (head w hw)
        omega
      · have hz := (agrees_zero is u v).mpr (head v he)
        rw [symmetric is v u, hz, Nat.zero_add]
        exact ih.mpr tail v he


/- The two classifications act on a single catalogue of admissible entries.
   Use a list without repeated entries for the finite-domain interpretation.
   The identities also apply to a record with repeated observations. -/
section Catalogue
variable {U I : Type} [DecidableEq I] [DecidableEq α]

def marginal (xs : List U) (π : U → α) (a : α) : Nat :=
  (xs.filter fun x => decide (π x = a)).length

def part (xs : List U) (ρ : U → I) (π : U → α) (i : I) (a : α) : Nat :=
  (xs.filter fun x => decide (ρ x = i ∧ π x = a)).length

theorem part_pos (xs : List U) (ρ : U → I) (π : U → α) (i : I) (a : α) :
    0 < part xs ρ π i a ↔ ∃ x ∈ xs, ρ x = i ∧ π x = a := by
  induction xs with
  | nil => simp [part]
  | cons x xs ih =>
    by_cases h : ρ x = i ∧ π x = a
    · simp [part,h, h.1, h.2]
    · have e : part (x::xs) ρ π i a = part xs ρ π i a := by
        simp only [part, List.filter_cons, decide_eq_true_eq, if_neg h]
      rw [e, ih]
      constructor
      · rintro ⟨y,hy,eq⟩; exact ⟨y,List.mem_cons_of_mem _ hy,eq⟩
      · rintro ⟨y,hy,eq⟩
        rcases List.mem_cons.mp hy with rfl | ht
        · contradiction
        exact ⟨y,ht,eq⟩

theorem catalogue_active (xs : List U) (ρ : U → I) (π : U → α)
    (parts : List I) (labels : List α)
    (hs : ∀ i ∈ parts, ∃ x ∈ xs, ρ x = i) (hl : ∀ x ∈ xs, π x ∈ labels) :
    Active labels (parts.map (part xs ρ π)) := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  obtain ⟨x,hx,he⟩ := hs i hi
  exact ⟨π x, hl x hx, (part_pos _ _ _ _ _).mpr ⟨x,hx,he,rfl⟩⟩

theorem insert_in_one_part (parts : List I) (i : I) (hd : parts.Nodup)
    (hi : i ∈ parts) (f : I → Nat) (d : Nat) :
    (parts.map fun j => if i = j then f j + d else f j).sum =
      (parts.map f).sum + d := by
  induction parts with
  | nil => simp at hi
  | cons j js ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    simp only [List.map_cons,List.sum_cons]
    by_cases e : i = j
    · subst j
      have he : (js.map fun k => if i = k then f k + d else f k) = js.map f := by
        apply List.map_congr_left
        intro k hk
        have hne : i ≠ k := by intro he; subst k; exact hn hk
        exact if_neg hne
      rw [if_pos rfl,he]
      omega
    · rw [if_neg e,ih ht ((List.mem_cons.mp hi).resolve_left e), Nat.add_assoc]

/-- Equation (219.1). The count with no reference to a part equals
    the sum computed after classification by part. -/
theorem catalogue_identity (xs : List U) (ρ : U → I) (π : U → α)
    (parts : List I) (hd : parts.Nodup) (hc : ∀ x ∈ xs, ρ x ∈ parts) (a : α) :
    marginal xs π a = whole (parts.map (part xs ρ π)) a := by
  simp only [whole,List.map_map,Function.comp_def]
  induction xs with
  | nil =>
    have hz : (parts.map fun _ => (0:Nat)).sum = 0 := by
      rw [List.map_eq_replicate_iff.mpr (fun _ _ => rfl),List.sum_replicate_nat,Nat.mul_zero]
    simp [part,marginal,hz]
  | cons x xs ih =>
    have hi := hc x (by simp)
    have ht := ih (fun y hy => hc y (List.mem_cons_of_mem _ hy))
    have hstep : (fun i => part (x::xs) ρ π i a) =
      (fun i => if ρ x = i then part xs ρ π i a + (if π x = a then 1 else 0)
                else part xs ρ π i a) := by
      funext i
      by_cases e : ρ x = i <;> by_cases ha : π x = a <;> simp [part,e,ha]
    rw [hstep,insert_in_one_part parts (ρ x) hd hi,← ht]
    by_cases ha : π x = a <;> simp [marginal,ha]

end Catalogue

end R2D219.Profiles

