import Std

namespace R2D211

/-!
Each class contributes one pair for each positive entry and each negative
entry with the same read label. Entries count indexed comparison cases.
The candidates may repeat. A duplicate-free candidate list gives the
ordinary count of distinct cases. No probability measure is used.
-/
namespace Grouped
universe u v
variable {E : Type u} {Z : Type v} [DecidableEq Z]

/-- Number of candidates carrying a specified record and judgment. -/
def cell (xs : List E) (r : E → Z) (p : E → Bool) (z : Z) (b : Bool) : Nat :=
  (xs.filter (fun e => (p e == b) && decide (r e = z))).length

/-- The first list supplies the positive entry. The second supplies the negative. -/
def grouped (xs ys : List E) (r : E → Z) (p : E → Bool) (zs : List Z) : Nat :=
  (zs.map (fun z => cell xs r p z true * cell ys r p z false)).sum

/-- Enumerate the ordered pairs and then filter them directly. -/
def direct (xs ys : List E) (r : E → Z) (p : E → Bool) : Nat :=
  ((xs.flatMap (fun a => ys.map (fun b => (a,b)))).filter
    (fun ab => p ab.1 && !(p ab.2) && decide (r ab.1 = r ab.2))).length

theorem grouped_cons (x : E) (xs ys : List E) (r : E → Z) (p : E → Bool)
    (zs : List Z) (unique : zs.Nodup) :
    grouped (x :: xs) ys r p zs =
      (if p x = true ∧ r x ∈ zs then cell ys r p (r x) false else 0) +
      grouped xs ys r p zs := by
  induction zs with
  | nil => simp [grouped]
  | cons z zs ih =>
    obtain ⟨out, nodup⟩ := List.nodup_cons.mp unique
    have step := ih nodup
    simp only [grouped, List.map_cons, List.sum_cons] at step ⊢
    have change : cell (x :: xs) r p z true =
        cell xs r p z true + (if p x = true ∧ r x = z then 1 else 0) := by
      unfold cell
      simp only [List.filter_cons, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      split <;> simp
    rw [change, step, Nat.add_mul]
    by_cases hz : r x = z
    · cases hp : p x <;> simp [hz, hp, out] <;> omega
    · simp only [List.mem_cons, hz, false_or]
      simp only [and_false, if_false, Nat.zero_mul]
      omega

theorem direct_cons (x : E) (xs ys : List E) (r : E → Z) (p : E → Bool) :
    direct (x :: xs) ys r p =
      (if p x = true then cell ys r p (r x) false else 0) + direct xs ys r p := by
  unfold direct
  rw [List.flatMap_cons, List.filter_append, List.length_append, List.filter_map,
    List.length_map]
  have none : (ys.filter (fun _ => false)) = [] := List.filter_eq_nil_iff.mpr (by simp)
  cases hp : p x <;> simp [hp, cell, Function.comp_def, eq_comm, none]

theorem grouped_eq_direct (xs ys : List E) (r : E → Z) (p : E → Bool)
    (zs : List Z) (unique : zs.Nodup)
    (cover : ∀ x ∈ xs, p x = true → r x ∈ zs) :
    grouped xs ys r p zs = direct xs ys r p := by
  induction xs with
  | nil =>
    clear cover
    induction zs with
    | nil => simp [grouped,direct]
    | cons z zs ih =>
      have rest := ih (List.nodup_cons.mp unique).2
      simp [grouped, direct, cell] at rest ⊢
      exact rest
  | cons x xs ih =>
    rw [grouped_cons x xs ys r p zs unique, direct_cons,
        ih (fun a h => cover a (List.mem_cons_of_mem _ h))]
    cases hp : p x with
    | false => simp
    | true => simp [cover x (by simp) hp]

/-- The tally counts positive-negative ordered pairs. It suffices to
cover labels of positive candidates once, allowing unused labels. -/
theorem sum_eq_tally (xs : List E) (r : E → Z) (p : E → Bool)
    (zs : List Z) (unique : zs.Nodup)
    (cover : ∀ x ∈ xs, p x = true → r x ∈ zs) :
    (zs.map (fun z => cell xs r p z true * cell xs r p z false)).sum =
    ((xs.flatMap (fun a => xs.map (fun b => (a,b)))).filter
      (fun ab => p ab.1 && !(p ab.2) && decide (r ab.1 = r ab.2))).length :=
  grouped_eq_direct xs xs r p zs unique cover


/-- Count each judgment in the two parts of a further binary comparison. -/
theorem cell_split (xs : List E) (r : E → Z) (p u : E → Bool)
    (z : Z) (b : Bool) :
    cell xs r p z b =
    cell xs (fun x => (r x, u x)) p (z,false) b +
    cell xs (fun x => (r x, u x)) p (z,true) b := by
  induction xs with
  | nil => simp [cell]
  | cons x xs ih =>
    unfold cell at ih ⊢
    simp only [List.filter_cons, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, Prod.mk.injEq]
    by_cases hp : p x = b
    · by_cases hr : r x = z
      · cases hu : u x <;> simp [hp,hr,hu] at ih ⊢ <;> omega
      · simp [hp,hr,ih]
    · simp [hp,ih]

/-- The old tally for one label equals the new within-part tally plus
the two classes of pairs separated by the new binary comparison. -/
theorem product_split (xs : List E) (r : E → Z) (p u : E → Bool) (z : Z) :
    let n := fun (i b : Bool) => cell xs (fun x => (r x, u x)) p (z,i) b
    cell xs r p z true * cell xs r p z false =
    (n false true * n false false + n true true * n true false) +
    (n false true * n true false + n true true * n false false) := by
  dsimp only
  rw [cell_split xs r p u z true, cell_split xs r p u z false]
  simp only [Nat.add_mul, Nat.mul_add]
  omega

/-- Sum the binary splitting law over labels. The first sum counts
pairs still together, the second counts pairs now distinguishable.
No assumption on the list is necessary for this distributive identity.
Use a covering list of distinct labels for the full population count. -/
theorem binary_refinement (xs : List E) (r : E → Z) (p u : E → Bool) (zs : List Z) :
    let n := fun (z : Z) (i b : Bool) => cell xs (fun x => (r x, u x)) p (z,i) b
    grouped xs xs r p zs =
    (zs.map (fun z => n z false true * n z false false +
                     n z true true * n z true false)).sum +
    (zs.map (fun z => n z false true * n z true false +
                     n z true true * n z false false)).sum := by
  dsimp only
  unfold grouped
  induction zs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, product_split xs r p u z]
    dsimp only
    omega

end Grouped

end R2D211
