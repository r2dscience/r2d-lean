import R2DPartI.NetMarks
import R2DPartI.Realization

/-!
# One classification across several enclosing comparisons

Two distinct questions are addressed. A word may be forced to carry one
label by its joint appearances with words whose labels are already fixed.
Independently, a catalogue of possible words can have enough symmetry to
fix their relative multiplicities. The actual list of chosen complete
passages is never required to have that symmetry.

The generic theorems are checked by Lean. The much larger enumeration of
Addendum 171 using these principles is a separate Python check.
-/

set_option autoImplicit false
namespace R2D.PartI.SharedEnclosure

variable {X M Y : Type}

/-- A single word for each possible anchor label. A word of rank zero
is an anchor. For every other word and every different label, it has
a neighbor with that label and a lower rank. -/
structure Certificate (near : X → X → Prop) (label : X → M) where
  root : M → X
  rank : X → ℕ
  correct : ∀ m, label (root m) = m
  clique : ∀ m n, m ≠ n → near (root m) (root n)
  initial : ∀ x, rank x = 0 → x = root (label x)
  rule : ∀ x, 0 < rank x → ∀ m, label x ≠ m →
    ∃ z, near x z ∧ label z = m ∧ rank z < rank x

variable {near : X → X → Prop} {label : X → M} (c : Certificate near label)
    {f : X → Y} (separate : ∀ x z, near x z → f x ≠ f z)

include c separate in
theorem anchors : Function.Injective (f ∘ c.root) := by
  intro i j eq
  exact Classical.byContradiction (fun ne => separate _ _ (c.clique i j ne) eq)

include c separate in
theorem lower_bound [Fintype M] [Fintype Y] :
    Fintype.card M ≤ Fintype.card Y :=
  Fintype.card_le_of_injective _ (anchors c separate)

include c separate in
/-- If no extra labels are used, each admissible code is the reference
code followed by a renaming. The rank does not encode realized order. -/
theorem forced [Fintype M] [Fintype Y] (small : Fintype.card Y ≤ Fintype.card M)
    (x : X) : f x = f (c.root (label x)) := by
  have inj := anchors c separate
  have surj : Function.Surjective (f ∘ c.root) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨inj, le_antisymm (lower_bound c separate) small⟩ |>.2
  suffices h : ∀ n, ∀ x, c.rank x = n → f x = f (c.root (label x)) from h _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a ha
    by_cases zero : c.rank a = 0
    · exact congrArg f (c.initial a zero)
    obtain ⟨m,hm⟩ := surj (f a)
    by_cases e : label a = m
    · rw [e]
      exact hm.symm
    obtain ⟨z,hz,lz,lt⟩ := c.rule a (Nat.pos_of_ne_zero zero) m e
    have fix := ih _ (lt.trans_eq ha) z rfl
    rw [lz] at fix
    exact False.elim (separate _ _ hz (hm.symm.trans fix.symm))

include c separate in
theorem unique [Fintype M] [Fintype Y] (small : Fintype.card Y ≤ Fintype.card M)
    (x z : X) : f x = f z ↔ label x = label z := by
  rw [forced c separate small x, forced c separate small z]
  exact ⟨fun h => anchors c separate h, fun e => by rw [e]⟩

/-- A symmetry of possibilities. The permutation only has to map one
chosen label class onto another. It need not act on actual instances. -/
def Exchangeable (possible : List X) (g : X → M) (required : List M) : Prop :=
  ∀ i ∈ required, ∀ k ∈ required, ∃ e : X ≃ X,
    (possible.map e).Perm possible ∧ ∀ x ∈ possible, (g (e x) = k ↔ g x = i)

variable [DecidableEq M] {possible : List X} {required : List M}

theorem native (symm : Exchangeable possible label required)
    {i k : M} (hi : i ∈ required) (hk : k ∈ required) :
    (possible.map label).count i = (possible.map label).count k := by
  obtain ⟨e,perm,iff⟩ := symm i hi k hk
  rw [← (perm.map label).count_eq k, List.count_eq_countP, List.count_eq_countP,
    List.countP_map, List.countP_map, List.countP_map]
  apply List.countP_congr
  intro x hx
  simpa only [Function.comp_apply, beq_iff_eq] using (iff x hx).symm

omit [DecidableEq M] in
/-- An enclosure requiring each endpoint mark to change enforces this
lower bound even before asking for a shortest completion. -/
theorem capacity (h : required.Nodup) (out : List M)
    (cover : ∀ m ∈ required, m ∈ out) : required.length ≤ out.length :=
  (List.subperm_of_subset h (fun _ hm => cover _ hm)).length_le

/-- An observed row as short as any admissible row has no slack whenever
a witness of the lower bound is available. -/
theorem shortest (h : required.Nodup) (allowed : List M → Prop)
    (cover : ∀ row, allowed row → ∀ m ∈ required, m ∈ row)
    (witness : ∃ row, allowed row ∧ row.length = required.length)
    {out : List M} (had : allowed out)
    (least : ∀ row, allowed row → out.length ≤ row.length) :
    out.Perm required := by
  obtain ⟨row,ok,eq⟩ := witness
  exact NetMarks.saturation h (cover out had) ((least row ok).trans_eq eq)

theorem count_once (h : required.Nodup) (actual : List (List M))
    (complete : ∀ row ∈ actual, row.Perm required) {i : M} (hi : i ∈ required) :
    actual.flatten.count i = actual.length := by
  induction actual with
  | nil => rfl
  | cons row rest ih =>
    rw [List.flatten_cons, List.count_append, (complete _ List.mem_cons_self).count_eq,
      List.count_eq_one_of_mem h hi, ih (fun r hr => complete r (List.mem_cons_of_mem _ hr)),
      List.length_cons, Nat.add_comm]

open Realization

/-- Exact P1 in the one-of-each domain holds precisely for equally
populated native classes. The statement uses the original log predicate. -/
theorem p1_iff (h : required.Nodup) (actual : List (List M)) (nonempty : actual ≠ [])
    (complete : ∀ row ∈ actual, row.Perm required) {i k : M}
    (hi : i ∈ required) (hk : k ∈ required) {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    Proportional (Real.log ((actual.flatten.count k : ℝ) / actual.flatten.count i))
      (Real.log ((v : ℝ) / u)) 0 ↔ u = v := by
  have hn : (0 : ℝ) < actual.length := Nat.cast_pos.mpr (List.length_pos_iff.mpr nonempty)
  rw [Proportional, count_once h actual complete hi, count_once h actual complete hk,
    div_self hn.ne', Real.log_one, abs_nonpos_iff, sub_eq_zero,
    ← Real.log_one, Real.log_injOn_pos.eq_iff (zero_lt_one : (0 : ℝ) < 1)
      (div_pos (Nat.cast_pos.mpr hv) (Nat.cast_pos.mpr hu) : (0 : ℝ) < (v : ℝ) / u),
    eq_div_iff (Nat.cast_pos.mpr hu : (0 : ℝ) < u).ne', one_mul, Nat.cast_inj]

/-- No permutation, sampling or frequency assumption on the actual list. -/
theorem p1 (h : required.Nodup) (actual : List (List M)) (nonempty : actual ≠ [])
    (complete : ∀ row ∈ actual, row.Perm required)
    (symm : Exchangeable possible label required) {i k : M}
    (hi : i ∈ required) (hk : k ∈ required) (pos : 0 < (possible.map label).count i) :
    Proportional (Real.log ((actual.flatten.count k : ℝ) / actual.flatten.count i))
      (Real.log (((possible.map label).count k : ℝ) / (possible.map label).count i)) 0 := by
  have e := native symm hi hk
  exact (p1_iff h actual nonempty complete hi hk pos (pos.trans_eq e)).mpr e

end R2D.PartI.SharedEnclosure
