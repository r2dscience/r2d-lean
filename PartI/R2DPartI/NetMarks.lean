import R2DPartI.Divisions

/-!
# When the enclosing endpoint forces one occurrence of each net mark

The input is a single realized division into successive disjoint blocks.
An elementary change toggles one absolute mark. Each block carries one
net mark. The enclosing comparison requires every mark to reverse over
the whole passage and bounds the number of blocks. Equal repetition
frequencies are a consequence in this domain.

The five marks of Addendum 171 §171.5 are distinct from the agreement
patterns of §171.3 and the passages counted by W(q). Class counts here
refer only to the net marks of the selected divisions.
-/

set_option autoImplicit false
namespace R2D.PartI.NetMarks

variable {M : Type} [DecidableEq M]

/-- If every required mark appears and there is room for at most one
position per required mark on average, the two lists are permutations. -/
theorem saturation {required out : List M} (nd : required.Nodup)
    (cover : ∀ m ∈ required, m ∈ out) (bound : out.length ≤ required.length) :
    out.Perm required := by
  induction required generalizing out with
  | nil =>
    have h : out.length = 0 := Nat.eq_zero_of_le_zero bound
    rw [List.eq_nil_of_length_eq_zero h]
  | cons a rest ih =>
    have ha := cover a (by simp)
    obtain ⟨fresh, nd'⟩ := List.nodup_cons.mp nd
    refine (List.perm_cons_erase ha).trans (List.Perm.cons a (ih nd' ?_ ?_))
    · intro b hb
      have diff : b ≠ a := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne diff).mpr (cover b (List.mem_cons_of_mem _ hb))
    · rw [List.length_erase_of_mem ha]
      rw [List.length_cons] at bound
      omega

/-- Odd parity counts the reversal of an absolute mark. The hypothesis
checks the readable effect of each block, regardless of its length. -/
theorem parity (f : List M → M) (bs : List (List M)) (m : M)
    (one : ∀ b ∈ bs, b.count m % 2 = if f b = m then 1 else 0) :
    (bs.map f).count m % 2 = bs.flatten.count m % 2 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb := one b (by simp)
    have ht := ih (fun t ht => one t (List.mem_cons_of_mem _ ht))
    rw [List.map_cons, List.flatten_cons, List.count_append]
    by_cases e : f b = m
    · rw [if_pos e] at hb
      rw [e, List.count_cons_self]
      omega
    · rw [if_neg e] at hb
      rw [List.count_cons_of_ne e]
      omega

/-- The whole must reverse every required mark. Each block changes
exactly its reported mark in the comparison. Together with the capacity
bound, these hypotheses force every mark to appear exactly once. -/
theorem forced (f : List M → M) {required : List M} (nd : required.Nodup)
    (bs : List (List M)) (bound : bs.length ≤ required.length)
    (whole : ∀ m ∈ required, bs.flatten.count m % 2 = 1)
    (one : ∀ b ∈ bs, ∀ m ∈ required, b.count m % 2 = if f b = m then 1 else 0) :
    (bs.map f).Perm required := by
  apply saturation nd _ (by simpa only [List.length_map] using bound)
  intro m hm
  have rev := (parity f bs m (fun b hb => one b hb m hm)).trans (whole m hm)
  exact List.count_pos_iff.mp (by omega)

omit [DecidableEq M] in
/-- Repetitions and the choice of divisions may be arbitrary. A selected
class of net marks is counted once per member per completed comparison. -/
theorem class_count {D : Type} (read : D → List M) (required : List M)
    (chosen : List D) (ok : ∀ d ∈ chosen, (read d).Perm required) (p : M → Bool) :
    (chosen.flatMap read).countP p = chosen.length * required.countP p := by
  induction chosen with
  | nil => simp
  | cons d ds ih =>
    rw [List.flatMap_cons, List.countP_append, (ok d (by simp)).countP_eq p,
      ih (fun t ht => ok t (List.mem_cons_of_mem _ ht)), List.length_cons, Nat.succ_mul,
      Nat.add_comm]

open Divisions

/-- The masks use the same absolute colors as Divisions.oneMark. -/
def marks : List ℕ := [1,2,4,8,16]

def block (i j : ℕ) : List ℕ := ((passage ++ passage).drop i).take (j - i)

def blocks : List ℕ → List (List ℕ)
  | [a,b,c,d,e] => [block a b, block b c, block c d, block d e, block e (a+15)]
  | _ => []

def net (xs : List ℕ) : ℕ := xs.foldl Nat.xor 0

def word (cuts : List ℕ) : List ℕ := (blocks cuts).map net

/-- Check endpoint parity and the report of each block, without a
test of the desired net multiplicities. -/
def checks (cuts : List ℕ) : Bool :=
  let bs := blocks cuts
  (bs.length == marks.length) &&
    marks.all (fun m => bs.flatten.count m % 2 == 1) &&
    bs.all (fun b => marks.all fun m => b.count m % 2 == (if net b = m then 1 else 0))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem all_checks : divisions.all checks = true := by decide +kernel

theorem division_perm {cuts : List ℕ} (h : cuts ∈ divisions) : (word cuts).Perm marks := by
  have hc := List.all_eq_true.mp all_checks cuts h
  simp only [checks, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
  exact forced net (by decide) (blocks cuts) hc.1.1.le hc.1.2 hc.2

theorem division_once {cuts : List ℕ} (h : cuts ∈ divisions) {m : ℕ} (hm : m ∈ marks) :
    (word cuts).count m = 1 := by
  rw [(division_perm h).count_eq m]
  simp [marks] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide

theorem aggregate (chosen : List (List ℕ)) (h : ∀ c ∈ chosen, c ∈ divisions)
    (p : ℕ → Bool) :
    (chosen.flatMap word).countP p = chosen.length * marks.countP p :=
  class_count word marks chosen (fun c hc => division_perm (h c hc)) p

/-- The exact count ratio, written without division so that zero counts
and the empty record are handled explicitly as cross-products. -/
theorem proportional (chosen : List (List ℕ)) (h : ∀ c ∈ chosen, c ∈ divisions)
    (p q : ℕ → Bool) :
    (chosen.flatMap word).countP p * marks.countP q =
      (chosen.flatMap word).countP q * marks.countP p := by
  rw [aggregate chosen h p, aggregate chosen h q, Nat.mul_right_comm]

/-- A separate seven-block comparison. One mark reverses three times,
the other four once. All endpoint conditions still hold, showing the
role of the bound in the general theorem. -/
theorem slack :
    let bs : List (List ℕ) := [[1],[2],[1],[4],[1],[8],[16]]
    (∀ m ∈ marks, bs.flatten.count m % 2 = 1) ∧
    (∀ b ∈ bs, ∀ m ∈ marks, b.count m % 2 = if net b = m then 1 else 0) ∧
    (bs.map net).count 1 = 3 ∧ (bs.map net).count 2 = 1 := by
  simp only [marks, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  decide +kernel

/-- A change of resolution in the actual §171.5 passage. Replace one
of the five triples by its three singleton blocks. The resulting seven
blocks are outside the original five-block comparison. -/
def splitTriple (i : ℕ) : List (List ℕ) :=
  let five := blocks [0,3,6,9,12]
  five.take i ++ (five[i]?.getD []).map (fun m => [m]) ++ five.drop (i+1)

/-- Every choice keeps the full primitive record and has seven net
marks. Any chosen mark can be the one reported three times. -/
theorem same_passage :
    ∀ m ∈ marks, ∃ i ∈ [0,1,2,3,4],
      (splitTriple i).flatten = passage ∧
      (splitTriple i).length = 7 ∧
      (∀ b ∈ splitTriple i, net b ∈ marks) ∧
      (∀ k ∈ marks, (splitTriple i |>.map net).count k = if m = k then 3 else 1) := by
  intro m hm
  simp [marks] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · refine ⟨0, by decide, ?_⟩
    decide +kernel
  · refine ⟨1, by decide, ?_⟩
    decide +kernel
  · refine ⟨2, by decide, ?_⟩
    decide +kernel
  · refine ⟨3, by decide, ?_⟩
    decide +kernel
  · refine ⟨4, by decide, ?_⟩
    decide +kernel

end R2D.PartI.NetMarks
