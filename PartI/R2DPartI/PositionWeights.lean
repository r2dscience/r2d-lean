import R2DPartI.NetMarks
import R2DPartI.Realization

/-!
# Fixed additive weights on the elementary positions of the cyclic passage

Test the hypothesis that each of the fifteen positions has a fixed
weight. Each division assigns its positions to the net marks of their
respective blocks. Invariance requires the same total for each mark
across divisions. Different marks can have different target totals.

Three divisions rule out nonzero nonnegative weights. Five rule out even
signed weights. Both conclusions concern a proposed additive assignment,
without assuming that elapsed duration measures physical occupancy.
-/

set_option autoImplicit false
namespace R2D.PartI.PositionWeights
open Divisions NetMarks

/-- Original elementary letter at a site in the circular passage. -/
def letter (i : ℕ) : ℕ := passage[i]?.getD 0

def span (a b : ℕ) := (List.range' a (b-a)).map (· % 15)

def sites : List ℕ → List (List ℕ)
  | [a,b,c,d,e] => [span a b, span b c, span c d, span d e, span e (a+15)]
  | _ => []

def label (s : List ℕ) := net (s.map letter)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
/-- Each admissible division uses all 15 sites exactly once and gives
the same ordered list of blocks as the original NetMarks construction. -/
theorem aligned {d : List ℕ} (hd : d ∈ divisions) :
    (sites d).flatten.Perm (List.range 15) ∧
    (sites d).map (List.map letter) = blocks d := by
  have check : divisions.all (fun c => decide (
      (sites c).flatten.Perm (List.range 15) ∧
      (sites c).map (List.map letter) = blocks c)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check d hd)

theorem mark_at {i : ℕ} (hi : i ∈ List.range 15) : letter i ∈ marks := by
  have check : (List.range 15).all (fun j => marks.contains (letter j)) = true :=
    by decide +kernel
  exact List.contains_iff.mp (List.all_eq_true.mp check i hi)

/-- The selected rows are indexed from zero in Divisions.divisions. -/
def three := [divisions[0]!, divisions[10]!, divisions[15]!]
def five := [divisions[0]!, divisions[2]!, divisions[9]!, divisions[12]!, divisions[14]!]

theorem selected : three ⊆ divisions ∧ five ⊆ divisions := by decide +kernel

variable {R : Type} [AddCancelCommMonoid R]

/-- Each block's sum must equal a common target depending on its net
mark. Each net mark has exactly one block per row by division_once. -/
def Fits (ds : List (List ℕ)) (w t : ℕ → R) : Prop :=
  ∀ d ∈ ds, ∀ s ∈ sites d, (s.map w).sum = t (label s)

def Vanishes (w t : ℕ → R) : Prop :=
  (∀ i ∈ List.range 15, w i = 0) ∧ (∀ m ∈ marks, t m = 0)

variable {ds : List (List ℕ)} {w t : ℕ → R}

theorem restrict {es : List (List ℕ)} (h : Fits ds w t) (sub : es ⊆ ds) : Fits es w t :=
  fun d hd => h d (sub hd)

theorem conserved (h : Fits ds w t) {d : List ℕ}
    (hd : d ∈ ds) (ok : d ∈ divisions) :
    ((List.range 15).map w).sum = (marks.map t).sum := by
  obtain ⟨perm, words⟩ := aligned ok
  rw [← (perm.map w).sum_eq, List.map_flatten, List.sum_flatten,
    ← ((division_perm ok).map t).sum_eq, word, ← words]
  congr 1
  simp only [List.map_map, Function.comp_def]
  exact List.map_congr_left (h d hd)

theorem singleton (h : Fits ds w t) {i : ℕ} (hi : [i] ∈ ds.flatMap sites) :
    w i = t (letter i) := by
  obtain ⟨d, hd, hs⟩ := List.mem_flatMap.mp hi
  have zero : ∀ y, Nat.xor 0 y = y := Nat.zero_xor
  simpa [label, net, zero] using h d hd [i] hs

/-- Ten distinct sites with singleton blocks among rows 0, 10, 15.
Each of A, B, C, D, E occurs twice in this selection. -/
def ten : List ℕ := [0,1,4,5,6,7,10,11,12,13]

theorem ten_singletons :
    (ten ++ [2,3,8,9,14]).Perm (List.range 15) ∧
    (ten.map letter).Perm (marks ++ marks) ∧
    ten.all (fun i => (three.flatMap sites).contains [i]) = true := by
  decide +kernel

/-- The selected ten positions alone have twice the weight of the
complete record. The remaining five must therefore compensate. -/
theorem double_total (h : Fits three w t) :
    let total := ((List.range 15).map w).sum
    total = total + total + ([2,3,8,9,14].map w).sum := by
  obtain ⟨part, letters, singles⟩ := ten_singletons
  have s : ten.map w = (ten.map letter).map t := by
    rw [List.map_map]
    exact List.map_congr_left fun i hi =>
      singleton h (List.contains_iff.mp (List.all_eq_true.mp singles i hi))
  have tot := conserved h (d := divisions[0]!) (by decide) (by decide)
  dsimp only
  calc
    _ = ((ten ++ [2,3,8,9,14]).map w).sum := (part.map w).sum_eq.symm
    _ = _ := by
      rw [List.map_append, List.sum_append, s, (letters.map t).sum_eq,
        List.map_append, List.sum_append, tot]

variable [LinearOrder R] [IsOrderedAddMonoid R]

private theorem all_zero {xs : List R} (pos : ∀ x ∈ xs, 0 ≤ x) (eq : xs.sum = 0) :
    ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have py := pos y (by simp)
    have rest := fun z hz => pos z (List.mem_cons_of_mem y hz)
    rw [List.sum_cons, add_eq_zero_iff_of_nonneg py (List.sum_nonneg rest)] at eq
    exact fun z hz => (List.mem_cons.mp hz).elim (fun e => e.trans eq.1) (ih rest eq.2 z)

/-- Three checked divisions suffice in the nonnegative case. -/
theorem nonnegative (h : Fits three w t) (pos : ∀ i < 15, 0 ≤ w i) :
    Vanishes w t := by
  have rem : 0 ≤ ([2,3,8,9,14].map w).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    apply pos
    simp at hi
    omega
  have nonneg : ∀ x ∈ (List.range 15).map w, 0 ≤ x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact pos i (List.mem_range.mp hi)
  have total : ((List.range 15).map w).sum = 0 := by
    have eq := double_total h
    dsimp only at eq
    rw [add_assoc] at eq
    have cancel := add_left_cancel ((add_zero _).trans eq)
    exact ((add_eq_zero_iff_of_nonneg (List.sum_nonneg nonneg) rem).mp cancel.symm).1
  have z := all_zero nonneg total
  refine ⟨fun i hi => z _ (List.mem_map_of_mem hi), ?_⟩
  intro m hm
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp
    (ten_singletons.2.1.mem_iff.mpr (List.mem_append_left _ hm))
  rw [← singleton h (List.contains_iff.mp (List.all_eq_true.mp ten_singletons.2.2 i hi))]
  exact z _ (List.mem_map_of_mem (ten_singletons.1.mem_iff.mp
    (List.mem_append_left _ hi)))

set_option maxHeartbeats 1000000 in
/-- In the five selected divisions every site forms a singleton somewhere.
Each mark X is also the outer letter of a block X,Y,X with net mark Y. -/
theorem five_witnesses :
    (List.range 15).all (fun i => (five.flatMap sites).contains [i]) = true ∧
    marks.all (fun x => (five.flatMap sites).any (fun s =>
      s.map letter == [x, label s, x])) = true := by
  decide +kernel

omit [LinearOrder R] [IsOrderedAddMonoid R] in
theorem letter_weights (h : Fits five w t) (i : ℕ) (hi : i ∈ List.range 15) :
    w i = t (letter i) :=
  singleton h (List.contains_iff.mp (List.all_eq_true.mp five_witnesses.1 i hi))

/-- The singleton readings and triples together give t(X)+t(Y)+t(X)=t(Y)
for every X. This also excludes signed compensation between positions. -/
theorem signed (h : Fits five w t) : Vanishes w t := by
  have targets (x : ℕ) (hx : x ∈ marks) : t x = 0 := by
    obtain ⟨s, hs, pair⟩ := List.any_eq_true.mp (List.all_eq_true.mp five_witnesses.2 x hx)
    obtain ⟨d, hd, hd'⟩ := List.mem_flatMap.mp hs
    have read : s.map w = (s.map letter).map t := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i hi
      apply letter_weights h
      exact (aligned (selected.2 hd)).1.mem_iff.mp (List.mem_flatten.mpr ⟨s, hd', hi⟩)
    have eq := h d hd s hd'
    rw [read, beq_iff_eq.mp pair] at eq
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero] at eq
    rw [add_comm (t (label s)), ← add_assoc] at eq
    have sum : t x + t x = 0 := add_right_cancel (eq.trans (zero_add _).symm)
    rcases lt_trichotomy (t x) 0 with neg | z | pos
    · exact False.elim ((add_neg neg neg).ne sum)
    · exact z
    · exact False.elim ((add_pos pos pos).ne' sum)
  exact ⟨fun i hi => (letter_weights h i hi).trans (targets _ (mark_at hi)), targets⟩

/-- The result for all sixteen admissible divisions, including real weights. -/
theorem all_divisions (h : Fits divisions w t) : Vanishes w t :=
  signed (restrict h selected.2)

end R2D.PartI.PositionWeights
