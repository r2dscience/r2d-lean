import R2DPartI.Boundary
import R2DPartI.Carry
import R2DPartI.Realization

/-!
# Two simultaneous structures under one enclosing occurrence

True denotes class A and false class B. A place is one of five simultaneous
occupied sites. There is no order of replacements on these sites. A peer
entry records just its local class. The enclosing occurrence specifies a
strict majority class with the other class also represented. Its instance
index is distinct from the majority label.

The same eight actual local instances are used throughout. This fixes the
occurrence map itself, not just its cardinality. Each occupied site reads
one admitted native alternative. The sites need not be distinct occurrences.
-/

set_option autoImplicit false
noncomputable section
namespace R2D.PartI.StructuralExample
open Realization

abbrev Place := Fin 5
abbrev Pattern := Place → Bool
abbrev Events := (Bool × Bool) × Bool

def owner : Boundary (Bool × Bool) Bool := Boundary.unrestricted Prod.fst

def actual (p : Pattern) : owner.Realization Events Place where
  occurs e := ⟨e.1, trivial⟩
  occupies s := ⟨(p s, false), trivial⟩

private theorem by_filter {X : Type} [Fintype X] (f : X → Bool) (i : Bool) :
    fiberCount f i = (Finset.univ.filter (fun x => f x = i)).card := by
  unfold fiberCount
  refine Eq.trans ?_ (Fintype.card_subtype (fun x => f x = i))
  congr 1
  exact Subsingleton.elim _ _

theorem native (i : Bool) : owner.W i = 2 := by
  rw [owner, Boundary.unrestricted_W, by_filter]
  cases i <;> decide +kernel

theorem fixed_instances (p q : Pattern) :
    (actual p).occurs = (actual q).occurs ∧ (actual p).native = (actual q).native :=
  ⟨rfl,rfl⟩

theorem occurrences (p : Pattern) (i : Bool) : (actual p).nu i = 4 := by
  change fiberCount (fun e : Events => e.1.1) i = 4
  rw [by_filter]
  cases i <;> decide +kernel

def dτ (p : Pattern) : ℝ := Real.log (((actual p).nu true : ℝ) / (actual p).nu false)

theorem exact_p1 (p : Pattern) :
    Proportional (dτ p) (Real.log ((owner.W true : ℝ) / owner.W false)) 0 := by
  norm_num [Proportional, dτ, occurrences, native, Real.log_one]

def sites (p : Pattern) (i : Bool) := (Finset.univ.filter (fun s => p s = i)).card

theorem occupied (p : Pattern) (i : Bool) : (actual p).occupancy i = sites p i :=
  by_filter p i

def family : Carry.Family (Bool × ℕ) Place (fun _ => Bool) :=
  fun e p => sites p (!e.1) < sites p e.1 ∧ 0 < sites p (!e.1)

def instanceA : Bool × ℕ := (true, 0)

/-- Every mixed pattern with an A majority is allowed. -/
theorem allowed_iff (p : Pattern) :
    family instanceA p ↔
      (actual p).occupancy false < (actual p).occupancy true ∧
        0 < (actual p).occupancy false := by
  rw [occupied, occupied]
  rfl

theorem unique_mode {p : Pattern} (h : family instanceA p) :
    (actual p).mode true ∧ ¬ (actual p).mode false := by
  have lt := ((allowed_iff p).mp h).1
  refine ⟨?_, fun f => not_le_of_gt lt (f true)⟩
  intro i
  cases i
  · exact lt.le
  · exact le_rfl

/-- Exactly two possible pairs of occupied counts, both realized below. -/
theorem profiles (p : Pattern) :
    family instanceA p ↔
      ((actual p).occupancy true = 4 ∧ (actual p).occupancy false = 1) ∨
      ((actual p).occupancy true = 3 ∧ (actual p).occupancy false = 2) := by
  have sum := (actual p).occupancy_total
  rw [Fintype.sum_bool, Fintype.card_fin] at sum
  rw [allowed_iff]
  omega

def four : Pattern := fun s => decide (s.val < 4)
def three : Pattern := fun s => decide (s.val < 3)

theorem observed :
    (actual four).occupancy true = 4 ∧ (actual four).occupancy false = 1 ∧
    (actual three).occupancy true = 3 ∧ (actual three).occupancy false = 2 := by
  simp only [occupied]
  decide +kernel

theorem permitted : family instanceA four ∧ family instanceA three := by
  obtain ⟨a,b,c,d⟩ := observed
  exact ⟨(profiles four).mpr (.inl ⟨a,b⟩), (profiles three).mpr (.inr ⟨c,d⟩)⟩

def read {p : Pattern} (h : family instanceA p) (s : Place) : Carry.Reading family :=
  ⟨instanceA, ⟨s,p s⟩, Carry.representative h s⟩

/-- Peer 3 changes its readable entry with the same enclosing instance
and the same unique A mode. All five peer readings carry that instance. -/
theorem same_carry :
    (∀ s, Carry.kappa (read permitted.1 s) = instanceA ∧
      Carry.kappa (read permitted.2 s) = instanceA) ∧
    (read permitted.1 3).peerEntry ≠ (read permitted.2 3).peerEntry ∧
    (actual four).mode true ∧ (actual three).mode true := by
  refine ⟨fun _ => ⟨rfl,rfl⟩, ?_, (unique_mode permitted.1).1, (unique_mode permitted.2).1⟩
  intro h
  have e : true = false := congrArg (fun x => x.2) h
  contradiction

/-- A separate ambiguity persists even after the occupied counts are fixed. -/
theorem counts_leave_sites_open :
    ∃ p : Pattern, family instanceA p ∧ p ≠ four ∧
      (actual p).occupancy = (actual four).occupancy := by
  let p : Pattern := fun s => decide (s.val ≠ 0)
  refine ⟨p, ?_, ?_, ?_⟩
  · change sites p false < sites p true ∧ 0 < sites p false
    unfold p
    decide +kernel
  · intro h
    have e : false = true := congrFun h 0
    contradiction
  · funext i
    rw [occupied, occupied]
    unfold p
    cases i <;> decide +kernel

def dG (p : Pattern) : ℝ :=
  Real.log (((actual p).occupancy true : ℝ) / (actual p).occupancy false)

theorem different_ratios : dG three < dG four := by
  obtain ⟨a,b,c,d⟩ := observed
  unfold dG
  rw [a,b,c,d]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Either ratio can be matched by choosing a bias afterwards. There is
no single bias that supplies both under the same occurrence reading. -/
theorem no_common_bias (bias : ℝ) :
    ¬ (BiasedOccupancy (dG four) (dτ four) bias ∧
       BiasedOccupancy (dG three) (dτ three) bias) := by
  rintro ⟨a,b⟩
  exact different_ratios.ne (Eq.trans b (Eq.symm a))

/-- A separate possible-site comparison counts each pair of a permitted
pattern and a simultaneous position once. -/
def catalogue : Finset Pattern :=
  Finset.univ.filter (fun p : Pattern => sites p false < sites p true ∧ 0 < sites p false)

theorem membership (p : Pattern) : p ∈ catalogue ↔ family instanceA p := by
  rw [catalogue, Finset.mem_filter, and_iff_right (Finset.mem_univ p)]
  rfl

def possible (i : Bool) := ∑ p ∈ catalogue, sites p i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem possible_counts :
    catalogue.card = 15 ∧ possible true = 50 ∧ possible false = 25 := by
  decide +kernel

/-- Even the full possible-site ratio, used here with no additional
retention correction, is attained by neither single configuration. -/
theorem between : dG three < Real.log ((possible true : ℝ) / possible false) ∧
    Real.log ((possible true : ℝ) / possible false) < dG four := by
  obtain ⟨a,b,c,d⟩ := observed
  obtain ⟨_,e,f⟩ := possible_counts
  unfold dG
  rw [a,b,c,d,e,f]
  constructor <;> exact Real.log_lt_log (by norm_num) (by norm_num)

/-- The possible-site ratio at equal native counts and zero retention
would predict an aggregate value. Applying it to an individual structure
is incompatible with the five occupied places in this model. -/
theorem single_structure {p : Pattern} (h : family instanceA p) :
    ¬ BiasedOccupancy (dG p) (dτ p) (Real.log ((possible true : ℝ) / possible false)) := by
  have z : dτ p = 0 := by norm_num [dτ, occurrences, Real.log_one]
  rw [BiasedOccupancy, z, zero_add]
  obtain ⟨a,b,c,d⟩ := observed
  rcases (profiles p).mp h with ⟨u,v⟩ | ⟨u,v⟩
  · have eq : dG p = dG four := by unfold dG; rw [u,v,a,b]
    rw [eq]
    exact between.2.ne'
  · have eq : dG p = dG three := by unfold dG; rw [u,v,c,d]
    rw [eq]
    exact between.1.ne

end R2D.PartI.StructuralExample
