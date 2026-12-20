import R2DPartI.Returns

/-!
# A surviving distinction with a changed ratio

There are two peers. The enclosing relation admits exactly the joint
returns in which both peers take the same two-step trip 0 → j → 0,
for j in {1, 2, 3}. These are paths of readable macrostate labels.
The enclosing reading distinguishes a visit to 3 from either other visit.
Every admitted joint return and every enclosing label is included.
-/

set_option autoImplicit false
noncomputable section
namespace R2D.PartI.CarryExample
open Carry Returns

def trip (j : Fin 3) : Return (Fin 4) :=
  ⟨⟨2, fun t => if t.val = 1 then j.succ else 0, by
    revert j
    decide⟩, rfl⟩

def mark (j : Fin 3) : Bool := j == 2

abbrev Entry := fun _ : Bool => Return (Fin 4)
def joint (j : Fin 3) : (a : Bool) → Entry a := fun _ => trip j

/-- The enclosing boundary chooses the admissible tuples and their label. -/
def family : Family Bool Bool Entry :=
  fun e w => ∃ j : Fin 3, mark j = e ∧ joint j = w

theorem admitted (j : Fin 3) (a : Bool) :
    IsClosure (S := fun _ => Fin 4) family a (trip j) :=
  ⟨mark j, joint j, ⟨j, rfl, rfl⟩, rfl⟩

/-- The two peers return to the same readable starting point in every case. -/
theorem return_to_zero (j : Fin 3) :
    (trip j).val.state 0 = 0 ∧
    (trip j).val.state (Fin.last (trip j).val.length) = 0 := ⟨rfl, rfl⟩

/-- Select the intermediate label of a two-step return. The default 0 is
never used on admitted returns. -/
def middle (r : Return (Fin 4)) : Fin 4 :=
  if h : 1 < r.val.length + 1 then r.val.state ⟨1, h⟩ else 0

theorem middle_trip (j : Fin 3) : middle (trip j) = j.succ := rfl

theorem distinct : Function.Injective joint := by
  intro i j h
  have e := congrArg (fun w => middle (w false)) h
  exact Fin.succ_injective _ e

/-- Thus Fin 3 indexes all admitted tuples without omissions or repetitions. -/
theorem exhaustive (e : Bool) (w : (a : Bool) → Entry a) (hw : family e w) :
    ∃! j : Fin 3, mark j = e ∧ joint j = w := by
  obtain ⟨j, hj, rfl⟩ := hw
  exact ⟨j, ⟨hj, rfl⟩, fun _ hy => distinct hy.2⟩

theorem full_cover : Function.Surjective mark := by
  intro e
  cases e
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩

def observe (x : Sigma Entry) : Bool := middle x.2 == 3

theorem observed (r : Reading family) : observe r.peerEntry = kappa r := by
  obtain ⟨w, ⟨j, hj, rfl⟩, he⟩ := r.valid
  unfold observe
  rw [← he]
  change (middle (trip j) == 3) = r.occurrence
  rw [middle_trip, ← hj]
  exact (by decide : ∀ i : Fin 3, (i.succ == 3) = mark i) j

/-- The comparison can be recovered from the carried occurrence alone. -/
theorem survives : Determines (kappa (D := family)) (fun r => observe r.peerEntry) := by
  rw [determines_iff]
  intro r s h
  exact (observed r).trans (h.trans (observed s).symm)

/-- Two different trips of the same peer share the first enclosing label. -/
theorem trip_lost : ¬ Determines (kappa (D := family)) Reading.peerEntry := by
  have hx : Permits family false ⟨false, trip 0⟩ :=
    ⟨joint 0, ⟨0, rfl, rfl⟩, rfl⟩
  have hy : Permits family false ⟨false, trip 1⟩ :=
    ⟨joint 1, ⟨1, rfl, rfl⟩, rfl⟩
  apply no_path_on_attained hx hy
  intro h
  have bad := congrArg (fun x : Sigma Entry => middle x.2) h
  exact (by decide : (1 : Fin 4) ≠ 2) bad

/-- Both readings are attained by actual peer closures. -/
theorem attained (e : Bool) : ∃ r : Reading family, observe r.peerEntry = e := by
  obtain ⟨j, rfl⟩ := full_cover e
  let r : Reading family :=
    ⟨mark j, ⟨false, trip j⟩, joint j, ⟨j, rfl, rfl⟩, rfl⟩
  exact ⟨r, observed r⟩

/-- One example of a further enclosing constraint. After false the next
trip can visit 1 or 3. After true it can visit 2 or 3. Each alternative is
another complete joint return in the same family. -/
def next (e : Bool) (j : Fin 3) : Bool :=
  if e then j != 0 else j != 1

theorem future_survives :
    Determines (kappa (D := family)) (fun r => next (observe r.peerEntry)) := by
  rw [determines_iff]
  intro r s h
  rw [observed r, observed s, h]

theorem two_continuations :
    ∀ e : Bool, (Finset.univ.filter (fun j => next e j = true)).card = 2 := by decide

/-- Each class can be followed by either class. There is exactly one
allowed next trip per target class, regardless of the current trip. -/
theorem one_per_target : ∀ e f : Bool,
    (Finset.univ.filter (fun j => next e j = true ∧ mark j = f)).card = 1 := by
  decide

/-- Count every compatible pair once, keeping both trips. -/
def pairs : Finset (Fin 3 × Fin 3) :=
  Finset.univ.filter (fun p => next (mark p.1) p.2 = true)

/-- There are six pairs. The initial trips are extended uniformly,
but the final trips have unequal numbers of compatible predecessors. -/
theorem six_pairs :
    pairs.card = 6 ∧
    (pairs.filter (fun p => mark p.1 = false)).card = 4 ∧
    (pairs.filter (fun p => mark p.1 = true)).card = 2 ∧
    (pairs.filter (fun p => mark p.2 = false)).card = 3 ∧
    (pairs.filter (fun p => mark p.2 = true)).card = 3 := by
  decide

private theorem filter_count {X : Type} [Fintype X] (f : X → Bool) (e : Bool) :
    fiberCount f e = (Finset.univ.filter (fun x => f x = e)).card := by
  unfold fiberCount
  refine Eq.trans ?_ (Fintype.card_subtype (fun x => f x = e))
  congr 1
  exact Subsingleton.elim _ _

/-- Compare the complete joint returns, one count each, with the distinct
carried labels, one count each. Both use the identical binary distinction. -/
theorem counts :
    fiberCount mark false = 2 ∧ fiberCount mark true = 1 ∧
    fiberCount (id : Bool → Bool) false = 1 ∧ fiberCount (id : Bool → Bool) true = 1 := by
  simp only [filter_count]
  decide

theorem changed_ratio :
    fiberCount mark false * fiberCount (id : Bool → Bool) true ≠
    fiberCount mark true * fiberCount (id : Bool → Bool) false := by
  obtain ⟨a, b, c, d⟩ := counts
  rw [a, b, c, d]
  decide

/-- If each label instead carries the number of its admitted joint
returns as a weight, the inherited comparison agrees exactly. -/
theorem inherited (e : Bool) :
    (∑ y : Bool, if y = e then fiberCount mark y else 0) = fiberCount mark e := by
  simp

/-! ## Complete cyclic records of the very same rule

For each record include the last-to-first edge. Records list indices
0, 1, 2 for the three complete trips through 1, 2, 3 respectively.
The positions distinguish successive uses of an admitted trip.
-/

def edges (xs : List (Fin 3)) := xs.zip (xs.drop 1 ++ xs.take 1)

def recordA : List (Fin 3) := [2,1,2,1,0,0,0,0,0,0,2,2]
def recordB : List (Fin 3) := [2,1,2,1,0,0,0,0,2,2,2,2]

/-- Both cycles use all six allowed pairs and no others. -/
theorem same_edges : ∀ i j : Fin 3,
    ((i,j) ∈ edges recordA ↔ (i,j) ∈ pairs) ∧
    ((i,j) ∈ edges recordB ↔ (i,j) ∈ pairs) := by decide

/-- Counting each occurrence in its own place gives different ratios
despite full coverage, even of the compatible pairs. -/
theorem cycle_counts :
    recordA.length = 12 ∧ recordB.length = 12 ∧
    (recordA.map mark).count false = 8 ∧ (recordA.map mark).count true = 4 ∧
    (recordB.map mark).count false = 6 ∧ (recordB.map mark).count true = 6 := by
  decide

end R2D.PartI.CarryExample
