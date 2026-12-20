import R2DPartI.NetMarks

/-!
# Recovering the identity of a completed block from the admissible wholes

A word records the elementary changes in one block in the distinguished
passage of Addendum 171. A local label is fixed for that word across the
sixteen possible divisions. In one selected division we require different
places to remain distinguishable. The labels do not include a passage
index. That index is restored separately when counting repeated instances.

The separation hypothesis is stronger than merely having a readable
macrostate. Distinct occurrences in a passage can in general share a type.
The theorem asks for the smallest vocabulary that distinguishes all five
places without storing the choice of division in the word label.
-/

set_option autoImplicit false
namespace R2D.PartI.CarriedIdentity
open Divisions NetMarks

abbrev Word := List ℕ

/-- All local words, forgetting their division and starting cut. -/
def vocabulary : List Word := (divisions.flatMap blocks).dedup

theorem size : vocabulary.length = 25 := by decide +kernel

theorem appears {w : Word} :
    w ∈ vocabulary ↔ ∃ d ∈ divisions, w ∈ blocks d := by
  simp [vocabulary]

/-- A local code must separate all the places in each possible whole. -/
def Separates {Y : Type} (f : Word → Y) : Prop :=
  ∀ d ∈ divisions, ((blocks d).map f).Nodup

theorem net_separates : Separates net := by
  intro d hd
  exact (division_perm hd).nodup_iff.mpr (by decide)

theorem five {d : List ℕ} (h : d ∈ divisions) : (blocks d).length = 5 := by
  simpa only [word, List.length_map] using (division_perm h).length_eq

theorem minimum {Y : Type} [Fintype Y] {f : Word → Y} (sep : Separates f) :
    5 ≤ Fintype.card Y := by
  have hd : [0,3,6,9,12] ∈ divisions := by decide
  simpa only [List.length_map, five hd] using (sep _ hd).length_le_card

theorem net_image : (vocabulary.map net).eraseDups.Perm marks := by
  decide +kernel

/-- Each singleton is an anchor. To force the label of w, find a division
containing w whose other four members each occur alongside the anchor in
some allowed division. All tests here are on words and memberships. -/
def together (x y : Word) : Bool :=
  divisions.any fun d => (blocks d).contains x && (blocks d).contains y

def witness (w : Word) : Bool :=
  divisions.any fun d => (blocks d).contains w &&
    (blocks d).all fun x => x == w || (x != [net w] && together x [net w])

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 8192 in
theorem certificate : vocabulary.all witness = true := by decide +kernel

theorem anchors : marks.all (fun a => marks.all fun b => a == b || together [a] [b]) = true := by
  decide +kernel

variable {Y : Type} {f : Word → Y}

theorem adjacent (sep : Separates f) {x y : Word} (co : together x y = true)
    (eq : f x = f y) : x = y := by
  obtain ⟨d, hd, hs⟩ := List.any_eq_true.mp co
  simp only [Bool.and_eq_true, List.contains_iff] at hs
  exact List.inj_on_of_nodup_map (sep d hd) hs.1 hs.2 eq

theorem anchor_injective (sep : Separates f) {a b : ℕ}
    (ha : a ∈ marks) (hb : b ∈ marks) (eq : f [a] = f [b]) : a = b := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp anchors a ha) b hb
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact beq_iff_eq.mp h
  · simpa using adjacent sep h eq

theorem belongs {w : Word} (hw : w ∈ vocabulary) : net w ∈ marks := by
  obtain ⟨d,hd,hw⟩ := appears.mp hw
  exact (division_perm hd).mem_iff.mp (List.mem_map_of_mem hw)

variable [Fintype Y]

theorem all_used (sep : Separates f) (small : Fintype.card Y ≤ 5)
    {d : List ℕ} (hd : d ∈ divisions) (y : Y) : ∃ x ∈ blocks d, f x = y := by
  classical
  have h : ((blocks d).map f).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup (sep d hd), List.length_map, five hd,
      le_antisymm small (minimum sep)]
  exact List.mem_map.mp (List.mem_toFinset.mp (h.symm ▸ Finset.mem_univ y))

/-- All five-label solutions, including codes unrelated to colors in
their definition, agree on the anchor of every local word. -/
theorem forced (sep : Separates f) (small : Fintype.card Y ≤ 5)
    {w : Word} (hw : w ∈ vocabulary) : f w = f [net w] := by
  obtain ⟨d,hd,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp certificate w hw)
  simp only [Bool.and_eq_true] at h
  obtain ⟨_,rest⟩ := h
  obtain ⟨x,hx,ex⟩ := all_used sep small hd (f [net w])
  have r := List.all_eq_true.mp rest x hx
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne] at r
  rcases r with r | ⟨ne,co⟩
  · exact r ▸ ex
  · exact False.elim (ne (adjacent sep co ex))

/-- The equivalence relation on local words is determined uniquely. -/
theorem unique (sep : Separates f) (small : Fintype.card Y ≤ 5)
    {x y : Word} (hx : x ∈ vocabulary) (hy : y ∈ vocabulary) :
    f x = f y ↔ net x = net y := by
  rw [forced sep small hx, forced sep small hy]
  exact ⟨anchor_injective sep (belongs hx) (belongs hy), fun e => by rw [e]⟩

/-- A whole instance index is part of the enclosing realization domain.
Its equality is independent of equality of local word labels. -/
def token {P : Type} (g : Word → Y) (p : P) (w : Word) := (p,g w)

theorem same_instance {P : Type} (sep : Separates f) (small : Fintype.card Y ≤ 5)
    {x y : Word} (hx : x ∈ vocabulary) (hy : y ∈ vocabulary) (p q : P) :
    token f p x = token f q y ↔ p = q ∧ net x = net y := by
  simp only [token, Prod.mk.injEq, unique sep small hx hy]

/-- The same cut can start different local blocks in different wholes. -/
theorem different_first :
    let a := [0,3,6,9,12]
    let b := [0,1,2,13,14]
    a ∈ divisions ∧ b ∈ divisions ∧
    (word a).head? = some 4 ∧ (word b).head? = some 1 ∧
    (blocks a).flatten = passage ∧ (blocks b).flatten = passage := by decide +kernel

end R2D.PartI.CarriedIdentity
