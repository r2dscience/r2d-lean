import R2DProofs.RecursivePairs
import R2DPartI.Inherited

/-!
# What separate multiplicities can decide before joint data are known

The variables are evaluated on one fixed finite set of realizations.
"All assignments" below is a mathematical comparison over pairings with
the given marginal counts. An enclosure can impose further restrictions.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace R2D.Proofs.MultiplicityTest
open R2D.PartI R2D.PartI.Carry R2D.PartI.Inherited
variable {X Q U : Type} [Fintype X] [Fintype Q] (s : X → Q) (u : X → U)

omit [Fintype Q] [Fintype X] in
/-- No relabeling of empty classes is required for Determines. Here we
can extend a decoder outside the attained classes when U is inhabited. -/
theorem extend_decoder [Nonempty U] (h : Determines s u) :
    ∃ f : Q → U, u = f ∘ s := by
  obtain ⟨d,k⟩ := h
  let f (q : Q) := if a : ∃ x, s x = q then d ⟨q,a⟩ else Classical.arbitrary U
  refine ⟨f,funext fun x => ?_⟩
  simp only [Function.comp_apply,f,dif_pos (show ∃ y, s y = s x from ⟨x,rfl⟩)]
  exact (k x).symm

/-- A possible decoder assigns entire surviving classes to target classes.
The resulting target counts must be exactly the prescribed ones. -/
theorem regroup [Nonempty U] :
    (∃ v : X → U, fiberCount v = fiberCount u ∧ Determines s v) ↔
    ∃ f : Q → U, push f (fiberCount s) = fiberCount u := by
  constructor
  · rintro ⟨v,h,k⟩
    obtain ⟨f,rfl⟩ := extend_decoder s v k
    exact ⟨f,(funext (inherited_count s f)).trans h⟩
  · rintro ⟨f,h⟩
    refine ⟨f ∘ s,(funext (inherited_count s f)).symm.trans h,?_⟩
    exact (determines_iff _ _).mpr fun _ _ e => congrArg f e

theorem indivisible [Nonempty U] {d : ℕ}
    (hd : ∀ q, d ∣ fiberCount s q) (z : U) (bad : ¬ d ∣ fiberCount u z) :
    ¬ Determines s u := by
  intro k
  obtain ⟨f,h⟩ := (regroup s u).mp ⟨u,rfl,k⟩
  apply bad
  rw [← h,push]
  exact Finset.dvd_sum fun q _ => by split <;> simp [hd]

private theorem permuted (p : Equiv.Perm X) :
    fiberCount (u ∘ p) = fiberCount u := by
  funext z
  let e : {x // (u ∘ p) x = z} ≃ {x // u x = z} :=
    { toFun := fun x => ⟨p x.val,x.property⟩
      invFun := fun y => ⟨p.symm y.val,by simp [y.property]⟩
      left_inv := fun x => Subtype.ext (p.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (p.apply_symm_apply y.val) }
  exact Fintype.card_congr e

omit [Fintype Q] in
/-- With only the two separate count profiles fixed, recovery is forced
for every pairing exactly in the two degenerate cases below. -/
theorem forced :
    (∀ v : X → U, fiberCount v = fiberCount u → Determines s v) ↔
      Function.Injective s ∨ ∀ x y, u x = u y := by
  constructor
  · intro all
    by_cases h : Function.Injective s
    · exact Or.inl h
    right
    unfold Function.Injective at h
    push_neg at h
    obtain ⟨a,b,e,d⟩ := h
    have base := (determines_iff _ _).mp (all u rfl) a b e
    have k (x : X) : u x = u b := by
      by_cases q : x = b
      · rw [q]
      have t := (determines_iff _ _).mp
        (all _ (permuted u (Equiv.swap a x))) a b e
      simpa only [Function.comp_apply,Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne d.symm (Ne.symm q)] using t
    exact fun x y => (k x).trans (k y).symm
  · rintro (h|h) v counts
    · exact (determines_iff _ _).mpr fun _ _ e => congrArg v (h e)
    have val (x y : X) : v x = u y := by
      have pos : 0 < fiberCount v (v x) :=
        Fintype.card_pos_iff.mpr ⟨⟨x,rfl⟩⟩
      rw [counts] at pos
      obtain ⟨⟨i,e⟩⟩ := Fintype.card_pos_iff.mp pos
      exact e.symm.trans (h i y)
    exact (determines_iff _ _).mpr fun x y _ => (val x x).trans (val y x).symm

/-- Six realizations, two readings each. Sizes (3,3) cannot form
(2,4), and (2,4) cannot form (3,3). No pair data needed. -/
theorem six (s u : X → Bool)
    (a : ∀ i, fiberCount s i = 3) (b : fiberCount u false = 2)
    (c : fiberCount u true = 4) :
    ¬ Determines s u ∧ ¬ Determines u s := by
  constructor
  · apply indivisible s u (d := 3) (fun q => by rw [a]) false
    rw [b]
    decide
  · apply indivisible u s (d := 2) (by intro q; cases q <;> simp [b,c]) false
    rw [a]
    decide

private theorem count_eq (z : U) :
    fiberCount u z = Nat.card {x // u x = z} := by
  unfold fiberCount
  rw [Nat.card_eq_fintype_card]

open RecursivePairs in
/-- Every ratio of counts read from the enclosing label survives the
unit change in *both* of the two-to-one families, at every depth. -/
theorem same_ratios (l : Bool) (n : ℕ) (T : Type) (read : Bool → T) :
    Preserves (top l n) read := by
  apply (every_iff (top l n)).mpr
  refine ⟨2^n,fun y => ?_⟩
  exact (count_eq (top l n) y).trans (multiplicity l n y)

end R2D.Proofs.MultiplicityTest
