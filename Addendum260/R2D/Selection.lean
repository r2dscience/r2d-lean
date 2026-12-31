import R2D.Reset

/-! A bare set and its size do not select a boundary. -/
namespace R2D.Addendum260.Selection
open Replacement Counts Reset

variable {X : Type}

def exchange [DecidableEq X] (u v x : X) :=
  if x = u then v else if x = v then u else x

theorem involution [DecidableEq X] (u v x : X) :
    exchange u v (exchange u v x) = x := by
  by_cases h : x = u
  · subst x
    by_cases k : v = u
    · subst v
      simp [exchange]
    · simp [exchange,k]
  · by_cases k : x = v
    · subst x
      simp [exchange,h]
    · simp [exchange,h,k]

/-- Invariance of the unlabeled pairing, even allowing the names 0 and 1
to change. A symmetry may exchange whole classes. -/
def Invariant (f : X → Bool) : Prop :=
  ∀ σ : X → X, (∀ x, σ (σ x) = x) →
    ∀ x y, f x = f y → f (σ x) = f (σ y)

theorem breaks_pair {f : X → Bool} {x y z : X} (xy : x ≠ y) (same : f x = f y)
    (diff : f x ≠ f z) : ¬ Invariant f := by
  classical
  intro h
  have xz : x ≠ z := fun e => diff (congrArg f e)
  have e := h (exchange y z) (involution y z) x y same
  exact diff (by simpa [exchange,xy,xz] using e)

theorem no_canonical_bit {f : X → Bool} (onto : Onto f)
    {a b c : X} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : ¬ Invariant f := by
  have breakAny : ∀ x y, x ≠ y → f x = f y → ¬ Invariant f := by
    intro x y ne eq
    obtain ⟨z,hz⟩ := onto (!(f x))
    apply breaks_pair (z := z) ne eq
    rw [hz]
    cases f x <;> decide
  by_cases e : f a = f b
  · exact breakAny _ _ ab e
  by_cases h : f a = f c
  · exact breakAny _ _ ac h
  apply breakAny _ _ bc
  cases ha : f a <;> cases hb : f b <;> cases hc : f c <;> simp_all

/-- Four records, one parent answer, two incompatible local pairings. -/
abbrev Addr := Bool × Bool
def A : Addr := (false,false)
def B : Addr := (false,true)
def C : Addr := (true,false)
def D : Addr := (true,true)
def row (x : Addr) := x.1
def col (x : Addr) := x.2
def positions := [A,B,C,D]
def profile (f : Addr → Bool) :=
  ((positions.filter (fun x => !(f x))).length, (positions.filter f).length)

theorem balanced : profile row = (2,2) ∧ profile col = (2,2) := by decide

theorem different_replacements :
    row A = row B ∧ col A ≠ col B ∧ row A ≠ row C ∧ col A = col C := by decide

theorem crossed : ¬ Factors row col ∧ ¬ Factors col row := by
  exact ⟨fun h => different_replacements.2.1 (constant_on_fibers h A B rfl),
         fun h => different_replacements.2.2.1 (constant_on_fibers h A C rfl)⟩

theorem no_count_rule :
    ¬ ∃ test : (Nat × Nat) → Addr → Addr → Prop,
      ∀ f : Addr → Bool, ∀ x y, test (profile f) x y ↔ f x = f y := by
  rintro ⟨test,h⟩
  have hAB := (h row A B).2 rfl
  rw [balanced.1, ← balanced.2] at hAB
  exact different_replacements.2.1 ((h col A B).1 hAB)

theorem same_distribution : (positions.map row).Perm (positions.map col) := by
  exact List.Perm.cons false (List.Perm.swap true false [true])

/-- A specified replacement graph, rather than its list of component sizes,
selects the partition in this example. -/
def rowEdge (x y : Addr) : Prop := y = (x.1, !x.2)

theorem row_exact : Exact rowEdge row := by
  intro x y
  constructor
  · rcases x with ⟨a,b⟩
    rcases y with ⟨c,d⟩
    intro e
    change a = c at e
    subst c
    cases b <;> cases d
    · exact .refl _
    · exact .edge rfl
    · exact .edge rfl
    · exact .refl _
  · exact stable_closure (E := rowEdge) (f := row) (by rintro u _ rfl; rfl)

theorem row_surjective : Onto row := fun a => ⟨(a,false),rfl⟩

theorem row_count : HasCount rowEdge 2 :=
  count_iff_binary.mpr ⟨row, row_surjective,row_exact⟩

theorem one_test : Stable rowEdge row ∧ ¬ Stable rowEdge col :=
  ⟨exact_stable row_exact, fun h => different_replacements.2.1 (h A B rfl)⟩

end R2D.Addendum260.Selection
