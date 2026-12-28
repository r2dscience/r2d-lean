/-
R²D • When does a completed passage retain the number of returns?
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

/-!
The first test allows any family of admitted histories and any observation.
There is no assumption that histories with equal current observations have
the same legal continuations. The later graph results explicitly specialize
to a domain in which successive edges may be joined at a common full vertex.
A vertex can include additional context hidden by the observation.
All edge weights count completed returns and may be zero.
-/

namespace R2D.Passage

variable {S V : Type}

/-- D s n says that an admitted history ends at s with total n.
    Distinct histories with the same answer and total can be merged here. -/
def Tally (D : S → Nat → Prop) (view : S → V) (read : V → Nat) : Prop :=
  ∀ ⦃s n⦄, D s n → read (view s) = n

def Unambiguous (D : S → Nat → Prop) (view : S → V) : Prop :=
  ∀ ⦃s t n m⦄, D s n → D t m → view s = view t → n = m

variable {D : S → Nat → Prop} {view : S → V} {read : V → Nat}
  {s t : S} {m n : Nat}

theorem equal_answers (h : Tally D view read) : Unambiguous D view := by
  intro x y a b hx hy e
  exact (h hx).symm.trans ((congrArg read e).trans (h hy))

/-- Existence, with no algorithm assumed. Only attained answers constrain
    the reading. We assign zero to an unattained answer. -/
theorem tally_iff (D : S → Nat → Prop) (view : S → V) :
    (∃ f, Tally D view f) ↔ Unambiguous D view := by
  classical
  constructor
  · rintro ⟨f,h⟩
    exact equal_answers h
  · intro h
    let attained (v : V) := ∃ k x, D x k ∧ view x = v
    refine ⟨fun v => if hv : attained v then Classical.choose hv else 0, ?_⟩
    intro x a hx
    have hv : attained (view x) := ⟨a,x,hx,rfl⟩
    simp only [dif_pos hv]
    obtain ⟨y,hy,he⟩ := Classical.choose_spec hv
    exact h hy hx he

theorem distinct_totals (hs : D s n) (ht : D t m) (e : view s = view t)
    (ne : n ≠ m) : ¬ ∃ f, Tally D view f := by
  rintro ⟨f,h⟩
  exact ne (equal_answers h hs ht e)

/-- A later answer can suffice even when an earlier, less detailed one
    cannot. A function of the earlier one alone cannot effect this. -/
theorem postprocess {W : Type} {g : V → W} {f : W → Nat}
    (h : Tally D (g ∘ view) f) : Tally D view (f ∘ g) := by
  intro x a hx
  exact h hx

/-- Each use of extend must have an admitted edge E x k y.
    Include any restrictions on future joins in the vertex type S. -/
inductive Path (E : S → Nat → S → Prop) (start : S) : S → Nat → Prop where
  | empty : Path E start start 0
  | extend {x y : S} {a k : Nat} :
      Path E start x a → E x k y → Path E start y (a + k)

variable {E : S → Nat → S → Prop} {o : S} {k : Nat}

theorem join (u : Path E o s n) (v : Path E s t m) : Path E o t (n+m) := by
  induction v with
  | empty => exact u
  | extend _ e ih =>
    rw [← Nat.add_assoc]
    exact Path.extend ih e

/-- Only reachable edges impose equations. The displayed reading must
    advance by the edge count, even when the observation forgets context. -/
def Potential (E : S → Nat → S → Prop) (o : S) (view : S → V) (read : V → Nat) : Prop :=
  read (view o) = 0 ∧
  ∀ ⦃x y n k⦄, Path E o x n → E x k y → read (view y) = read (view x) + k

theorem tally_iff_potential :
    Tally (Path E o) view read ↔ Potential E o view read := by
  constructor
  · intro h
    refine ⟨h Path.empty, ?_⟩
    intro x y a b p e
    rw [h (Path.extend p e), h p]
  · intro h x a p
    induction p with
    | empty => exact h.1
    | extend p e ih => rw [h.2 p e,ih]

theorem potential_iff (E : S → Nat → S → Prop) (o : S) (view : S → V) :
    (∃ f, Potential E o view f) ↔ Unambiguous (Path E o) view := by
  simp only [← tally_iff_potential]
  exact tally_iff _ _

/-- Returning to the same *visible* answer after a positive increment
    rules out an exact tally from that answer, with any choice of labels. -/
theorem positive_return (p : Path E o s n) (q : Path E s t k)
    (pos : 0 < k) (e : view s = view t) :
    ¬ ∃ f, Tally (Path E o) view f :=
  distinct_totals p (join p q) e (by omega)

theorem full_reset (p : Path E o s n) (q : Path E s s k) (pos : 0 < k)
    (view : S → V) : ¬ ∃ f, Tally (Path E o) view f :=
  positive_return p q pos rfl

/-- A four-vertex diamond. Both routes use two edges. The first edge
    of the upper route records no completed return. -/
inductive Mark where
  | origin | upper | lower | finish
  deriving DecidableEq

inductive Edge : Mark → Nat → Mark → Prop where
  | up : Edge .origin 0 .upper
  | down : Edge .origin 1 .lower
  | fromUp : Edge .upper 1 .finish
  | fromDown : Edge .lower 1 .finish

def level : Mark → Nat
  | .origin => 0
  | .upper | .lower => 1
  | .finish => 2

theorem strictly_forward {x y : Mark} (e : Edge x k y) : level x < level y := by
  cases e <;> decide

theorem path_forward {x y : Mark} (p : Path Edge x y k) :
    (x = y ∧ k = 0) ∨ level x < level y := by
  induction p with
  | empty => exact Or.inl ⟨rfl,rfl⟩
  | extend _ e ih =>
    right
    rcases ih with ⟨rfl,_⟩ | smaller
    · exact strictly_forward e
    · exact Nat.lt_trans smaller (strictly_forward e)

theorem no_positive_loop {x : Mark} (p : Path Edge x x k) : k = 0 := by
  rcases path_forward p with ⟨_,h⟩ | h
  · exact h
  · exact False.elim (Nat.lt_irrefl _ h)

theorem once : Path Edge .origin .finish 1 :=
  Path.extend (Path.extend Path.empty Edge.up) Edge.fromUp

theorem twice : Path Edge .origin .finish 2 :=
  Path.extend (Path.extend Path.empty Edge.down) Edge.fromDown

theorem diamond_fails (view : Mark → V) :
    ¬ ∃ f, Tally (Path Edge .origin) view f :=
  distinct_totals once twice rfl (by decide)

theorem no_loop_insufficient :
    (∀ ⦃x k⦄, Path Edge x x k → k = 0) ∧
    ¬ ∃ f, Potential Edge .origin id f := by
  refine ⟨fun _ _ p => no_positive_loop p, ?_⟩
  rintro ⟨f,h⟩
  exact diamond_fails id ⟨f,tally_iff_potential.mpr h⟩

end R2D.Passage
