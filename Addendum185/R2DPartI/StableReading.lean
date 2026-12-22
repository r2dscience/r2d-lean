import R2DPartI.Inherited
import R2DPartI.Carry

/-!
# The coarsest reading closed under counted continuations

X is a finite set of readable comparison cuts, not persistent microstates.
Each allowed kind of enclosing comparison a assigns a number of ways of
continuing from x to each cut y. Initial tests and admissible comparisons
are inputs. Relative to those inputs we derive which labels can be merged.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace R2D.PartI.StableReading

variable {X A M : Type} [Fintype X]
variable (read : X → M) (ways : A → X → X → ℕ)

/-- A test with the same value on identified cuts. -/
def Respects (R : X → X → Prop) (f : X → ℕ) :=
  ∀ x y, R x y → f x = f y

def extend (a : A) (f : X → ℕ) (x : X) := ∑ y, ways a x y * f y

def refineBy (R : X → X → Prop) (x y : X) : Prop :=
  R x y ∧ ∀ a f, Respects R f → extend ways a f x = extend ways a f y

/-- At step zero the comparison reads only the specified current label. -/
def same : ℕ → X → X → Prop
  | 0 => fun x y => read x = read y
  | n+1 => refineBy ways (same n)

/-- Stable readings preserve the specified label and all counted
extensions of any test that they can already read. -/
def Stable (R : X → X → Prop) : Prop :=
  Equivalence R ∧ (∀ x y, R x y → read x = read y) ∧
    ∀ a f, Respects R f → Respects R (extend ways a f)

theorem equiv (n : ℕ) : Equivalence (same read ways n) := by
  induction n with
  | zero => exact ⟨fun x => rfl, fun h => Eq.symm h, fun h k => Eq.trans h k⟩
  | succ n ih =>
    refine ⟨fun x => ⟨ih.refl x, fun _ _ _ => rfl⟩, ?_, ?_⟩
    · exact fun h => ⟨ih.symm h.1, fun a f hf => (h.2 a f hf).symm⟩
    · exact fun h k => ⟨ih.trans h.1 k.1, fun a f hf => (h.2 a f hf).trans (k.2 a f hf)⟩

theorem refines_original (n : ℕ) (x y : X) (h : same read ways n x y) :
    read x = read y := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.1

theorem required {R : X → X → Prop} (s : Stable read ways R) (n : ℕ) :
    ∀ x y, R x y → same read ways n x y := by
  induction n with
  | zero => exact s.2.1
  | succ n ih =>
    intro x y h
    refine ⟨ih x y h, fun a f hf => s.2.2 a f ?_ x y h⟩
    exact fun u v huv => hf u v (ih u v huv)

def pairs (n : ℕ) := Finset.univ.filter (fun z : X × X => same read ways n z.1 z.2)

theorem decreases (n : ℕ) : pairs read ways (n+1) ⊆ pairs read ways n := by
  exact fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩

/-- Even the loose bound given by the number of ordered pairs suffices.
Each strict step deletes at least one pair. -/
theorem stops :
    ∃ n ≤ Fintype.card X ^ 2, same read ways (n+1) = same read ways n := by
  have aux (k : ℕ) : ∃ n, n ≤ k + (pairs read ways k).card ∧
      same read ways (n+1) = same read ways n := by
    suffices h : ∀ b k : ℕ, (pairs read ways k).card ≤ b →
        ∃ n, n ≤ k + b ∧ same read ways (n+1) = same read ways n from h _ k le_rfl
    intro b
    induction b with
    | zero =>
      intro j hj
      have eq := Finset.eq_of_subset_of_card_le (decreases read ways j) (by omega)
      refine ⟨j, by omega, ?_⟩
      funext x y
      apply propext
      simpa [pairs] using (show (x,y) ∈ pairs read ways (j+1) ↔
        (x,y) ∈ pairs read ways j by rw [eq])
    | succ b ih =>
      intro j hj
      by_cases e : pairs read ways (j+1) = pairs read ways j
      · refine ⟨j, by omega, ?_⟩
        funext x y
        apply propext
        simpa [pairs] using (show (x,y) ∈ pairs read ways (j+1) ↔
          (x,y) ∈ pairs read ways j by rw [e])
      have lt := Finset.card_lt_card (Finset.ssubset_iff_of_subset (decreases read ways j)
        |>.mpr (by
          by_contra h
          push_neg at h
          apply e
          exact Finset.Subset.antisymm (decreases read ways j) (fun x hx => h x hx)))
      obtain ⟨n,hn,he⟩ := ih (j+1) (by omega)
      exact ⟨n,by omega,he⟩
  obtain ⟨n,hn,eq⟩ := aux 0
  have le := Finset.card_le_univ (pairs read ways 0)
  rw [Fintype.card_prod, ← sq] at le
  exact ⟨n, by omega, eq⟩

theorem stable_at {n : ℕ} (h : same read ways (n+1) = same read ways n) :
    Stable read ways (same read ways n) := by
  refine ⟨equiv read ways n, refines_original read ways n, ?_⟩
  intro a f hf x y xy
  have q : same read ways (n+1) x y := by rwa [h]
  exact q.2 a f hf

theorem permanent {n : ℕ} (h : same read ways (n+1) = same read ways n) (k : ℕ) :
    same read ways (n+k) = same read ways n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, same, ih]
    exact h

def final := same read ways (Fintype.card X ^ 2)

theorem stable_final : Stable read ways (final read ways) := by
  obtain ⟨n,hn,h⟩ := stops read ways
  have e := permanent read ways h (Fintype.card X ^ 2 - n)
  rw [Nat.add_sub_of_le hn] at e
  rw [final, e]
  exact stable_at read ways h

/-- The greatest equivalence in the ordering by inclusion identifies
the most pairs. No other lossless stable grouping can merge more. -/
theorem coarsest {R : X → X → Prop} (s : Stable read ways R) :
    ∀ x y, R x y → final read ways x y :=
  required read ways s _

theorem unique {R : X → X → Prop} (s : Stable read ways R)
    (largest : ∀ S, Stable read ways S → ∀ x y, S x y → R x y) :
    R = final read ways := by
  funext x y
  exact propext ⟨coarsest read ways s x y, largest _ (stable_final read ways) x y⟩

/-- A finite representative of the coarsest reading. -/
def label (x : X) := Finset.univ.filter (final read ways x)

theorem label_iff (x y : X) :
    label read ways x = label read ways y ↔ final read ways x y := by
  have e := (stable_final read ways).1
  constructor
  · intro h
    have hy : y ∈ label read ways y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.refl y⟩
    rw [← h] at hy
    exact (Finset.mem_filter.mp hy).2
  · intro h
    ext z
    simp only [label, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨e.trans (e.symm h), e.trans h⟩

theorem mandatory {D : Type} (p : X → D)
    (s : Stable read ways (fun x y => p x = p y)) :
    Carry.Determines p (label read ways) := by
  rw [Carry.determines_iff]
  exact fun x y h => (label_iff read ways x y).mpr (coarsest read ways s x y h)

def iterate : List A → (X → ℕ) → X → ℕ
  | [], f => f
  | a :: as, f => extend ways a (iterate as f)

/-- Includes every finite sequence of admitted comparison kinds. -/
theorem all_depths (as : List A) (f : X → ℕ) (hf : Respects (final read ways) f) :
    Respects (final read ways) (iterate ways as f) := by
  induction as with
  | nil => exact hf
  | cons a as ih => exact (stable_final read ways).2.2 a _ ih

end R2D.PartI.StableReading
