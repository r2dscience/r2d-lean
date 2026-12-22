import R2DProofs.Completions

/-!
# From a finite endpoint comparison to relative resolving power

A span L is compared by repeating one supplied positive step s. The test
marks the first completed step at which the span has been reached or
exceeded. Overshoot may occur. A different test, stopping before overshoot,
is treated separately. The count unit and comparison domain are given.
-/
set_option autoImplicit false
noncomputable section
namespace R2D.Proofs.Span
open Finish Filter
open R2D.PartI.Carry
variable {L s N b : ℕ}

/-- N is the first index at or above the chosen span. -/
def First (L s N : ℕ) := L ≤ N*s ∧ ∀ i < N, i*s < L

theorem first_unique {K : ℕ} (a : First L s N) (d : First L s K) : N = K :=
  le_antisymm (le_of_not_gt fun h => (not_lt_of_ge d.1) (a.2 K h))
    (le_of_not_gt fun h => (not_lt_of_ge a.1) (d.2 N h))

theorem first_exists (L : ℕ) (hs : 0 < s) : ∃ N, First L s N := by
  have h : ∃ i : ℕ, L ≤ i*s := ⟨L, by simpa using Nat.mul_le_mul_left L hs⟩
  exact ⟨Nat.find h,Nat.find_spec h,fun i e => lt_of_not_ge (Nat.find_min h e)⟩

theorem first_le (h : First L s N) (b : ℕ) : N ≤ b ↔ L ≤ b*s :=
  ⟨fun e => h.1.trans (Nat.mul_le_mul_right _ e),
    fun e => le_of_not_gt fun k => (not_lt_of_ge e) (h.2 b k)⟩

/-- b+1 possible complete records, including the origin. No threshold
on a relative offset occurs in the definition. -/
def CanCompare (b L s : ℕ) : Prop :=
  ∃ (N : ℕ) (q : ℕ → Fin (b+1)), First L s N ∧ Stable q N ∧ MarksEnd q N

theorem compare_iff (b L : ℕ) (hs : 0 < s) :
    CanCompare b L s ↔ L ≤ b*s := by
  constructor
  · rintro ⟨N,q,f,h⟩
    exact (first_le f b).mp (Nat.le_of_lt_succ ((capacity N (b+1)).mp ⟨q,h⟩))
  · intro e
    obtain ⟨N,f⟩ := first_exists L hs
    obtain ⟨q,h⟩ := (capacity N (b+1)).mpr (Nat.lt_succ_of_le ((first_le f b).mpr e))
    exact ⟨N,q,f,h⟩

/-- One bounded counter works for every permitted span. Its update uses
only its current label. It need not know any source, path or final index. -/
def dial (b n : ℕ) : Fin (b+1) := ⟨min n b, Nat.lt_succ_of_le (min_le_right _ _)⟩
def advance (b : ℕ) (i : Fin (b+1)) := dial b (i.val+1)

theorem tick (b n : ℕ) : advance b (dial b n) = dial b (n+1) := by
  apply Fin.ext
  simp only [advance,dial]
  omega

theorem one_counter (b L : ℕ) (hs : 0 < s) :
    CanCompare b L s ↔ ∃ N, First L s N ∧ Stable (dial b) N ∧ MarksEnd (dial b) N := by
  constructor
  · intro h
    obtain ⟨N,f⟩ := first_exists L hs
    have n := (first_le f b).mpr ((compare_iff b L hs).mp h)
    refine ⟨N,f,(finish_iff _ _).mp ?_⟩
    intro i j a c e
    simpa [dial,min_eq_left (a.trans n),min_eq_left (c.trans n)] using congrArg Fin.val e
  · rintro ⟨N,f,e⟩
    exact ⟨N,dial b,f,e⟩

/-- If instead only completed copies contained in the span are counted,
the last full step has index floor(L/s). The two criteria differ whenever
a remainder takes the result past the available capacity. -/
theorem contained (b L : ℕ) (hs : 0 < s) :
    (∃ q : ℕ → Fin (b+1), Stable q (L/s) ∧ MarksEnd q (L/s)) ↔ L < (b+1)*s := by
  rw [capacity, Nat.div_lt_iff_lt_mul hs]

theorem remainder :
    (∃ q : ℕ → Fin 3, Stable q (5/2) ∧ MarksEnd q (5/2)) ∧ ¬ CanCompare 2 5 2 := by
  rw [show 3 = 2+1 from rfl, contained 2 5 (by decide),compare_iff 2 5 (by decide)]
  decide

/-- An exact comparison without a uniform capacity ceiling can always
be supplied for the unit step by taking one additional label per step. -/
theorem growing : (∀ L, CanCompare L L 1) ∧ ¬ ∃ b, ∀ L, CanCompare b L 1 := by
  constructor
  · intro L
    rw [compare_iff L L (by decide)]
    simp
  · rintro ⟨b,h⟩
    have z := (compare_iff b (b+1) (by decide : 0 < 1)).mp (h _)
    omega

/-- The same lower bound is forced by an enclosing reading allowing
many different realizations and matching only their possible next labels. -/
theorem branching {X : Type} {R : X → X → Prop} {a : X} {done : X → Prop}
    {q : X → Fin (b+1)} (f : First L s N)
    (u : Completions.Uniform R a done N)
    (h : Completions.Respects R done q)
    (p : Completions.Remaining R done a N) : L ≤ b*s := by
  have k := Completions.range_bound (Completions.exact_of_respects u h) p
  rw [Fintype.card_fin] at k
  exact (first_le f b).mp (Nat.le_of_lt_succ k)

end R2D.Proofs.Span
