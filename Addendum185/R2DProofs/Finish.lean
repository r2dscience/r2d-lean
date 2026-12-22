import R2DProofs.Resolution

/-!
# A single finish and a repeated unit

The indices are a mathematical comparison family. They need not appear on
a dial. Agreement at successive positions is a property of the enclosing
classification under a common extension. It is not a dynamic law.
-/
set_option autoImplicit false
noncomputable section
namespace R2D.Proofs.Finish
open R2D.PartI.Carry
variable {Y : Type}

/-- Exact recovery on the inclusive range 0 through N. -/
def Exact (q : ℕ → Y) (N : ℕ) : Prop :=
  ∀ i j, i ≤ N → j ≤ N → q i = q j → i = j

/-- A further instance of the same unit cannot split two equal records
when the extension is admissible for both. -/
def Stable (q : ℕ → Y) (N : ℕ) : Prop :=
  ∀ i j, i < N → j < N → q i = q j → q (i+1) = q (j+1)

/-- Only the end needs to be distinguishable from earlier positions. -/
def MarksEnd (q : ℕ → Y) (N : ℕ) : Prop :=
  ∀ i, i < N → q i ≠ q N

theorem recover (q : ℕ → Y) (N : ℕ) :
    Exact q N ↔ Determines (fun i : Fin (N+1) => q i.val) Fin.val := by
  rw [determines_iff]
  exact ⟨fun h i j => h _ _ (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt),
    fun h i j a b => h ⟨i,Nat.lt_succ_of_le a⟩ ⟨j,Nat.lt_succ_of_le b⟩⟩

theorem endpoint (q : ℕ → Y) (N : ℕ) :
    MarksEnd q N ↔ Determines (fun i : Fin (N+1) => q i.val) (fun i => i.val = N) := by
  rw [determines_iff]
  constructor
  · intro h i j e
    apply propext
    constructor
    · intro a
      rw [a] at e
      by_contra z
      exact h j.val (by omega) e.symm
    · intro b
      rw [b] at e
      by_contra z
      exact h i.val (by omega) e
  · intro h i a e
    have k := h ⟨i,by omega⟩ ⟨N,by omega⟩ e
    exact a.ne (Eq.mpr k rfl)

theorem extend {q : ℕ → Y} {N : ℕ} (h : Stable q N)
    (i j k : ℕ) (a : i+k ≤ N) (b : j+k ≤ N) (e : q i = q j) :
    q (i+k) = q (j+k) := by
  induction k with
  | zero => exact e
  | succ k ih =>
    exact h (i+k) (j+k) (by omega) (by omega) (ih (by omega) (by omega))

/-- Recognizing just the specified end forces the entire integer count
if repetition respects equality of the complete retained records. -/
theorem finish_iff (q : ℕ → Y) (N : ℕ) :
    Exact q N ↔ Stable q N ∧ MarksEnd q N := by
  constructor
  · intro h
    exact ⟨fun i j a b e => congrArg (fun x => q (x+1)) (h i j a.le b.le e),
      fun i a e => a.ne (h i N a.le le_rfl e)⟩
  · rintro ⟨h,d⟩
    have apart (i j : ℕ) (a : i < j) (b : j ≤ N) : q i ≠ q j := by
      intro e
      have t := extend h i j (N-j) (by omega) (by omega) e
      rw [Nat.add_sub_of_le b] at t
      exact d _ (by omega) t
    intro i j a b e
    exact le_antisymm (le_of_not_gt fun k => apart j i k a e.symm)
      (le_of_not_gt fun k => apart i j k b e)

/-- Equivalently, every admissible suffix must have the right answer to
the question of finishing exactly at its end. -/
theorem suffix_iff (q : ℕ → Y) (N : ℕ) :
    Exact q N ↔ ∀ i j k, i+k ≤ N → j+k ≤ N → q i = q j →
      (i+k = N ↔ j+k = N) := by
  refine ⟨fun h i j k a b e => by rw [h i j (by omega) (by omega) e], ?_⟩
  intro h i j a b e
  rcases le_total i j with k|k
  · have u := (h i j (N-j) (by omega) (by omega) e).mpr (by omega)
    omega
  · have u := (h i j (N-i) (by omega) (by omega) e).mp (by omega)
    omega

/-- An external observer may recognize the end while the displayed label
is insufficient to recognize it after one additional unit. -/
def lamp (N n : ℕ) := decide (n = N)
theorem lamp_fails (N : ℕ) (h : 2 ≤ N) :
    MarksEnd (lamp N) N ∧ ¬ Stable (lamp N) N := by
  constructor
  · intro i hi
    simp [lamp,hi.ne]
  · intro a
    have z := a 0 (N-1) (by omega) (by omega)
      (by simp [lamp,show 0 ≠ N by omega,show N-1 ≠ N by omega])
    simp [lamp,show N-1+1 = N by omega,show 1 ≠ N by omega] at z

/-- A constant label never separates equal readings, but marks no finish. -/
theorem constant_fails (N : ℕ) (h : 0 < N) :
    Stable (fun _ => ()) N ∧ ¬ MarksEnd (fun _ => ()) N :=
  ⟨fun _ _ _ _ _ => rfl,fun d => d 0 h rfl⟩

/-- Minimal number of labels needed for a self-contained finish test. -/
theorem capacity (N M : ℕ) :
    (∃ q : ℕ → Fin M, Stable q N ∧ MarksEnd q N) ↔ N < M := by
  constructor
  · rintro ⟨q,h⟩
    have exactQ := (finish_iff q N).mpr h
    have inj : Function.Injective (fun x : Fin (N+1) => q x.val) :=
      fun i j e => Fin.ext (exactQ _ _ (by omega) (by omega) e)
    simpa using Fintype.card_le_of_injective _ inj
  · intro e
    let f : ℕ → Fin M := fun i => ⟨min i N, lt_of_le_of_lt (min_le_right _ _) e⟩
    refine ⟨f, (finish_iff _ _).mp ?_⟩
    intro i j a b h
    simpa [f,min_eq_left a,min_eq_left b] using congrArg Fin.val h

/-- Recognition of the end with error tolerance need not resolve earlier
stages. This theorem uses exact, achievable endpoints only. -/
theorem first_visit (q : ℕ → Y) (N : ℕ) (h : Stable q N)
    (noEarly : ∀ i < N, q i ≠ q N) :
    Function.Injective (fun i : Fin (N+1) => q i.val) :=
  fun i j e => Fin.ext ((finish_iff q N).mpr ⟨h,noEarly⟩ i j (by omega) (by omega) e)

end R2D.Proofs.Finish
