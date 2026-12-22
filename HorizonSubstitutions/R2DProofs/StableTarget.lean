import R2DProofs.MetricRead
import Mathlib.Order.Filter.Finite

/-!
# What any bounded complete record can determine under the same next unit

K bounds the entire surviving state, including auxiliaries. Each target
u is a prescribed function on the possible unit counts. It is *not*
assumed that identifying u requires knowing the exact count. These are
comparison positions, not a claim about physical microstate trajectories.
-/
set_option autoImplicit false
namespace R2D.Proofs.StableTarget
open R2D.PartI.Carry Finish Filter Span
variable {Z Y : Type} {K N i j : ℕ}

/-- All compatible paired continuations agree until the later start
finishes. The answer is evaluated at the same relative offset. -/
def Repeats (u : ℕ → Z) (N i j : ℕ) :=
  ∀ k, j+k ≤ N → u (i+k) = u (j+k)

def Answers (q : ℕ → Y) (u : ℕ → Z) (N : ℕ) :=
  Determines (fun a : Fin (N+1) => q a.val) (fun a => u a.val)

def Fits (u : ℕ → Z) (N K : ℕ) :=
  ∃ q : ℕ → Fin K, Stable q N ∧ Answers q u N

/-- Otherwise K+1 starting positions would inject into K states. -/
theorem collision (q : ℕ → Fin K) : ∃ i j, i < j ∧ j ≤ K ∧ q i = q j := by
  by_contra! h
  have inj : Function.Injective (fun a : Fin (K+1) => q a.val) := by
    intro x y e
    exact Fin.ext (le_antisymm
      (le_of_not_gt fun k => h _ _ k (by omega) e.symm)
      (le_of_not_gt fun k => h _ _ k (by omega) e))
  have d := Fintype.card_le_of_injective _ inj
  simp at d

/-- Implementation that runs to j−1 then restarts at i. -/
def dial (i j : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if dial i j k + 1 < j then dial i j k + 1 else i

theorem stable (i j N : ℕ) : Stable (dial i j) N := by
  intro x y _ _ h
  rw [dial,dial,h]

theorem bound (p : i < j) (n : ℕ) : dial i j n < j := by
  cases n with
  | zero => exact Nat.zero_lt_of_lt p
  | succ n => rw [dial]; split <;> assumption

theorem before (i : ℕ) {n : ℕ} (a : n < j) : dial i j n = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dial,ih (by omega), if_pos a]

theorem wrap (p : i < j) (k : ℕ) : dial i j (i+k) = dial i j (j+k) := by
  have e : dial i j i = dial i j j := by
    rw [before i p]
    cases j with
    | zero => omega
    | succ j => rw [dial,before i (show j < j+1 by omega), if_neg (by omega)]
  exact Finish.extend (stable i j (j+k)) i j k (by omega) le_rfl e

theorem implements {u : ℕ → Z} (p : i < j) (h : Repeats u N i j) :
    ∀ n ≤ N, u (dial i j n) = u n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a
    by_cases b : n < j
    · rw [before i b]
    · have c := wrap p (n-j)
      have t := h (n-j) (by omega)
      rw [show j+(n-j) = n by omega] at c t
      rw [← c,ih _ (by omega) (by omega),t]

theorem exact_test (u : ℕ → Z) (N K : ℕ) :
    Fits u N K ↔ ∃ i j, i < j ∧ j ≤ K ∧ Repeats u N i j := by
  constructor
  · rintro ⟨q,s,h⟩
    obtain ⟨i,j,p,w,e⟩ := collision q
    refine ⟨i,j,p,w,fun k a => ?_⟩
    exact (determines_iff _ _).mp h ⟨i+k,by omega⟩ ⟨j+k,by omega⟩
      (Finish.extend s i j k (by omega) a e)
  · rintro ⟨i,j,p,w,h⟩
    let q (n : ℕ) : Fin K := ⟨dial i j n,(bound p n).trans_le w⟩
    refine ⟨q,fun x y a b e => Fin.ext (stable i j N x y a b (congrArg (@Fin.val K) e)),
      (determines_iff _ _).mpr ?_⟩
    intro x y e
    have eq : dial i j x.val = dial i j y.val := congrArg (@Fin.val K) e
    exact ((implements p h x.val (by omega)).symm.trans
      (congrArg u eq)).trans (implements p h y.val (by omega))

/-- Allow even a different stable instrument at each finite length.
One fixed K works throughout exactly for a bounded eventual repetition. -/
theorem all_lengths (u : ℕ → Z) (K : ℕ) : (∀ N, Fits u N K) ↔
    ∃ i j, i < j ∧ j ≤ K ∧ ∀ k, u (i+k) = u (j+k) := by
  constructor
  · intro h
    by_contra! no
    have e : ∀ᶠ n in atTop, ∀ i j : Fin (K+1), i.val < j.val →
        ¬ Repeats u n i.val j.val := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      by_cases a : i.val < j.val
      · obtain ⟨k,d⟩ := no _ _ a (by omega)
        exact (eventually_ge_atTop (j.val+k)).mono fun _ b _ c => d (c k b)
      · exact Eventually.of_forall fun _ d => (a d).elim
    obtain ⟨n,s⟩ := e.exists
    obtain ⟨i,j,p,w,t⟩ := (exact_test _ _ _).mp (h n)
    exact s ⟨i,by omega⟩ ⟨j,by omega⟩ p t
  · rintro ⟨i,j,h,b,k⟩ N
    exact (exact_test _ _ _).mpr ⟨i,j,h,b,fun a _ => k a⟩

/-- A particular target marking the finish requires every position. -/
theorem separates_end (u : ℕ → Z) (h : MarksEnd u N) :
    Fits u N K ↔ N < K := by
  rw [exact_test]
  constructor
  · rintro ⟨i,j,p,w,t⟩
    by_contra d
    have x := t (N-j) (by omega)
    rw [show j+(N-j) = N by omega] at x
    exact h _ (by omega) x
  · intro e
    exact ⟨0,N+1,by omega,e,fun k a => by omega⟩

/-- At the first crossing, any complete stable record too small for
the trial must collide with the terminal position itself. -/
theorem terminal_pair {L s b : ℕ} (t : First L s N) (h : b*s < L)
    (q : ℕ → Fin (b+1)) (a : Stable q N) :
    ∃ i, i < N ∧ q i = q N := by
  have z : b < N := lt_of_not_ge fun k => (not_le.mpr h) ((first_le t b).mp k)
  by_contra! no
  have small := (capacity N (b+1)).mp ⟨q,a,no⟩
  omega

/-- Quantified over every complete surviving comparison, including
indirect references, with b+1 available joint states. -/
theorem crossing {L s b : ℕ} (t : First L s N) (h : b*s < L)
    (u : ℕ → Z) (d : MarksEnd u N) (q : ℕ → Fin (b+1)) (a : Stable q N) :
    ¬ Answers q u N := by
  intro f
  have k := (separates_end u d).mp (show Fits u N (b+1) from ⟨q,a,f⟩)
  exact (not_le.mpr h) ((first_le t b).mp (by omega))

/-- A single bank of two states always suffices for parity of a count. -/
theorem parity (N : ℕ) : Fits (fun n => n % 2) N 2 := by
  apply (exact_test _ _ _).mpr
  exact ⟨0,2,by decide,le_rfl,fun k _ => by change (0+k)%2 = (2+k)%2; omega⟩

/-- Failure at a prefix prevents recovery for any longer task with
the same target, even with an independently chosen instrument. -/
theorem fits_prefix {u : ℕ → Z} {M : ℕ} (le : M ≤ N) (h : Fits u N K) : Fits u M K := by
  obtain ⟨i,j,p,w,t⟩ := (exact_test _ _ _).mp h
  exact (exact_test _ _ _).mpr ⟨i,j,p,w,fun k a => t k (a.trans le)⟩

theorem exact_limit (u : ℕ → Z) (K : ℕ) {N : ℕ → ℕ} (growth : Tendsto N atTop atTop) :
    (∀ᶠ n in atTop, ¬ Fits u (N n) K) ↔
      ¬ ∃ i j, i < j ∧ j ≤ K ∧ ∀ k, u (i+k) = u (j+k) := by
  rw [← all_lengths]
  constructor
  · intro h f
    obtain ⟨n,k⟩ := h.exists
    exact k (f _)
  · intro h
    push_neg at h
    obtain ⟨m,e⟩ := h
    exact (growth.eventually (eventually_ge_atTop m)).mono
      fun _ a b => e (fits_prefix a b)

/-- D denotes the dominant step and R the smaller one in this lemma.
For the other physical orientation interchange their roles. -/
theorem lengths {D R N : ℕ → ℕ} (hd : ∀ n, 0 < D n) (hr : ∀ n, 0 < R n)
    (h : Tendsto (Relative.contrast D R) atTop atTop)
    (steps : ∀ n, First (max (D n) (R n)) (R n) (N n)) : Tendsto N atTop atTop := by
  apply tendsto_atTop.2
  intro m
  have ev := (Relative.growth D R hd hr).mp h (m+1) (by omega)
  apply ev.mono
  intro n a
  have u : m+1 < N n := by
    by_contra! e
    exact (not_le.mpr a) ((le_max_left _ _).trans ((first_le (steps n) _).mp e))
  omega

/-- Works for every fixed joint bound. The target may depend on the
trial length. The target separates the actual end from each prefix. -/
theorem all_endpoints {D R N : ℕ → ℕ} (hd : ∀ n, 0 < D n) (hr : ∀ n, 0 < R n)
    (h : Tendsto (Relative.contrast D R) atTop atTop)
    (steps : ∀ n, First (max (D n) (R n)) (R n) (N n))
    (u : ℕ → ℕ → Z) (marks : ∀ n, MarksEnd (u n) (N n)) (K : ℕ) :
    ∀ᶠ n in atTop, ¬ Fits (u n) (N n) K := by
  exact ((lengths hd hr h steps).eventually (eventually_ge_atTop K)).mono
    fun n a f => (not_lt.mpr a) ((separates_end _ (marks n)).mp f)

end R2D.Proofs.StableTarget
