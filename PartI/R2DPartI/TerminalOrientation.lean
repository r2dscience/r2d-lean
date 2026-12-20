import R2DPartI.Limits
import R2DPartI.Returns
import Mathlib.Algebra.BigOperators.Fin

/-!
# What determines the terminal orientation in Postulate 6?

The levels of the realized hierarchy, the direction of a terminal record
and the transmission of that orientation are three separate questions.
All paths below consist of readable macrostate labels. Counting directed
entries already uses the order of the record. No mathematical result here
identifies the cause of a physical change.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace R2D.PartI.TerminalOrientation
open Returns

/-! ## Which finiteness gives endpoints? -/

/-- Finite nonempty support of realized levels suffices for endpoints. -/
theorem extrema (levels : Finset ℤ) (h : levels.Nonempty) :
    ∃ lo ∈ levels, ∃ hi ∈ levels, ∀ i ∈ levels, lo ≤ i ∧ i ≤ hi :=
  ⟨levels.min' h, levels.min'_mem h, levels.max' h, levels.max'_mem h,
    fun i hi => ⟨levels.min'_le i hi, levels.le_max' i hi⟩⟩

/-- Each level has two positions and the Boolean labels allow two-step returns.
The integer index still has neither endpoint. This is a counterexample
to inferring global endpoints from local finiteness alone. -/
theorem locally_finite_unbounded :
    (∀ i : ℤ, Fintype.card (Bool × {j : ℤ // j = i}) = 2 ∧
      ∀ b : Bool, (roundTrip b).val.length = 2) ∧
    (∀ i : ℤ, ∃ j k : ℤ, j < i ∧ i < k) := by
  constructor
  · intro i
    letI : Unique {j : ℤ // j = i} := ⟨⟨⟨i,rfl⟩⟩, fun x => Subtype.ext x.property⟩
    exact ⟨by simp, fun _ => rfl⟩
  · exact fun i => ⟨i-1,i+1,by omega,by omega⟩

/-! ## The unpaired ends of a directed record -/

variable {M : Type}

def start (p : Path M) := p.state 0
def finish (p : Path M) := p.state (Fin.last p.length)
def IsOpen (p : Path M) := finish p ≠ start p

/-- Each directed step contributes +1 at its head and −1 at its tail. -/
def imbalance (p : Path M) (m : M) : ℤ :=
  ∑ j : Fin p.length,
    ((if p.state j.succ = m then 1 else 0) -
     (if p.state j.castSucc = m then 1 else 0))

theorem endpoints (p : Path M) (m : M) :
    imbalance p m = (if finish p = m then 1 else 0) -
      (if start p = m then 1 else 0) := by
  let f : Fin (p.length + 1) → ℤ := fun j => if p.state j = m then 1 else 0
  have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  unfold imbalance
  rw [Finset.sum_sub_distrib]
  change (∑ j : Fin p.length, f j.succ) - (∑ j : Fin p.length, f j.castSucc) =
    f (Fin.last p.length) - f 0
  omega

theorem open_iff (p : Path M) : IsOpen p ↔ ∃ m, imbalance p m ≠ 0 := by
  constructor
  · intro h
    exact ⟨finish p, by simp [endpoints, Ne.symm h]⟩
  · rintro ⟨m, hm⟩ h
    exact hm (by rw [endpoints, h, sub_self])

theorem recover_finish {p : Path M} (h : IsOpen p) (m : M) :
    imbalance p m = 1 ↔ finish p = m := by
  rw [endpoints]
  by_cases e : finish p = m
  · subst m
    simp [Ne.symm h]
  · simp only [if_neg e]
    split <;> simp [e]

theorem recover_start {p : Path M} (h : IsOpen p) (m : M) :
    imbalance p m = -1 ↔ start p = m := by
  rw [endpoints]
  by_cases e : start p = m
  · subst m
    simp [show finish p ≠ start p from h]
  · simp only [if_neg e]
    split <;> simp [e]

/-- For any family of open records, a reading retains the directed
imbalance exactly when it determines the ordered pair of endpoints. -/
theorem orientation_iff {X Y : Type} (paths : X → Path M)
    (h : ∀ x, IsOpen (paths x)) (read : X → Y) :
    Carry.Determines read (fun x => imbalance (paths x)) ↔
    Carry.Determines read (fun x => (start (paths x), finish (paths x))) := by
  rw [Carry.determines_iff, Carry.determines_iff]
  constructor
  · intro det x y e
    have he := det x y e
    apply Prod.ext
    · apply (recover_start (h x) (start (paths y))).mp
      rw [he]
      exact (recover_start (h y) _).mpr rfl
    · apply (recover_finish (h x) (finish (paths y))).mp
      rw [he]
      exact (recover_finish (h y) _).mpr rfl
  · intro det x y e
    have hs : start (paths x) = start (paths y) := congrArg Prod.fst (det x y e)
    have hf : finish (paths x) = finish (paths y) := congrArg Prod.snd (det x y e)
    funext m
    rw [endpoints, endpoints, hs, hf]

/-! ## The symmetry obstruction -/

def backwards (p : Path M) : Path M :=
  ⟨p.length, fun j => p.state j.rev, by
    intro j
    dsimp only
    rw [Fin.rev_castSucc, Fin.rev_succ]
    exact Ne.symm (p.readable j.rev)⟩

theorem back_ends (p : Path M) :
    start (backwards p) = finish p ∧ finish (backwards p) = start p := by
  simp [backwards, start, finish]

theorem back_open {p : Path M} (h : IsOpen p) : IsOpen (backwards p) := by
  rw [IsOpen, (back_ends p).1, (back_ends p).2]
  exact Ne.symm h

theorem back_imbalance (p : Path M) (m : M) :
    imbalance (backwards p) m = -imbalance p m := by
  rw [endpoints, endpoints, (back_ends p).1, (back_ends p).2, neg_sub]

private def revPerm (n : ℕ) : Equiv.Perm (Fin n) :=
  ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

/-- All state counts are unchanged. -/
theorem same_visits (p : Path M) (m : M) :
    fiberCount (backwards p).state m = fiberCount p.state m := by
  apply Fintype.card_congr
  exact Equiv.subtypeEquiv (revPerm (p.length+1)) (fun _ => Iff.rfl)

/-- Count any direction-neutral feature of adjacent labels. -/
def observations {Y : Type} (p : Path M) (f : M → M → Y) (y : Y) : ℕ :=
  fiberCount (fun j : Fin p.length => f (p.state j.castSucc) (p.state j.succ)) y

theorem same_undirected {Y : Type} (p : Path M) (f : M → M → Y)
    (neutral : ∀ a b, f a b = f b a) (y : Y) :
    observations (backwards p) f y = observations p f y := by
  unfold observations fiberCount
  apply Fintype.card_congr
  refine Equiv.subtypeEquiv (revPerm p.length) (fun j => ?_)
  change f (p.state j.castSucc.rev) (p.state j.succ.rev) = y ↔
    f (p.state j.rev.castSucc) (p.state j.rev.succ) = y
  rw [Fin.rev_castSucc, Fin.rev_succ, neutral]

/-- If both orientations of one open record are permitted, a reading
which agrees on that pair cannot determine its directed imbalance.
Reversal need not be admitted in a directionally constrained family. -/
theorem neutral_insufficient {X Y : Type} (paths : X → Path M) (read : X → Y)
    (x y : X) (h : IsOpen (paths x)) (opposed : paths y = backwards (paths x))
    (same : read x = read y) : ¬ Carry.Determines read (fun t => imbalance (paths t)) := by
  intro det
  obtain ⟨m, hm⟩ := (open_iff _).mp h
  have eq := congrFun ((Carry.determines_iff _ _).mp det x y same) m
  change imbalance (paths x) m = imbalance (paths y) m at eq
  rw [opposed, back_imbalance] at eq
  omega

/-- A concrete admissible open record with two distinct endpoints. -/
def examplePath : Path (Fin 2) := ⟨1, id, by decide⟩

theorem example_open : IsOpen examplePath := by
  unfold IsOpen start finish examplePath
  decide

/-- A specific pair of open records agrees on every state count and
every symmetric adjacent-feature count. Their entry-exit readings
at the first record's final label are +1 and −1. -/
theorem opposite_records :
    ∃ p q : Path (Fin 2), IsOpen p ∧ IsOpen q ∧
      (∀ m, fiberCount p.state m = fiberCount q.state m) ∧
      (∀ (Y : Type) (f : Fin 2 → Fin 2 → Y), (∀ a b, f a b = f b a) →
        ∀ y, observations p f y = observations q f y) ∧
      imbalance p (finish p) = 1 ∧ imbalance q (finish p) = -1 := by
  have hp := (recover_finish example_open _).mpr rfl
  exact ⟨examplePath, backwards examplePath, example_open, back_open example_open,
    fun m => (same_visits examplePath m).symm,
    fun _ f h y => (same_undirected examplePath f h y).symm,
    hp, by rw [back_imbalance, hp]⟩

/-- A fixed numerical score on labels independently supplies a sufficient
condition for an open path: all steps are weakly increasing and at least
one is strict. Choosing such a score and imposing this step condition is
extra structure on the admitted records. -/
theorem open_of_progress (p : Path M) (rank : M → ℤ)
    (weak : ∀ j : Fin p.length, rank (p.state j.castSucc) ≤ rank (p.state j.succ))
    (strict : ∃ j : Fin p.length, rank (p.state j.castSucc) < rank (p.state j.succ)) :
    rank (start p) < rank (finish p) ∧ IsOpen p := by
  let f := fun j => rank (p.state j)
  have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  obtain ⟨j,hj⟩ := strict
  have lt : (∑ i : Fin p.length, f i.castSucc) < ∑ i : Fin p.length, f i.succ :=
    Finset.sum_lt_sum (fun i _ => weak i) ⟨j, Finset.mem_univ _, hj⟩
  have e : f 0 < f (Fin.last p.length) := by omega
  exact ⟨e, fun eq => e.ne (congrArg rank eq.symm)⟩

/-! ## What propagates under a positive comparison

Index 0 is the supplied terminal direction, and indices increase
downwards. Alignment is a sign condition between two adjacent readings.
Part I assigns no numerical formula for terminal asymmetry. This model
takes the terminal sign as given and does not equate a signed terminal
count with a physical causal quantity.
-/

/-- The first comparison differs from the second by a positive factor. -/
def Aligned (x y : ℝ) : Prop := ∃ t : ℝ, 0 < t ∧ x = t * y

theorem Aligned.trans {x y z : ℝ} (a : Aligned x y) (b : Aligned y z) :
    Aligned x z := by
  obtain ⟨s,hs,es⟩ := a
  obtain ⟨t,ht,et⟩ := b
  exact ⟨s*t, mul_pos hs ht, by rw [es,et,mul_assoc]⟩

theorem Aligned.sign {x y : ℝ} (h : Aligned x y) :
    (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0) := by
  obtain ⟨t,ht,rfl⟩ := h
  refine ⟨mul_pos_iff_of_pos_left ht, ?_⟩
  constructor
  · intro neg
    by_contra! h
    exact (not_le_of_gt neg) (mul_nonneg ht.le h)
  · exact mul_neg_of_pos_of_neg ht

/-- A positive P4 multiplier transmits the sign of the prescribed
enclosing interval to the local closure asymmetry. -/
theorem step_aligned {dA out bg scale : ℝ} {N a : ℕ}
    (p4 : Realization.RecurrenceLaw dA out bg scale N a)
    (hc : 0 < out + bg) (hn : 0 < N) (ha : 0 < a) :
    Aligned dA scale := by
  refine ⟨(out + bg) * ((N : ℝ) / a), mul_pos hc (div_pos
    (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr ha)), ?_⟩
  exact Eq.trans p4 (mul_right_comm _ _ _)

/-- To propagate the sign over several levels one must relate the
enclosing interval at each step to the previous reading. The alignment
hypothesis below supplies precisely this extra link. -/
theorem orientation_chain (A interval out bg : ℕ → ℝ) (N a : ℕ → ℕ) (depth : ℕ)
    (link : ∀ j < depth, Aligned (interval j) (A j))
    (positive : ∀ j < depth, 0 < out j + bg j ∧ 0 < N j ∧ 0 < a j)
    (law : ∀ j < depth, Realization.RecurrenceLaw (A (j+1)) (out j) (bg j)
      (interval j) (N j) (a j)) :
    Aligned (A depth) (A 0) := by
  induction depth with
  | zero => exact ⟨1, one_pos, (one_mul _).symm⟩
  | succ n ih =>
    have hl := link n (Nat.lt_succ_self n)
    obtain ⟨hc,hn,ha⟩ := positive n (Nat.lt_succ_self n)
    have step := step_aligned (law n (Nat.lt_succ_self n)) hc hn ha
    exact (step.trans hl).trans (ih (fun j h => link j (Nat.lt_succ_of_lt h))
      (fun j h => positive j (Nat.lt_succ_of_lt h))
      (fun j h => law j (Nat.lt_succ_of_lt h)))

end R2D.PartI.TerminalOrientation
