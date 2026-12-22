import R2DProofs.FixedRead
import R2DProofs.MetricRead

/-!
# A comparison carried by an actual Part I classification

The upper bound holds even if only some schedules are admitted.
Sharpness at classification level allows arbitrary representatives.
It does not imply that a specified physical system visits them in order.
-/

set_option autoImplicit false
noncomputable section
namespace R2D.Proofs.Receiver
open R2D.PartI R2D.PartI.Carry R2D.Proofs FixedRead Filter

variable {X M Y : Type} [Fintype X] (B : Boundary X M)

def Fits (N : ℕ) :=
  ∃ x : ℕ → B.Micro, Finish.Stable (B.classify ∘ x) N ∧ Finish.MarksEnd (B.classify ∘ x) N

/-- Applies to any particular schedule, even if its admissibility
conditions are much stronger than those required by Fits. -/
theorem necessary {N : ℕ} (x : ℕ → B.Micro) (q : ℕ → Y)
    (read : ∀ i j, i ≤ N → j ≤ N → B.classify (x i) = B.classify (x j) → q i = q j)
    (stable : Finish.Stable q N) (endOK : Finish.MarksEnd q N) : N < capacity B := by
  refine (Finish.capacity _ _).mp ⟨index B ∘ x,(Finish.finish_iff _ _).mp ?_⟩
  intro i j hi hj e
  exact (Finish.finish_iff _ _).mpr ⟨stable,endOK⟩ i j hi hj
    (read i j hi hj ((index_eq B _ _).mp e))

/-- A single choice of schedule serves all shorter comparison lengths. -/
theorem single_schedule (h : 0 < capacity B) :
    ∃ x : ℕ → B.Micro, ∀ N, (Finish.Stable (B.classify ∘ x) N ∧
      Finish.MarksEnd (B.classify ∘ x) N ↔ N < capacity B) := by
  obtain ⟨rep,eq⟩ := (index_onto B).hasRightInverse
  let pos (i : ℕ) : Fin (capacity B) := ⟨min i (capacity B-1),by omega⟩
  refine ⟨rep ∘ pos,fun N => ⟨fun e =>
    necessary B _ _ (fun _ _ _ _ v => v) e.1 e.2, fun hn => (Finish.finish_iff _ _).mp ?_⟩⟩
  intro i j hi hj e
  have step := (index_eq B (rep (pos i)) (rep (pos j))).mpr e
  rw [eq,eq] at step
  have k := congrArg Fin.val step
  simp only [pos] at k
  omega

theorem fits_iff (N : ℕ) : Fits B N ↔ N < capacity B := by
  constructor
  · rintro ⟨x,s,e⟩
    exact necessary B x _ (fun _ _ _ _ h => h) s e
  · intro h
    obtain ⟨x,k⟩ := single_schedule B (Nat.zero_lt_of_lt h)
    exact ⟨x,(k N).mpr h⟩

def Can (L s : ℕ) := ∃ N, Span.First L s N ∧ Fits B N

theorem span_iff (h : 0 < capacity B) (L : ℕ) {s : ℕ} (hs : 0 < s) :
    Can B L s ↔ L ≤ (capacity B-1)*s := by
  constructor
  · rintro ⟨N,f,a⟩
    have v := (fits_iff B N).mp a
    exact (Span.first_le f _).mp (by omega)
  · intro le
    obtain ⟨N,f⟩ := Span.first_exists L hs
    have k := (Span.first_le f _).mpr le
    exact ⟨N,f,(fits_iff B N).mpr (by omega)⟩

theorem only_iff (h : 2 ≤ capacity B) {d r : ℕ} (hd : 0 < d) (hr : 0 < r) :
    (Can B (max d r) d ∧ ¬ Can B (max d r) r) ↔ (capacity B-1)*r < d := by
  have p : 0 < capacity B := by omega
  rw [span_iff B p _ hd,span_iff B p _ hr,← Span.compare_iff _ _ hd,
    ← Span.compare_iff _ _ hr]
  exact MetricRead.first_iff hd hr (by omega)

variable (D R : ℕ → ℕ) (hd : ∀ n, 0 < D n) (hr : ∀ n, 0 < R n)
include hd hr

theorem gravitational (h : 2 ≤ capacity B)
    (t : Tendsto (Relative.contrast D R) atTop atTop) :
    ∀ᶠ n in atTop, Can B (max (D n) (R n)) (D n) ∧ ¬ Can B (max (D n) (R n)) (R n) :=
  ((Relative.growth D R hd hr).mp t (capacity B-1) (by omega)).mono fun n a =>
    (only_iff B h (hd n) (hr n)).mpr a

theorem quantum (h : 2 ≤ capacity B)
    (t : Tendsto (Relative.contrast D R) atTop atBot) :
    ∀ᶠ n in atTop, Can B (max (R n) (D n)) (R n) ∧ ¬ Can B (max (R n) (D n)) (D n) := by
  have p : 0 < capacity B-1 := by omega
  exact ((MetricRead.quantum D R hd hr).mp t (capacity B-1) p).mono fun n a =>
    (only_iff B h (hr n) (hd n)).mpr ((MetricRead.first_iff (hr n) (hd n) p).mp a)

omit hd hr in
/-- If the two counts themselves are fixed functions of a single finite
record, no sequence of those records generates divergent contrast. -/
theorem finite_source (x : ℕ → X) (d r : X → ℕ)
    (a : ∀ n, D n = d (x n)) (b : ∀ n, R n = r (x n)) :
    ¬ Tendsto (Relative.contrast D R) atTop atTop ∧
    ¬ Tendsto (Relative.contrast D R) atTop atBot := by
  let f (z : X) := Real.log (d z) - Real.log (r z)
  have eq (n : ℕ) : Relative.contrast D R n = f (x n) := by
    simp only [Relative.contrast,a n,b n,f]
  obtain ⟨u,hu⟩ := (Set.finite_range f).bddAbove
  obtain ⟨v,hv⟩ := (Set.finite_range f).bddBelow
  constructor
  · intro t
    obtain ⟨n,k⟩ := (t.eventually (eventually_gt_atTop u)).exists
    exact (not_lt_of_ge (hu (show Relative.contrast D R n ∈ Set.range f from ⟨_,(eq n).symm⟩))) k
  · intro t
    obtain ⟨n,k⟩ := (t.eventually (eventually_lt_atBot v)).exists
    exact (not_lt_of_ge (hv (show Relative.contrast D R n ∈ Set.range f from ⟨_,(eq n).symm⟩))) k

end R2D.Proofs.Receiver
