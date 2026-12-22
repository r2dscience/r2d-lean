import R2DProofs.MetricRead

/-!
# Recovery of counts under products and inequalities

These tests concern numerical answers on one declared comparison domain.
An answer may be a feature of a closure without identifying its source.
The larger integer count is assumed to be known exactly where specified.
The task in Addendum 185 grants only a finite capacity per separate trial.
It never grants an exact numerical read of its larger count by itself.
-/
set_option autoImplicit false
noncomputable section
namespace R2D.Proofs.CountRecovery
open R2D.PartI.Carry MetricRead Filter

variable {X Y : Type} (q : X → Y)

/-- In a positive product comparison, if the first factor survives, the
second and the product are equally recoverable. This applies to positive
real ratios in Addendum 162 and to integer counts. -/
theorem product_iff {M : Type} [Mul M] [Zero M] [IsLeftCancelMulZero M]
    (a u : X → M) (nz : ∀ x, a x ≠ 0) (ha : Determines q a) :
    Determines q (fun x => a x * u x) ↔ Determines q u := by
  rw [determines_iff] at ha
  rw [determines_iff, determines_iff]
  constructor
  · intro h x y e
    apply mul_left_cancel₀ (nz x)
    exact (h x y e).trans (congrArg (fun z => z * u y) (ha x y e).symm)
  · intro h x y e
    rw [ha x y e, h x y e]

/-- Part III §§2.3–2.4. L counts subordinate completions, E counts
enclosing occurrences, and d is their common integer group size within
each record. The group size is allowed to vary between records. -/
theorem aggregate_iff (L d E : X → ℕ) (h : ∀ x, L x = d x * E x)
    (hd : ∀ x, 0 < d x) (he : ∀ x, 0 < E x) (hl : Determines q L) :
    Determines q E ↔ Determines q d := by
  constructor
  · intro k
    apply (product_iff q E d (fun x => (he x).ne') k).mp
    rwa [show (fun x => E x * d x) = L from funext fun x =>
      (Nat.mul_comm _ _).trans (h x).symm]
  · intro k
    apply (product_iff q d E (fun x => (hd x).ne') k).mp
    rwa [show (fun x => d x * E x) = L from funext fun x => (h x).symm]

theorem fixed (L E : X → ℕ) {d : ℕ} (hd : 0 < d) (h : ∀ x, L x = d * E x) :
    Determines L E ∧ ∀ x, L x / d = E x := by
  have eq : ∀ x, L x / d = E x := fun x => Nat.div_eq_of_eq_mul_right hd (h x)
  exact ⟨(determines_iff _ _).mpr fun x y e => by rw [← eq x, ← eq y, e], eq⟩

/-- Both assignments compress aggregate recurrence. They have identical
subordinate totals and differ in enclosing counts and group sizes. -/
theorem six :
    let L := fun _ : Bool => (6 : ℕ)
    let d := fun z : Bool => if z then 2 else 3
    let E := fun z : Bool => if z then 3 else 2
    (∀ z, L z = d z * E z ∧ 1 < d z ∧ 0 < E z) ∧
    ¬ Determines L E ∧ ¬ Determines L d := by
  dsimp
  refine ⟨by decide, ?_, ?_⟩
  · intro h
    exact (by decide : (2 : ℕ) ≠ 3) ((determines_iff _ _).mp h false true rfl)
  · intro h
    exact (by decide : (3 : ℕ) ≠ 2) ((determines_iff _ _).mp h false true rfl)

variable {b D u : ℕ}

/-- b = K − 1. With the larger count D given, the failed trial sets
an exact upper bound on the other positive integer. -/
theorem candidates (hb : 0 < b) (hd : 0 < D) (hu : 0 < u) :
    OnlyFirst b D u ↔ u ≤ (D-1)/b := by
  rw [first_iff hd hu hb, Nat.le_div_iff_mul_le hb, Nat.mul_comm u b]
  omega

/-- Without any additional permission assumptions, a sufficiently small
surviving count forces the missing integer to equal one. -/
theorem unique (hb : 0 < b) (hd : 0 < D) (hu : 0 < u)
    (h : OnlyFirst b D u) (bound : D ≤ 2*b) : u = 1 := by
  have a := (first_iff hd hu hb).mp h
  by_contra n
  have le := Nat.mul_le_mul_left b (show 2 ≤ u by omega)
  omega

/-- All and only admissible positive integer completions of the trial. -/
abbrev Completion (b D : ℕ) := {u : ℕ // 0 < u ∧ OnlyFirst b D u}

theorem sharp (hb : 0 < b) (hD : b < D) :
    Determines (fun _ : Completion b D => D) Subtype.val ↔ D ≤ 2*b := by
  have hd := hb.trans hD
  rw [determines_iff]
  constructor
  · intro h
    by_contra hlarge
    let x : Completion b D := ⟨1, by decide,
      (first_iff hd (by decide : 0 < 1) hb).mpr (by omega)⟩
    let y : Completion b D := ⟨2, by decide,
      (first_iff hd (by decide : 0 < 2) hb).mpr (by omega)⟩
    exact (by decide : (1 : ℕ) ≠ 2) (h x y rfl)
  · intro bound x y _
    exact (unique hb hd x.2.1 x.2.2 bound).trans (unique hb hd y.2.1 y.2.2 bound).symm

/-! Both families have the same possible exact larger counts, the same
two possible smaller counts, and the same one-sided trial outcome late
enough for each fixed allowance. Only their joint permission changes.
The two coordinates of a record are alternatives specified together. -/
abbrev Pair := Bool × Bool
def small (z : Bool) : ℕ := if z then 2 else 1
def large (x : Pair) (n : ℕ) := n + small x.1

theorem late (hb : 0 < b) {n : ℕ} (hn : 2*b ≤ n) (x : Pair) (z : Bool) :
    OnlyFirst b (large x n) (small z) := by
  have pos : 0 < large x n := by unfold large small; split <;> omega
  have sm : 0 < small z := by cases z <;> decide
  apply (first_iff pos sm hb).mpr
  unfold large small
  split <;> split <;> omega

theorem divergence (x : Pair) (z : Bool) :
    Tendsto (Relative.contrast (large x) (fun _ => small z)) atTop atTop ∧
    Tendsto (Relative.contrast (fun _ => small z) (large x)) atTop atBot := by
  have h : ∀ n, 0 < large x n := by intro n; unfold large small; split <;> omega
  have p : ∀ _ : ℕ, 0 < small z := by intro; cases z <;> decide
  have r : ∀ a : ℕ, 0 < a → ∀ᶠ n in atTop, OnlyFirst a (large x n) (small z) :=
    fun a ha => (eventually_ge_atTop (2*a)).mono fun _ hn => late ha hn x z
  exact ⟨(gravitational _ _ h p).mpr r, (quantum _ _ p h).mpr r⟩

/-- At any stage the large count recovers the linked answer. Even the
entire sequence of exact large counts cannot recover the free answer. -/
theorem alternatives (n : ℕ) :
    Determines (fun x => large x n) (fun x => small x.1) ∧
    ¬ Determines large (fun x => small x.2) := by
  constructor
  · exact (determines_iff _ _).mpr fun _ _ h => Nat.add_left_cancel h
  · intro h
    exact (by decide : (1 : ℕ) ≠ 2)
      ((determines_iff _ _).mp h (false,false) (false,true) rfl)

end R2D.Proofs.CountRecovery
