import R2DPartI.StructuralExample
import R2DPartI.StableReading

/-!
# Which comparisons recover the simultaneous occupancy?

All five places are read together. Both comparisons start with the same
mixed-A-majority predicate and the same fifteen admissible patterns.
One comparison permits a difference at just one place. The other permits
every different admissible pattern. Each allowed result counts once.
There is no prescribed order, dynamics or microstate trajectory.
-/

set_option autoImplicit false
noncomputable section
namespace R2D.PartI.FivePlaces
open StructuralExample StableReading

def initial (p : Pattern) : Bool := decide (p ∈ catalogue)

def distance (p q : Pattern) := (Finset.univ.filter (fun s => p s ≠ q s)).card

def one (_ : Unit) (p q : Pattern) : ℕ :=
  if p ∈ catalogue ∧ q ∈ catalogue ∧ distance p q = 1 then 1 else 0

def whole (_ : Unit) (p q : Pattern) : ℕ :=
  if p ∈ catalogue ∧ q ∈ catalogue ∧ p ≠ q then 1 else 0

def degree (ways : Unit → Pattern → Pattern → ℕ) (p : Pattern) :=
  extend ways () (fun _ => 1) p

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem finite_table :
    ∀ p ∈ catalogue, degree whole p = 14 ∧
      degree one p = (if sites p true = 4 then 4 else 2) ∧
      ∀ q ∈ catalogue, distance p q = 1 → sites p true ≠ sites q true := by
  decide +kernel

theorem inside {p : Pattern} (h : p ∈ catalogue) : initial p = true :=
  decide_eq_true h

theorem one_degree {p : Pattern} (h : p ∈ catalogue) :
    degree one p = if (actual p).occupancy true = 4 then 4 else 2 := by
  rw [occupied]
  exact (finite_table p h).2.1

theorem whole_degree {p : Pattern} (h : p ∈ catalogue) : degree whole p = 14 :=
  (finite_table p h).1

theorem sample_counts :
    degree one four = 4 ∧ degree one three = 2 ∧
      degree whole four = 14 ∧ degree whole three = 14 := by
  have hf := (membership four).mpr permitted.1
  have ht := (membership three).mpr permitted.2
  rw [one_degree hf, one_degree ht, whole_degree hf, whole_degree ht,
    observed.1, observed.2.2.1]
  decide

/-- The count of one-place extensions already determines the structure
up to the arrangement of the five occupied places. -/
theorem degree_iff {p q : Pattern} (hp : p ∈ catalogue) (hq : q ∈ catalogue) :
    degree one p = degree one q ↔ (actual p).occupancy = (actual q).occupancy := by
  rw [one_degree hp, one_degree hq]
  constructor
  · intro eq
    have a := (profiles p).mp ((membership p).mp hp)
    have b := (profiles q).mp ((membership q).mp hq)
    funext i
    cases i <;> split_ifs at eq <;> omega
  · intro e
    rw [e]

private theorem weighted (w : Unit → Pattern → Pattern → ℕ) (f : Pattern → ℕ)
    (p : Pattern) (k : ℕ) (h : ∀ q, w () p q ≠ 0 → f q = k) :
    extend w () f p = degree w p * k := by
  simp only [degree, extend, mul_one, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  by_cases z : w () p q = 0
  · rw [z, zero_mul, zero_mul]
  · rw [h q z]

private theorem outside (w : Unit → Pattern → Pattern → ℕ) (p : Pattern)
    (h : ∀ q, w () p q = 0) (f : Pattern → ℕ) : extend w () f p = 0 := by
  simp [extend, h]

/-- Every allowed one-place difference leads to the opposite profile. -/
theorem one_response (p : Pattern) (hp : p ∈ catalogue) (f : Pattern → ℕ)
    (hf : Respects (fun x y => (actual x).occupancy = (actual y).occupancy) f) :
    extend one () f p =
      degree one p * (if (actual p).occupancy true = 4 then f three else f four) := by
  refine weighted one f p _ ?_
  intro q hq
  have edge : p ∈ catalogue ∧ q ∈ catalogue ∧ distance p q = 1 := by
    by_contra ne
    exact hq (if_neg ne)
  have different := (finite_table p hp).2.2 q edge.2.1 edge.2.2
  rw [← occupied, ← occupied] at different
  have a := (profiles p).mp ((membership p).mp hp)
  have b := (profiles q).mp ((membership q).mp edge.2.1)
  obtain ⟨e,g,j,k⟩ := observed
  split <;> apply hf <;> funext i <;> cases i <;> omega

theorem one_stable :
    Stable initial one (fun x y => (actual x).occupancy = (actual y).occupancy) := by
  have adm {p q : Pattern} (eq : (actual p).occupancy = (actual q).occupancy) :
      p ∈ catalogue ↔ q ∈ catalogue := by
    rw [membership, membership, allowed_iff, allowed_iff, eq]
  refine ⟨⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩, ?_, ?_⟩
  · intro p q eq
    simp only [initial, adm eq]
  · intro a f hf p q eq
    cases a
    by_cases hp : p ∈ catalogue
    · have hq := (adm eq).mp hp
      rw [one_response p hp f hf, one_response q hq f hf, (degree_iff hp hq).mpr eq, eq]
    · have hq := mt (adm eq).mpr hp
      rw [outside one p (fun _ => by simp [one, hp]), outside one q (fun _ => by simp [one, hq])]

theorem one_depth (n : ℕ) {p q : Pattern} (hp : p ∈ catalogue) (hq : q ∈ catalogue) :
    same initial one (n+1) p q ↔ (actual p).occupancy = (actual q).occupancy := by
  refine ⟨fun h => (degree_iff hp hq).mp ?_, required initial one one_stable (n+1) p q⟩
  exact h.2 () (fun _ => 1) (fun _ _ _ => rfl)

/-- No finer arrangement is identified by the stable count tests. -/
theorem one_final {p q : Pattern} (hp : p ∈ catalogue) (hq : q ∈ catalogue) :
    final initial one p q ↔ (actual p).occupancy = (actual q).occupancy := by
  refine ⟨fun h => (degree_iff hp hq).mp ?_, coarsest initial one one_stable p q⟩
  exact (stable_final initial one).2.2 () (fun _ => 1) (fun _ _ _ => rfl) p q h

theorem whole_response (p : Pattern) (hp : p ∈ catalogue) (f : Pattern → ℕ)
    (hf : Respects (fun x y => initial x = initial y) f) :
    extend whole () f p = 14 * f p := by
  rw [← whole_degree hp]
  refine weighted whole f p _ ?_
  intro q hq
  have mem : q ∈ catalogue := by
    by_contra ne
    exact hq (by simp [whole, ne])
  exact hf q p ((inside mem).trans (inside hp).symm)

theorem whole_stable : Stable initial whole (fun x y => initial x = initial y) := by
  refine ⟨⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩, fun _ _ h => h, ?_⟩
  intro a f hf p q eq
  cases a
  have adm : p ∈ catalogue ↔ q ∈ catalogue := by simpa [initial] using eq
  by_cases hp : p ∈ catalogue
  · have hq := adm.mp hp
    rw [whole_response p hp f hf, whole_response q hq f hf, hf p q eq]
  · have hq := mt adm.mpr hp
    rw [outside whole p (fun _ => by simp [whole, hp]), outside whole q (fun _ => by simp [whole, hq])]

theorem whole_depth (n : ℕ) {p q : Pattern} (hp : p ∈ catalogue) (hq : q ∈ catalogue) :
    same initial whole n p q :=
  required initial whole whole_stable n p q ((inside hp).trans (inside hq).symm)

theorem whole_final {p q : Pattern} (hp : p ∈ catalogue) (hq : q ∈ catalogue) :
    final initial whole p q := whole_depth _ hp hq

/-- On precisely the same admitted domain the first label recovers the
occupied profile, while the second cannot. -/
theorem recovery :
    Carry.Determines (fun p : {x // x ∈ catalogue} => label initial one p.val)
      (fun p => (actual p.val).occupancy) ∧
    ¬ Carry.Determines (fun p : {x // x ∈ catalogue} => label initial whole p.val)
      (fun p => (actual p.val).occupancy) := by
  rw [Carry.determines_iff, Carry.determines_iff]
  constructor
  · intro p q eq
    exact (one_final p.property q.property).mp ((label_iff initial one _ _).mp eq)
  · intro h
    have hp := (membership four).mpr permitted.1
    have hq := (membership three).mpr permitted.2
    have eq := h ⟨four,hp⟩ ⟨three,hq⟩
      ((label_iff initial whole _ _).mpr (whole_final hp hq))
    have u : (actual four).occupancy true = (actual three).occupancy true := congrFun eq true
    rw [observed.1, observed.2.2.1] at u
    contradiction

end R2D.PartI.FivePlaces
