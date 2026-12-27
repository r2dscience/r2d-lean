import Std

/-! Addendum 216. Count-level analysis of the discovery experiment.
    The labels are the six cyclic types of the pilot. A pairs with F, C with D,
    B with a second B and E with a second E. An order-free prescription
    specifies lower bounds on these counts. -/

namespace R2D216.Discovery

structure Counts where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat

namespace Counts

def width (p : Counts) := p.a + p.b + p.c + p.d + p.e + p.f

def covers (q p : Counts) : Prop :=
  p.a ≤ q.a ∧ p.b ≤ q.b ∧ p.c ≤ q.c ∧ p.d ≤ q.d ∧ p.e ≤ q.e ∧ p.f ≤ q.f

def loose (q : Counts) : Prop := q.a = q.f ∧ q.c = q.d

def paired (q : Counts) : Prop := q.loose ∧ q.b % 2 = 0 ∧ q.e % 2 = 0

def fits (p : Counts) (rule : Counts → Prop) (n : Nat) : Prop :=
  ∃ q, q.covers p ∧ rule q ∧ q.width = n

def L (p : Counts) := p.b + p.e + 2 * max p.a p.f + 2 * max p.c p.d

def K (p : Counts) := p.L + p.b % 2 + p.e % 2

variable (p : Counts)

/-- For the proposed rule, any spare capacity may be filled with B. -/
theorem loose_iff (n : Nat) : p.fits loose n ↔ p.L ≤ n := by
  constructor
  · rintro ⟨q, hc, hr, rfl⟩
    unfold covers at hc
    unfold loose at hr
    unfold L width
    omega
  · intro h
    refine ⟨⟨max p.a p.f, p.b + (n - p.L), max p.c p.d, max p.c p.d,
      p.e, max p.a p.f⟩, ?_, ⟨rfl, rfl⟩, ?_⟩
    · simp only [covers]
      omega
    · simp only [width]
      unfold L at *
      omega

/-- For actual pairing, B and E round up independently. The residual width
    is even and may be filled with B pairs. -/
theorem paired_iff (n : Nat) : p.fits paired n ↔ p.K ≤ n ∧ n % 2 = 0 := by
  constructor
  · rintro ⟨q, hc, hr, rfl⟩
    simp only [paired, loose] at hr
    unfold covers at hc
    unfold K L width
    omega
  · rintro ⟨h, he⟩
    refine ⟨⟨max p.a p.f, p.b + p.b % 2 + (n - p.K), max p.c p.d,
      max p.c p.d, p.e + p.e % 2, max p.a p.f⟩, ?_, ?_, ?_⟩
    · simp only [covers]
      omega
    · refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
      · simp only
        unfold K L at *
        omega
      · simp only
        omega
    · simp only [width]
      unfold K L at *
      omega

theorem minima : p.fits loose p.L ∧ p.fits paired p.K := by
  rw [loose_iff, paired_iff]
  unfold K L
  omega

theorem refinement (n : Nat) : p.fits paired n → p.fits loose n := by
  rintro ⟨q, hc, hr, hw⟩
  exact ⟨q, hc, hr.1, hw⟩

/-- On an even row these are precisely the false acceptances. -/
theorem discrepancy_iff (m : Nat) :
    (p.fits loose (2 * m) ∧ ¬p.fits paired (2 * m)) ↔
    (p.L = 2 * m ∧ p.b % 2 = 1 ∧ p.e % 2 = 1) := by
  rw [loose_iff, paired_iff]
  unfold K L
  omega

theorem through_half (m : Nat) (h : p.width ≤ m) :
    p.fits loose (2 * m) ∧ p.fits paired (2 * m) := by
  have hp : p.fits paired (2 * m) := by
    rw [paired_iff]
    unfold width at h
    unfold K L
    omega
  exact ⟨p.refinement _ hp, hp⟩

/-- One more than half suffices. For twelve places this is AAAAABE. -/
def witness (m : Nat) : Counts := ⟨m - 1, 1, 0, 0, 1, 0⟩

theorem first_error (m : Nat) (hm : 1 ≤ m) :
    (witness m).width = m + 1 ∧ (witness m).fits loose (2 * m) ∧
    ¬(witness m).fits paired (2 * m) := by
  rw [discrepancy_iff]
  simp [witness, width, L]
  omega

/-- The seventh forecast was CCCAAFFDDEB. -/
theorem missed_case :
    let q : Counts := ⟨2, 1, 3, 2, 1, 2⟩
    q.width = 11 ∧ q.L = 12 ∧ q.K = 14 ∧ q.fits loose 12 ∧ ¬q.fits paired 12 := by
  dsimp only
  rw [loose_iff, paired_iff]
  decide

end Counts
end R2D216.Discovery
