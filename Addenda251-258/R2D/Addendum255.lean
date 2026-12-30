import Std

/-!
What does arithmetic height count?
The first section is independent of a concrete implementation of real numbers.
The order and sums need only the listed laws. The second section proves exact
finite identities for the delay profile arising from polynomial sections.
-/
namespace R2D.Addendum255

section Recovery
variable {A : Type} [Add A] [LE A] [LT A] [Zero A]

/-- The part of ordered addition used in the two-length comparison. -/
structure Scale (A : Type) [Add A] [LE A] [LT A] [Zero A] : Prop where
  refl : ∀ a : A, a ≤ a
  trans : ∀ {a b c : A}, a ≤ b → b ≤ c → a ≤ c
  antisymm : ∀ {a b : A}, a ≤ b → b ≤ a → a = b
  comm : ∀ a b : A, a + b = b + a
  assoc : ∀ a b c : A, a + b + c = a + (b + c)
  shift : ∀ {a b : A} (c : A), a + c ≤ b + c ↔ a ≤ b
  small : ∀ e : A, 0 < e → ∃ d : A, 0 < d ∧ d + d ≤ e

variable (s : Scale A)
include s

theorem add_le {a b c d : A} (h : a ≤ b) (h' : c ≤ d) :
    a + c ≤ b + d := by
  apply s.trans ((s.shift c).mpr h)
  rw [s.comm b c, s.comm b d]
  exact (s.shift b).mpr h'

theorem cancel {a b c : A} (h : a + c = b + c) : a = b := by
  apply s.antisymm
  · exact (s.shift c).mp (h ▸ s.refl _)
  · exact (s.shift c).mp (h ▸ s.refl _)

theorem shuffle (a b c d : A) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [s.assoc a b, ← s.assoc b, s.comm b c, s.assoc c b, s.assoc a c]

/-- R is section rank, D its deficit against linear growth L, B joining gain. -/
theorem deficit_identity (R D L B : Nat → A)
    (lin : ∀ k, L (k+k) = L k + L k)
    (deficit : ∀ k, D k + R k = L k)
    (join : ∀ k, B k + (R k + R k) = R (k+k)) (k : Nat) :
    B k + D (k+k) = D k + D k := by
  apply cancel s (c := R k + R k)
  rw [shuffle s (D k) (D k), deficit, ← lin, ← deficit]
  rw [s.comm (B k) (D (k+k)), s.assoc, join]

/-- Convergence with an upper bound, tested against every positive tolerance. -/
def FromBelow (R : Nat → A) (H : A) : Prop :=
  (∀ k, R k ≤ H) ∧ ∀ e : A, 0 < e → ∃ k₀, ∀ k ≥ k₀, H ≤ R k + e

theorem gain_bound {B D : Nat → A} (eqn : ∀ k, B k + D (k+k) = D k + D k)
    (mono : ∀ k, D k ≤ D (k+k)) (k : Nat) : B k ≤ D k := by
  apply (s.shift (D (k+k))).mp
  rw [eqn]
  exact add_le s (s.refl _) (mono k)

theorem exact_iff {B D : Nat → A} {H : A}
    (eqn : ∀ k, B k + D (k+k) = D k + D k)
    (mono : ∀ k, D k ≤ D (k+k)) (cap : ∀ k, D k ≤ H) (k : Nat) :
    B k = H ↔ D k = H := by
  constructor
  · intro h
    exact s.antisymm (cap k) (h ▸ gain_bound s eqn mono k)
  · intro h
    have h₂ : D (k+k) = H := s.antisymm (cap _) (h ▸ mono k)
    apply cancel s (c := D (k+k))
    rw [eqn, h, h₂]

theorem gain_limit {B D : Nat → A} {H : A}
    (eqn : ∀ k, B k + D (k+k) = D k + D k)
    (mono : ∀ k, D k ≤ D (k+k)) (h : FromBelow D H) : FromBelow B H := by
  refine ⟨fun k => s.trans (gain_bound s eqn mono k) (h.1 k), ?_⟩
  intro e he
  obtain ⟨d, hd, hs⟩ := s.small e he
  obtain ⟨j,hj⟩ := h.2 d hd
  refine ⟨j, ?_⟩
  intro k hk
  apply (s.shift (D (k+k))).mp
  letI : Trans (α := A) (· ≤ ·) (· ≤ ·) (· ≤ ·) := ⟨fun h₁ h₂ => s.trans h₁ h₂⟩
  calc
    H + D (k+k) ≤ H + H := add_le s (s.refl H) (h.1 _)
    _ ≤ (D k + d) + (D k + d) := add_le s (hj k hk) (hj k hk)
    _ = (B k + D (k+k)) + (d + d) := by rw [shuffle s, eqn]
    _ ≤ (B k + D (k+k)) + e := add_le s (s.refl _) hs
    _ = (B k + e) + D (k+k) := by rw [s.assoc, s.comm (D (k+k)) e, s.assoc]

/-- Equal lengths are unnecessary. This identity cancels any additive baseline. -/
theorem joint_identity (R D L : Nat → A) (B : Nat → Nat → A)
    (lin : ∀ a b, L (a+b) = L a + L b)
    (deficit : ∀ k, D k + R k = L k)
    (join : ∀ a b, B a b + (R a + R b) = R (a+b)) (a b : Nat) :
    B a b + D (a+b) = D a + D b := by
  apply cancel s (c := R a + R b)
  rw [shuffle s (D a) (D b), deficit, deficit, ← lin, ← deficit]
  rw [s.comm (B a b) (D (a+b)), s.assoc, join]

theorem joint_limit {B : Nat → Nat → A} {D : Nat → A} {H : A}
    (eqn : ∀ a b, B a b + D (a+b) = D a + D b)
    (mono : ∀ a b, a ≤ b → D a ≤ D b) (h : FromBelow D H) :
    ∀ e : A, 0 < e → ∃ j, ∀ a b, j ≤ a → j ≤ b → B a b ≤ H ∧ H ≤ B a b + e := by
  intro e he
  obtain ⟨d,hd,hs⟩ := s.small e he
  obtain ⟨j,hj⟩ := h.2 d hd
  refine ⟨j, ?_⟩
  intro a b ha hb
  constructor
  · apply (s.shift (D (a+b))).mp
    rw [eqn]
    exact add_le s (h.1 a) (mono b (a+b) (by omega))
  · apply (s.shift (D (a+b))).mp
    have h₁ := add_le s (s.refl H) (h.1 (a+b))
    have h₂ := add_le s (hj a ha) (hj b hb)
    rw [shuffle s, ← eqn] at h₂
    have h₃ := add_le s (s.refl (B a b + D (a+b))) hs
    rw [s.assoc (B a b) (D (a+b)) e, s.comm (D (a+b)) e, ← s.assoc (B a b) e] at h₃
    exact s.trans h₁ (s.trans h₂ h₃)

/-- An infimum of height plus rank-loss penalties. The last two fields
express lower semicontinuity at the tested cut and growth for a fixed
positive loss. No convergence of the deficits is postulated. -/
structure PenaltyModel (A X : Type) [Add A] [LE A] [LT A] [Zero A]
    (D : Nat → A) (H : A) where
  h : X → A
  gap : X → A
  pay : Nat → A → A
  zero_add : ∀ a : A, 0 + a = a
  compare : ∀ a b : A, a ≤ b ∨ b ≤ a
  pos_le : ∀ a : A, 0 < a → 0 ≤ a
  height_nonneg : ∀ x, 0 ≤ h x
  penalty_nonneg : ∀ k x, 0 ≤ pay k (gap x)
  mono_k : ∀ j k, j ≤ k → ∀ x, pay j (gap x) ≤ pay k (gap x)
  mono_gap : ∀ k a b, a ≤ b → pay k a ≤ pay k b
  test_self : ∃ x, h x = H ∧ ∀ k, pay k (gap x) = 0
  lower : ∀ k x, D k ≤ h x + pay k (gap x)
  greatest : ∀ k b, (∀ x, b ≤ h x + pay k (gap x)) → b ≤ D k
  approx : ∀ k e, 0 < e → ∃ x, h x + pay k (gap x) ≤ D k + e
  lsc : ∀ e, 0 < e → ∃ d, 0 < d ∧ ∀ x, gap x ≤ d → H ≤ h x + e
  grows : ∀ d, 0 < d → ∃ k, H ≤ pay k d

theorem penalty_mono {X : Type} {D : Nat → A} {H : A}
    (W : PenaltyModel A X D H) (j k : Nat) (h : j ≤ k) : D j ≤ D k := by
  apply W.greatest
  intro x
  exact s.trans (W.lower j x) (add_le s (s.refl _) (W.mono_k _ _ h x))

theorem penalty_limit {X : Type} {D : Nat → A} {H : A}
    (W : PenaltyModel A X D H) : FromBelow D H := by
  have rz (a : A) : a + 0 = a := (s.comm _ _).trans (W.zero_add a)
  refine ⟨?_, ?_⟩
  · obtain ⟨x,hx,h0⟩ := W.test_self
    intro k
    have h := W.lower k x
    rwa [hx,h0,rz] at h
  intro e he
  obtain ⟨a,ha,hae⟩ := s.small e he
  obtain ⟨d,hd,near⟩ := W.lsc a ha
  obtain ⟨j,hj⟩ := W.grows d hd
  refine ⟨j, ?_⟩
  intro k hk
  obtain ⟨x,hx⟩ := W.approx j a ha
  have lim : H ≤ (W.h x + W.pay j (W.gap x)) + a := by
    rcases W.compare (W.gap x) d with h|h
    · have t := add_le s (s.refl (W.h x)) (W.penalty_nonneg j x)
      rw [rz] at t
      exact s.trans (near x h) (add_le s t (s.refl a))
    · have t := add_le s (W.height_nonneg x) (W.mono_gap j _ _ h)
      rw [W.zero_add] at t
      have z := add_le s (s.trans hj t) (W.pos_le a ha)
      rwa [rz] at z
  have l := s.trans lim (add_le s hx (s.refl a))
  rw [s.assoc] at l
  exact s.trans l (add_le s (penalty_mono s W _ _ hk) hae)

/-- Height recovery directly from the rank-deficit variational hypotheses. -/
theorem gain_from_penalty {X : Type} {D : Nat → A} {H : A}
    (W : PenaltyModel A X D H) (R L B : Nat → A)
    (lin : ∀ k, L (k+k) = L k + L k)
    (deficit : ∀ k, D k + R k = L k)
    (join : ∀ k, B k + (R k + R k) = R (k+k)) :
    FromBelow B H :=
  gain_limit s (deficit_identity s R D L B lin deficit join)
    (fun k => penalty_mono s W _ _ (Nat.le_add_right k k)) (penalty_limit s W)


end Recovery

/-- Count of independent coefficients before dividing dimension by refinement. -/
def slots (ds : List Nat) (b : Nat) := (ds.map (fun a => b-a)).sum

def gain (ds : List Nat) (b c : Nat) := slots ds (b+c) - (slots ds b + slots ds c)

@[simp] theorem slots_cons (a : Nat) (ds : List Nat) (b : Nat) :
    slots (a :: ds) b = (b-a) + slots ds b := by simp [slots]

@[simp] theorem slots_nil (b : Nat) : slots [] b = 0 := rfl

theorem superadd (ds : List Nat) (b c : Nat) :
    slots ds b + slots ds c ≤ slots ds (b+c) := by
  induction ds with
  | nil => simp
  | cons a ds ih => simp only [slots_cons]; omega

theorem gain_cons (a : Nat) (ds : List Nat) (b c : Nat) :
    gain (a :: ds) b c = ((b+c-a) - ((b-a)+(c-a))) + gain ds b c := by
  have h := superadd ds b c
  simp only [gain,slots_cons]
  omega

theorem gain_cocycle (ds : List Nat) (b c d : Nat) :
    gain ds b c + gain ds (b+c) d = gain ds b (c+d) + gain ds c d := by
  have h₁ := superadd ds b c
  have h₂ := superadd ds c d
  have h₃ := superadd ds (b+c) d
  have h₄ := superadd ds b (c+d)
  simp only [gain,Nat.add_assoc] at *
  omega

theorem gain_le (ds : List Nat) (b c : Nat) : gain ds b c ≤ ds.sum := by
  induction ds with
  | nil => simp [gain]
  | cons a ds ih => rw [gain_cons,List.sum_cons]; omega

theorem gain_exact (ds : List Nat) (b c : Nat) :
    gain ds b c = ds.sum ↔ ∀ a ∈ ds, a ≤ b ∧ a ≤ c := by
  induction ds with
  | nil => simp [gain]
  | cons a ds ih =>
    have h := gain_le ds b c
    rw [gain_cons,List.sum_cons,List.forall_mem_cons,← ih]
    omega

theorem gain_mono (ds : List Nat) {b c b' c' : Nat} (hb : b ≤ b') (hc : c ≤ c') :
    gain ds b c ≤ gain ds b' c' := by
  induction ds with
  | nil => simp [gain]
  | cons a ds ih => rw [gain_cons,gain_cons]; omega

theorem refine_slots (ds : List Nat) (m b : Nat) :
    slots (ds.map (fun a => m*a)) (m*b) = m * slots ds b := by
  induction ds with
  | nil => simp
  | cons a ds ih => rw [List.map_cons,slots_cons,slots_cons,ih,Nat.mul_add,Nat.mul_sub]

theorem refine_gain (ds : List Nat) (m b c : Nat) :
    gain (ds.map (fun a => m*a)) (m*b) (m*c) = m * gain ds b c := by
  unfold gain
  rw [← Nat.mul_add,refine_slots,refine_slots,refine_slots,Nat.mul_sub,Nat.mul_add]

/-- The count available after any selection of independent columns.
All terms are natural numbers and no truncated error is subtracted. -/
theorem fresh_projection {is ds : List Nat} (pick : is.Sublist ds) (b d : Nat) :
    is.length * d + ds.length * b ≤
    (is.map (fun a => min d (b+d-a))).sum + slots ds b + ds.sum := by
  induction pick with
  | slnil => simp
  | cons a h ih =>
    simp only [List.length_cons,Nat.succ_mul,slots_cons,List.sum_cons]
    omega
  | cons₂ a h ih =>
    simp only [List.length_cons,Nat.succ_mul,slots_cons,List.sum_cons,List.map_cons]
    omega

/-- A choice of columns cannot improve on keeping exactly the positive contributions. -/
theorem optimizer_bound {is ds : List Nat} (pick : is.Sublist ds) (b : Nat) :
    is.length * b ≤ slots ds b + is.sum := by
  induction pick with
  | slnil => simp
  | cons a h ih =>
    rw [slots_cons]
    omega
  | cons₂ a h ih =>
    rw [slots_cons,List.length_cons,List.sum_cons,Nat.succ_mul]
    omega

theorem optimizer_exists (ds : List Nat) (b : Nat) :
    ∃ is : List Nat, is.Sublist ds ∧ is.length * b = slots ds b + is.sum := by
  induction ds with
  | nil => exact ⟨[], List.Sublist.slnil, by simp⟩
  | cons a ds ih =>
    obtain ⟨is,hi,he⟩ := ih
    by_cases h : a < b
    · refine ⟨a :: is,hi.cons₂ a,?_⟩
      rw [slots_cons,List.length_cons,List.sum_cons,Nat.succ_mul]
      omega
    · refine ⟨is,hi.cons a,?_⟩
      rw [slots_cons]
      omega

theorem constant_graph (k : Nat) : slots [0] k = k ∧ gain [0] k k = 0 := by
  simp [gain]

theorem polynomial_graph (a k : Nat) :
    slots [a] k = k-a ∧ (gain [a] k k = a ↔ a ≤ k) := by
  constructor
  · simp
  · have h := gain_exact [a] k k
    simpa using h

def boundedRecords (D k : Nat) := 2^(D*k-1)

theorem joining_ratio (D b c : Nat) (h₁ : 0 < D*b) (h₂ : 0 < D*c) :
    boundedRecords D (b+c) = 2 * (boundedRecords D b * boundedRecords D c) := by
  unfold boundedRecords
  rw [← Nat.pow_add,← Nat.pow_succ', Nat.mul_add]
  congr 1
  omega

theorem two_carries (u M : Nat) (hu : u < 2*M) :
    (u < M ∧ 2*u < 2*M) ∨ (M ≤ u ∧ 2*M ≤ 2*u ∧ 2*u - 2*M < 2*M) := by
  omega

theorem high_digit (v c M : Nat) (hc : c < 2) :
    2*v + c < 2*M ↔ v < M := by omega

end R2D.Addendum255
