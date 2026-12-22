import R2DPartI.Limits

/-!
# A comparison model for Part I §6, Part II §14 and Part III §§1–2

Both coordinates face the same instrument. An offset of zero is the common
reference. A true bit has a specified positive separation from it. Every
threshold at or above k is available. The instrument never names a preferred
axis. The limit label is the set of records eventually indistinguishable in
all permitted tests. This explicit family is an additional comparison model.
-/
set_option autoImplicit false
noncomputable section
namespace R2D.Proofs.Horizons
open Filter R2D.PartI R2D.PartI.Carry
abbrev Record := Bool × Bool

def offset (s : ℕ) (b : Bool) : ℕ := if b then s else 0

def tests (d r k : ℕ) (x : Record) (t : {t : ℕ // k ≤ t}) : Prop × Prop :=
  (t.val ≤ offset d x.1, t.val ≤ offset r x.2)

private theorem axis (s t : ℕ) (ht : 0 < t) (a b : Bool) :
    (t ≤ offset s a) = (t ≤ offset s b) ↔ (t ≤ s → a = b) := by
  cases a <;> cases b <;> simp [offset, ht.ne']

/-- Equality for the whole family of permitted tests. The threshold k
separates any pair separable by any larger threshold. -/
theorem all_tests (d r k : ℕ) (hk : 0 < k) (x y : Record) :
    tests d r k x = tests d r k y ↔
    (k ≤ d → x.1 = y.1) ∧ (k ≤ r → x.2 = y.2) := by
  constructor
  · intro h
    have e := congrFun h ⟨k, le_rfl⟩
    exact ⟨(axis d k hk _ _).mp (congrArg Prod.fst e),
      (axis r k hk _ _).mp (congrArg Prod.snd e)⟩
  · rintro ⟨hd, hr⟩
    funext t
    have ht := lt_of_lt_of_le hk t.property
    exact Prod.ext ((axis d _ ht _ _).mpr (fun h => hd (t.property.trans h)))
      ((axis r _ ht _ _).mpr (fun h => hr (t.property.trans h)))

theorem visibility (d r k : ℕ) (hk : 0 < k) :
    (Determines (tests d r k) Prod.fst ↔ k ≤ d) ∧
    (Determines (tests d r k) Prod.snd ↔ k ≤ r) := by
  simp only [determines_iff, all_tests d r k hk]
  constructor
  · refine ⟨fun h => ?_, fun h _ _ e => e.1 h⟩
    by_contra hn
    exact Bool.false_ne_true (h (false,false) (true,false)
      ⟨fun a => (hn a).elim, fun _ => rfl⟩)
  · refine ⟨fun h => ?_, fun h _ _ e => e.2 h⟩
    by_contra hn
    exact Bool.false_ne_true (h (false,false) (false,true)
      ⟨fun _ => rfl, fun a => (hn a).elim⟩)

/-- A shared positive threshold below both offsets retains the entire pair. -/
theorem thermal (d r k : ℕ) (hk : 0 < k) :
    Function.Injective (tests d r k) ↔ k ≤ min d r := by
  rw [le_min_iff, ← (visibility d r k hk).1, ← (visibility d r k hk).2]
  simp only [determines_iff]
  exact ⟨fun f => ⟨fun _ _ e => congrArg _ (f e), fun _ _ e => congrArg _ (f e)⟩,
    fun h x y e => Prod.ext (h.1 x y e) (h.2 x y e)⟩

/-- A limiting record identifies x by the entire set of records that no
permitted comparison can separate from x at all sufficiently late stages. -/
def limitRead (D R K : ℕ → ℕ) : Limits.Resolution Record (Set Record) Bool Bool :=
  ⟨fun x => {y | ∀ᶠ n in atTop, tests (D n) (R n) (K n) x =
     tests (D n) (R n) (K n) y}, Prod.fst, Prod.snd⟩

theorem limit_eq (D R K : ℕ → ℕ) (x y : Record) :
    (limitRead D R K).label x = (limitRead D R K).label y ↔
      ∀ᶠ n in atTop, tests (D n) (R n) (K n) x = tests (D n) (R n) (K n) y := by
  constructor
  · intro h
    have hyy : y ∈ (limitRead D R K).label y := Eventually.of_forall fun _ => rfl
    rwa [← h] at hyy
  · intro h
    ext z
    exact ⟨fun hx => (h.and hx).mono fun _ e => e.1.symm.trans e.2,
      fun hy => (h.and hy).mono fun _ e => e.1.trans e.2⟩

/-- Exact limit test. A distinction survives iff arbitrarily late stages
resolve it. A finite initial segment cannot determine the answer. -/
theorem limit_visibility (D R K : ℕ → ℕ) (hk : ∀ᶠ n in atTop, 0 < K n) :
    (Determines (limitRead D R K).label Prod.fst ↔ ∃ᶠ n in atTop, K n ≤ D n) ∧
    (Determines (limitRead D R K).label Prod.snd ↔ ∃ᶠ n in atTop, K n ≤ R n) := by
  simp only [determines_iff, limit_eq, Filter.Frequently]
  constructor
  · constructor
    · intro h bad
      exact Bool.false_ne_true (h (false,false) (true,false) ((hk.and bad).mono fun n e =>
        (all_tests _ _ _ e.1 _ _).mpr ⟨fun a => (e.2 a).elim, fun _ => rfl⟩))
    · intro h x y e
      by_contra hn
      exact h ((hk.and e).mono fun n t => fun a =>
        hn (((all_tests _ _ _ t.1 _ _).mp t.2).1 a))
  · constructor
    · intro h bad
      exact Bool.false_ne_true (h (false,false) (false,true) ((hk.and bad).mono fun n e =>
        (all_tests _ _ _ e.1 _ _).mpr ⟨fun _ => rfl, fun a => (e.2 a).elim⟩))
    · intro h x y e
      by_contra hn
      exact h ((hk.and e).mono fun n t => fun a =>
        hn (((all_tests _ _ _ t.1 _ _).mp t.2).2 a))

/-- Endpoint and recurrence separations use the same exponents as the
instrument. The recurrence product is the ratio along N j = r^j. -/
def H (d r : ℕ) (n : ℕ) : ℝ :=
  Readings.imbalance 1 ((d : ℝ)^n) n (fun _ => r)

theorem common_counts (d r : ℕ) (hd : 0 < d) (hr : 0 < r) (n : ℕ) :
    H d r n = Real.log ((d : ℝ)^n) - Real.log ((r : ℝ)^n) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  unfold H
  rw [Readings.imbalance_common_domain n _ (fun j => (r : ℝ)^j)
      one_ne_zero (by positivity) (by intros; positivity)]
  · simp [abs_of_pos (pow_pos hd' n)]
  · intro j _
    rw [pow_succ, mul_comm, mul_div_cancel_right₀ _ (by positivity)]

def wide (n : ℕ) := 2^n
def unit (_ : ℕ) := 1

theorem positive : Tendsto (H 2 1) atTop atTop := by
  have h : H 2 1 = fun n : ℕ => (n : ℝ) * Real.log 2 := by
    funext n
    simp [common_counts 2 1 (by decide) (by decide), Real.log_pow]
  rw [h]
  exact tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num))

theorem negative : Tendsto (H 1 2) atTop atBot := by
  have h : H 1 2 = fun n => -H 2 1 n := by
    funext n
    rw [common_counts 1 2 (by decide) (by decide),
        common_counts 2 1 (by decide) (by decide), neg_sub]
  rw [h]
  exact tendsto_neg_atTop_atBot.comp positive

theorem threshold_gap : ∀ᶠ n in atTop, unit n < wide n :=
  (eventually_ge_atTop 1).mono fun _ h => one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega)

theorem gravitational :
    (limitRead wide unit wide).distinctionHorizon (H 2 1) := by
  have v := limit_visibility wide unit wide (Eventually.of_forall fun n => by
    unfold wide; positivity)
  exact ⟨positive, v.1.mpr (Eventually.of_forall (fun _ => le_rfl)).frequently,
    fun h => (v.2.mp h) (threshold_gap.mono fun _ t => not_le.mpr t)⟩

theorem quantum :
    (limitRead unit wide wide).recurrenceHorizon (H 1 2) := by
  have v := limit_visibility unit wide wide (Eventually.of_forall fun n => by
    unfold wide; positivity)
  exact ⟨negative, v.2.mpr (Eventually.of_forall (fun _ => le_rfl)).frequently,
    fun h => (v.1.mp h) (threshold_gap.mono fun _ t => not_le.mpr t)⟩

/-- Adjust just the resolving scale, leaving both count sequences unchanged. -/
theorem control (D R : ℕ → ℕ) (d : ∀ n, 0 < D n) (r : ∀ n, 0 < R n) :
    Function.Injective (limitRead D R unit).label := by
  intro x y e
  obtain ⟨n,hn⟩ := ((limit_eq _ _ _ _ _).mp e).exists
  exact ((thermal _ _ 1 Nat.zero_lt_one).mpr (le_min (d n) (r n))) hn

theorem same_counts_control :
    ¬ (limitRead wide unit unit).distinctionHorizon (H 2 1) ∧
    ¬ (limitRead unit wide unit).recurrenceHorizon (H 1 2) := by
  have hw (n : ℕ) : 0 < wide n := by unfold wide; positivity
  have hu (n : ℕ) : 0 < unit n := by exact Nat.zero_lt_one
  exact ⟨fun h => h.2.2 ((determines_iff _ _).mpr fun _ _ e =>
    congrArg Prod.snd (control wide unit hw hu e)),
    fun h => h.2.2 ((determines_iff _ _).mpr fun _ _ e =>
    congrArg Prod.fst (control unit wide hu hw e))⟩
end R2D.Proofs.Horizons
