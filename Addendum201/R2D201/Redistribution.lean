import Mathlib.Tactic

/-!
# 201.2. Elementary comparisons of occupied positions

A place is an edge, named by its initial mark.  A row and its global
complement have the same relative answers. The statements use no clock.
-/

namespace R2D201.Redistribution

variable {V : Type*} (σ : Equiv.Perm V) (b : V → Bool)

/-- True at an edge on which the prescribed comparison fails. -/
def fails (x : V → Bool) (i : V) : Bool := (x i ^^ x (σ i)) ^^ b i

def Located (x : V → Bool) (e : V) : Prop :=
  ∀ i, fails σ b x i = true ↔ i = e

def Relative (x y : V → Bool) : Prop :=
  ∃ k : Bool, ∀ i, y i = (x i ^^ k)

/-- Hiding a mark compares all remaining signs up to one simultaneous reversal. -/
def Hidden (m : V) (x y : V → Bool) : Prop :=
  ∃ k : Bool, ∀ i, i ≠ m → y i = (x i ^^ k)

abbrev Touch (m i : V) : Prop := m = i ∨ m = σ i

variable [DecidableEq V]

def flip (m : V) (x : V → Bool) (i : V) : Bool :=
  if i = m then !x i else x i

theorem flip_fails (hs : ∀ i, σ i ≠ i) (m : V) (x : V → Bool) (i : V) :
    fails σ b (flip m x) i =
      if Touch σ m i then !(fails σ b x i) else fails σ b x i := by
  have aux (a c d : Bool) :
      ((!a ^^ c) ^^ d) = !((a ^^ c) ^^ d) ∧
      ((a ^^ !c) ^^ d) = !((a ^^ c) ^^ d) := by decide +revert
  by_cases h : m = i
  · subst m
    simp [Touch, fails, flip, hs i, (aux (x i) (x (σ i)) (b i)).1]
  by_cases k : m = σ i
  · simp [Touch, fails, flip, k, (hs i).symm, (aux (x i) (x (σ i)) (b i)).2]
  simp [Touch, fails, flip, h, k, Ne.symm h, Ne.symm k]

omit [DecidableEq V] in
theorem hidden_endpoints {x y : V → Bool} {e f m : V}
    (hx : Located σ b x e) (hy : Located σ b y f) (hef : e ≠ f)
    (h : Hidden m x y) : Touch σ m e ∧ Touch σ m f := by
  obtain ⟨k,hk⟩ := h
  have aux (i : V) (hi : ¬ Touch σ m i) : fails σ b y i = fails σ b x i := by
    simp only [Touch,not_or] at hi
    unfold fails
    rw [hk i (Ne.symm hi.1),hk (σ i) (Ne.symm hi.2)]
    cases k <;> cases x i <;> cases x (σ i) <;> rfl
  constructor
  · by_contra hne
    exact hef ((hy e).mp ((aux e hne).trans ((hx e).mpr rfl)))
  · by_contra hne
    exact hef.symm ((hx f).mp ((aux f hne).symm.trans ((hy f).mpr rfl)))

/-- A flip interchanges the two incident places, preserving single occupancy. -/
theorem flip_transfers (hs : ∀ i, σ i ≠ i) {x : V → Bool} {e f m : V}
    (hx : Located σ b x e) (hef : e ≠ f)
    (he : Touch σ m e) (hf : Touch σ m f) :
    Located σ b (flip m x) f := by
  have pair (i : V) : Touch σ m i ↔ i = e ∨ i = f := by
    constructor
    · intro hi
      rcases he with he|he <;> rcases hf with hf|hf <;> rcases hi with hi|hi
      all_goals first | exact (hef (he.symm.trans hf)).elim
                      | exact (hef (σ.injective (he.symm.trans hf))).elim
                      | exact Or.inl (hi.symm.trans he)
                      | exact Or.inl (σ.injective (hi.symm.trans he))
                      | exact Or.inr (hi.symm.trans hf)
                      | exact Or.inr (σ.injective (hi.symm.trans hf))
    · rintro (rfl|rfl) <;> assumption
  intro i
  rw [flip_fails σ b hs, if_congr (pair i) rfl rfl]
  by_cases ie : i = e
  · simp [ie, (hx e).mpr rfl, hef]
  rw [Bool.eq_false_iff.mpr (mt (hx i).mp ie)]
  by_cases iy : i = f <;> simp [ie, iy]

omit [DecidableEq V] in
theorem same_place {x y : V → Bool} {e : V}
    (conn : ∀ i j, ∃ n : ℕ, (σ ^ n) i = j)
    (hx : Located σ b x e) (hy : Located σ b y e) : Relative x y := by
  have step (i : V) : (x (σ i) ^^ y (σ i)) = (x i ^^ y i) := by
    have h : fails σ b x i = fails σ b y i := Bool.eq_iff_iff.mpr ((hx i).trans (hy i).symm)
    unfold fails at h
    revert h
    generalize x i = a, y i = c, x (σ i) = d, y (σ i) = f, b i = g
    decide +revert
  use x e ^^ y e
  intro i
  have hi : (x i ^^ y i) = (x e ^^ y e) := by
    obtain ⟨n,rfl⟩ := conn e i
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, step, ih]
  rw [← hi]
  cases x i <;> cases y i <;> rfl

/-- Exactly the two different incident places become equal on hiding m. -/
theorem hidden_iff (hs : ∀ i, σ i ≠ i)
    (conn : ∀ i j, ∃ n : ℕ, (σ ^ n) i = j)
    {x y : V → Bool} {e f m : V}
    (hx : Located σ b x e) (hy : Located σ b y f) (hef : e ≠ f) :
    Hidden m x y ↔ Touch σ m e ∧ Touch σ m f := by
  refine ⟨hidden_endpoints σ b hx hy hef, ?_⟩
  rintro ⟨he,hf⟩
  have h := flip_transfers σ b hs hx hef he hf
  obtain ⟨k,hk⟩ := same_place σ b conn h hy
  exact ⟨k, fun i hi => by simpa [flip,hi] using hk i⟩

/-- Changing any other mark cannot leave a single exception. -/
theorem allowed_flip_iff (hs : ∀ i, σ i ≠ i) {x : V → Bool} {e m : V}
    (hx : Located σ b x e) :
    (∃ f, Located σ b (flip m x) f) ↔ Touch σ m e := by
  constructor
  · rintro ⟨f,hf⟩
    by_contra hn
    have he : e = f := (hf e).mp (by rw [flip_fails σ b hs, if_neg hn]; exact (hx e).mpr rfl)
    have hme : m ≠ e := fun h => hn (Or.inl h)
    have hmf : m ≠ f := he ▸ hme
    apply hmf
    apply (hf m).mp
    rw [flip_fails σ b hs, if_pos (show Touch σ m m from Or.inl rfl),
        Bool.eq_false_iff.mpr (mt (hx m).mp hme)]
    rfl
  · rintro (h|h)
    · subst m
      exact ⟨σ.symm e,flip_transfers σ b hs hx
        (fun h => hs e ((congrArg σ h).trans (σ.apply_symm_apply e))) (Or.inl rfl) (Or.inr (σ.apply_symm_apply _).symm)⟩
    · subst m
      exact ⟨σ e,flip_transfers σ b hs hx (hs e).symm (Or.inr rfl) (Or.inl rfl)⟩

end R2D201.Redistribution
