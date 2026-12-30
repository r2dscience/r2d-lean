import Std

/-!
# Addendum 249. Direction on the complete comparison.
All steps are formal possibilities. Monotonicity at a fixed receiver is an explicit
hypothesis. The interpretation of the background via the Second Law is a premise.
-/
namespace R2D.Direction

universe u
variable {X : Type u} {T : X → X → Prop} {b : X → Nat}

inductive Passage (T : X → X → Prop) : X → X → Prop where
  | stay (x : X) : Passage T x x
  | step {x y z : X} : T x y → Passage T y z → Passage T x z

def Oriented (T : X → X → Prop) (b : X → Nat) : Prop :=
  ∀ ⦃x y⦄, T x y → b x ≤ b y

theorem passage_monotone (h : Oriented T b) {x z : X} (p : Passage T x z) :
    b x ≤ b z := by
  induction p with
  | stay => exact Nat.le_refl _
  | step edge _ ih => exact Nat.le_trans (h edge) ih

theorem strict_no_return (h : Oriented T b) {x y : X} (rise : b x < b y) :
    ¬ Passage T y x := by
  intro back
  exact Nat.not_le_of_lt rise (passage_monotone h back)

theorem return_requires_equal_background (h : Oriented T b)
    {x y : X} (p : Passage T x y) (q : Passage T y x) : b x = b y :=
  Nat.le_antisymm (passage_monotone h p) (passage_monotone h q)

theorem closed_passage_constant (h : Oriented T b)
    {x y z : X} (p : Passage T x y) (q : Passage T y z)
    (same : b z = b x) : b y = b x :=
  Nat.le_antisymm (same ▸ passage_monotone h q) (passage_monotone h p)

theorem no_inverse_at_strict_step (h : Oriented T b) (R L : X → X)
    (hL : ∀ y, T y (L y)) (x : X) (rise : b x < b (R x)) :
    L (R x) ≠ x := by
  intro he
  have hh := h (hL (R x))
  rw [he] at hh
  exact Nat.not_le_of_lt rise hh

/-- The orientation of every permitted step by itself does not give a positive increment. -/
theorem no_return_without_rise :
    ∃ (t : Bool → Bool → Prop) (w : Bool → Nat), Oriented t w ∧
      (∀ x, t x true) ∧ ¬ Passage t true false ∧ w false = w true := by
  let t : Bool → Bool → Prop := fun _ y => y = true
  refine ⟨t, fun _ => 1, fun _ _ _ => Nat.le_refl _, fun _ => rfl, ?_, rfl⟩
  have h : Oriented t (fun a => if a then 1 else 0) := by
    intro x y edge
    change y = true at edge
    rw [edge]
    cases x <;> decide
  exact strict_no_return h (by decide)

/-- A candidate renewal may be required to grow even when some other
    candidates are admissible but fail the continuation test. -/
def RequiredGrowth (admit success : X → Prop) (before after : X → Nat) : Prop :=
  (∃ x, admit x ∧ success x) ∧ ∀ x, admit x → success x → before x < after x

theorem required_iff_no_reciprocal {a s : X → Prop} {u v : X → Nat}
    (existsGood : ∃ x, a x ∧ s x) (h : ∀ x, a x → s x → u x ≤ v x) :
    RequiredGrowth a s u v ↔ ¬ ∃ x, a x ∧ s x ∧ u x = v x := by
  constructor
  · rintro ⟨_,hs⟩ ⟨x,hx,ok,eq⟩
    exact Nat.ne_of_lt (hs x hx ok) eq
  · intro no
    refine ⟨existsGood, fun x hx ok => ?_⟩
    exact Nat.lt_of_le_of_ne (h x hx ok) fun eq => no ⟨x,hx,ok,eq⟩

/-- Preservation of the full receiver is exactly the extra step needed to
    transfer the no-return result to a reading. -/
theorem no_return_in_faithful_read {Y : Type} (h : Oriented T b) (q : X → Y)
    (keeps : ∀ x z, q x = q z → b x = b z)
    {x y z : X} (rise : b x < b y) (rest : Passage T y z) : q x ≠ q z := by
  intro eq
  have e := keeps x z eq
  have k := passage_monotone h rest
  omega

/- The full domain here uses words in reverse order. The last digit of (232.3)
   is stored first. A nonempty word is represented by its head and tail. -/
abbrev Cut := Bool × Bool × Bool × List Bool
abbrev Extended := Cut × Bool
abbrev NextCut := Bool × Bool × Bool × (Bool × List Bool)

def renew : Extended → NextCut
  | ((s,i,j,w),a) => (s ^^ i, a, j, (i,w))

def reconstruct : NextCut → Extended
  | (d,a,j,(i,w)) => ((d ^^ i, i, j, w), a)

theorem reconstruct_renew (x : Extended) : reconstruct (renew x) = x := by
  rcases x with ⟨⟨s,i,j,w⟩,a⟩
  cases s <;> cases i <;> rfl

theorem renew_reconstruct (y : NextCut) : renew (reconstruct y) = y := by
  rcases y with ⟨d,a,j,i,w⟩
  cases d <;> cases i <;> rfl

def forgetShape : NextCut → Cut
  | (d,a,j,(i,w)) => (d,a,j,i::w)
def Advance (x y : Cut) : Prop := ∃ a, y = forgetShape (renew (x,a))
def background (x : Cut) : Nat := 2^(x.2.2.2.length + 1)

theorem renewal_doubles {x y : Cut} (h : Advance x y) :
    background y = background x * 2 := by
  obtain ⟨a,rfl⟩ := h
  rcases x with ⟨s,i,j,w⟩
  exact Nat.pow_succ 2 (w.length+1)

theorem renewal_strict {x y : Cut} (h : Advance x y) : background x < background y := by
  rw [renewal_doubles h]
  have hp : 0 < background x := Nat.pow_pos (by decide)
  omega

theorem renewal_no_undo {x y : Cut} (h : Advance x y) : ¬ Passage Advance y x :=
  strict_no_return (fun _ _ e => Nat.le_of_lt (renewal_strict e)) (renewal_strict h)

/-- Projection to a phase can forget an arbitrarily strict background step. -/
def liftStep {Y : Type} (P : Y → Y) (x : Nat × Y) : Nat × Y := (2*x.1, P x.2)

theorem lifted_strict {Y : Type} (P : Y → Y) (x : Nat × Y) (hx : 0 < x.1) :
    x.1 < (liftStep P x).1 ∧ (liftStep P x).2 = P x.2 := by
  simp only [liftStep]
  exact ⟨by omega,trivial⟩

abbrev Mark := Bool × Bool
def carry (x : Mark) : Mark := (x.1 ^^ x.2, !x.2)
def independent (x : Mark) : Mark := (x.1, !x.2)

theorem carry_two (x : Mark) : carry (carry x) = (!x.1,x.2) := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem carry_four (x : Mark) : carry (carry (carry (carry x))) = x := by
  simp only [carry_two, Bool.not_not]

theorem carry_not_two (x : Mark) : carry (carry x) ≠ x := by
  rw [carry_two]
  rcases x with ⟨a,b⟩
  cases a <;> simp

theorem independent_two (x : Mark) : independent (independent x) = x := by
  simp [independent]

theorem carry_with_constant_background (x : Nat × Mark) :
    let R := fun y : Nat × Mark => (y.1,carry y.2)
    (R x).1 = x.1 ∧ R (R x) ≠ x ∧ R (R (R (R x))) = x := by
  refine ⟨rfl, fun he => carry_not_two x.2 (congrArg Prod.snd he), ?_⟩
  exact Prod.ext rfl (carry_four x.2)

end R2D.Direction
