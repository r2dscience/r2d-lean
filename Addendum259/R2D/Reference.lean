import R2D.Basic

/-!
# Addendum 259 — finite reference flags

Only the balanced two-class readings of four positions are needed.  At the
zero cut the chart identifies the ranks with the masses of two fair,
independent sign tests.  These tests are the signs of the chart coordinates,
not the arithmetic signs used as labels of the positions.

Ranks and masses are expressed in common integer units.  Only the three
indicated ranks enter the argument.  All finite sums below therefore also
apply to a four-atom sign law measured in quarter units.
-/

namespace R2D.Addendum259.Reference

abbrev Reading := State → Bool

/-- The third pairing, AD | BC. -/
def diag (s : State) : Bool := xor s.1 s.2

def swap (a b s : State) : State := if s = a then b else if s = b then a else s

/-- For an involution, direct and inverse transport agree. -/
abbrev Involution (p : State → State) := ∀ s, p (p s) = s

/-- Agreement of the class relations after relabeling. -/
abbrev Carries (p : State → State) (q r : Reading) :=
  ∀ s t, (q (p s) == q (p t)) = (r s == r t)

/-- We can test a universal statement on the four displayed positions. -/
theorem all_states (P : State → Prop) : (∀ s, P s) ↔ P A ∧ P B ∧ P C ∧ P D := by
  refine ⟨fun h => ⟨h _, h _, h _, h _⟩, ?_⟩
  rintro ⟨ha,hb,hc,hd⟩ ⟨u,v⟩
  cases u <;> cases v
  · exact ha
  · exact hb
  · exact hc
  · exact hd

local instance (P : State → Prop) [DecidablePred P] : Decidable (∀ s, P s) :=
  decidable_of_iff (P A ∧ P B ∧ P C ∧ P D) (all_states P).symm

theorem swap_involution : ∀ a b : State, Involution (swap a b) := by decide
theorem step_involution : Involution step := by decide

/-- The masses of the four joint sign outcomes.  The last equation is
the independence criterion for a two-by-two probability table. -/
structure Signs where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  nonempty : 0 < a + b + c + d
  first : a + b = c + d
  second : a + c = b + d
  independent : a * d = b * c

/-- Fair independent tests give equal mass to each quadrant. -/
theorem quarters (w : Signs) : w.a = w.b ∧ w.a = w.c ∧ w.a = w.d ∧ 0 < w.a := by
  have hr := w.first
  have hc := w.second
  have hp := w.nonempty
  have hd : w.d = w.a := by omega
  have hb : w.c = w.b := by omega
  have e := w.independent
  rw [hd,hb] at e
  have eq : w.a = w.b := by
    apply (Nat.pow_left_inj (n := 2) (by decide)).mp
    simpa only [Nat.pow_two] using e
  omega

def Admissible (q : Reading) : Prop := q = row ∨ q = col ∨ q = diag

/-- The restriction of chart congruence and relabeling to the readings
under discussion.  The implication is deliberately one-way. -/
structure Chart (F : Type) where
  flag : Reading → F
  move : (State → State) → F → F
  transport : ∀ p q r, Admissible q → Admissible r → Involution p →
    Carries p q r → move p (flag q) = flag r

variable {F : Type}

/-- The zero-cut ranks used by the figure, measured in the units of w.
The diagonal entries are the ranks of the individual cuts. -/
structure ZeroCut (T : Chart F) where
  w : Signs
  meet : F → F → Nat
  first : meet (T.flag row) (T.flag row) = w.a + w.b
  second : meet (T.flag col) (T.flag col) = w.a + w.c
  joint : meet (T.flag row) (T.flag col) = w.a

def Signs.total (w : Signs) := w.a + w.b + w.c + w.d

variable {T : Chart F}

/-- Both ranks are one half of the total.  Their meet has rank one quarter. -/
theorem zero_cut_ranks (Z : ZeroCut T) :
    2 * Z.meet (T.flag row) (T.flag row) = Z.w.total ∧
    2 * Z.meet (T.flag col) (T.flag col) = Z.w.total ∧
    4 * Z.meet (T.flag row) (T.flag col) = Z.w.total := by
  rw [Z.first,Z.second,Z.joint]
  unfold Signs.total
  obtain ⟨e,f,g,_⟩ := quarters Z.w
  omega

theorem different_flags (Z : ZeroCut T) : T.flag row ≠ T.flag col := by
  intro eq
  obtain ⟨h,_,k⟩ := zero_cut_ranks Z
  rw [eq] at h k
  have pos : 0 < Z.w.total := Z.w.nonempty
  omega

/-- The dynamical update swaps AB and CD at the same time. -/
theorem simultaneous : step = swap A B ∘ swap C D := by
  funext s
  exact (show ∀ t, step t = (swap A B ∘ swap C D) t by decide) s

theorem both_fixed (T : Chart F) :
    T.move step (T.flag row) = T.flag row ∧ T.move step (T.flag col) = T.flag col :=
  ⟨T.transport step row row (.inl rfl) (.inl rfl) step_involution (by decide),
   T.transport step col col (.inr (.inl rfl)) (.inr (.inl rfl)) step_involution (by decide)⟩

/-- Exchanging B and C by itself changes readings. -/
theorem exchange_BC (T : Chart F) :
    T.move (swap B C) (T.flag row) = T.flag col ∧
    T.move (swap B C) (T.flag col) = T.flag row :=
  ⟨T.transport _ row col (.inl rfl) (.inr (.inl rfl)) (swap_involution B C) (by decide),
   T.transport _ col row (.inr (.inl rfl)) (.inl rfl) (swap_involution B C) (by decide)⟩

/-- A single AB exchange keeps the row reading and turns the column
reading into the third pairing.  AC interchanges the roles. -/
theorem exchanges (T : Chart F) :
    (T.move (swap A B) (T.flag row) = T.flag row ∧
     T.move (swap A B) (T.flag col) = T.flag diag) ∧
    (T.move (swap A C) (T.flag row) = T.flag diag ∧
     T.move (swap A C) (T.flag col) = T.flag col) := by
  have hr : Admissible row := .inl rfl
  have hc : Admissible col := .inr (.inl rfl)
  have hd : Admissible diag := .inr (.inr rfl)
  exact ⟨⟨T.transport _ _ _ hr hr (swap_involution A B) (by decide),
          T.transport _ _ _ hc hd (swap_involution A B) (by decide)⟩,
         ⟨T.transport _ _ _ hr hd (swap_involution A C) (by decide),
          T.transport _ _ _ hc hc (swap_involution A C) (by decide)⟩⟩

theorem third_distinct (Z : ZeroCut T) :
    T.flag row ≠ T.flag diag ∧ T.flag col ≠ T.flag diag := by
  have hd : Admissible diag := .inr (.inr rfl)
  obtain ⟨⟨a,_⟩,⟨_,b⟩⟩ := exchanges T
  constructor
  · intro e
    have h := T.transport _ _ col hd (.inr (.inl rfl)) (swap_involution A B) (by decide)
    rw [← e,a] at h
    exact different_flags Z h
  · intro e
    have h := T.transport _ _ row hd (.inl rfl) (swap_involution A C) (by decide)
    rw [← e,b] at h
    exact different_flags Z h.symm

/-- Exhaustive table of class relations for the sixteen ordered tests. -/
abbrev Table (q r : Reading) := ∀ a b : State,
    (q a = q b ∧ Carries (swap a b) q q) ∨
    (q a ≠ q b ∧ (Carries (swap a b) q r ∨ Carries (swap a b) q diag))

theorem swap_table : Table row col ∧ Table col row := by decide

theorem recover {q r : Reading} (hq : Admissible q) (hr : Admissible r)
    (test : Table q r) (d : T.flag q ≠ T.flag r) (e : T.flag q ≠ T.flag diag)
    (a b : State) : q a = q b ↔ T.move (swap a b) (T.flag q) = T.flag q := by
  have act := T.transport (swap a b) q
  rcases test a b with ⟨same,h⟩ | ⟨diff,h | h⟩
  · exact iff_of_true same (act _ hq hq (swap_involution _ _) h)
  · rw [act _ hq hr (swap_involution _ _) h]
    exact iff_of_false diff (Ne.symm d)
  · rw [act _ hq (.inr (.inr rfl)) (swap_involution _ _) h]
    exact iff_of_false diff (Ne.symm e)

/-- Both partitions are recovered from single exchanges, although
the double exchange fixes both flags. -/
theorem flag_recovery (Z : ZeroCut T) (a b : State) :
    (row a = row b ↔ T.move (swap a b) (T.flag row) = T.flag row) ∧
    (col a = col b ↔ T.move (swap a b) (T.flag col) = T.flag col) := by
  have hr : Admissible row := .inl rfl
  have hc : Admissible col := .inr (.inl rfl)
  obtain ⟨d,e⟩ := third_distinct Z
  have h := different_flags Z
  exact ⟨recover hr hc swap_table.1 h d a b,
         recover hc hr swap_table.2 (Ne.symm h) e a b⟩

theorem exchange_AB (Z : ZeroCut T) :
    T.move (swap A B) (T.flag row) = T.flag row ∧
    T.move (swap A B) (T.flag col) ≠ T.flag col := by
  obtain ⟨a,b⟩ := flag_recovery Z A B
  exact ⟨a.mp rfl, fun h => Bool.false_ne_true (b.mpr h)⟩

/- A finite witness for the restricted hypotheses.  Each flag is its
equivalence relation. For the two tested cuts we count the common
members of the classes containing A. This witness only models the
comparisons required here. -/
abbrev Relation := State → State → Bool

def pairings : Chart Relation where
  flag q x y := q x == q y
  move p f x y := f (p x) (p y)
  transport _ _ _ _ _ _ h := funext fun s => funext fun t => h s t

def finiteCuts : ZeroCut pairings where
  w := ⟨1,1,1,1,by decide,rfl,rfl,rfl⟩
  meet f g := (states.filter (fun s => f A s && g A s)).length
  first := rfl
  second := rfl
  joint := rfl

theorem finite_witness : pairings.flag row ≠ pairings.flag col :=
  different_flags finiteCuts

end R2D.Addendum259.Reference
