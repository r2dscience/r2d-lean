import R2D.Counts

/-! A detector records a function on *all* natural times.  Equality of
the laws is proved by an explicit permutation of the four possible starts.
No finite cutoff or probability library is needed. -/
namespace R2D.Addendum259.Records
open Reference Counts

def history (q : Reading) (s : State) (n : Nat) := q (iter step n s)

theorem changes (s : State) : diag (step s) = !(diag s) := by
  obtain ⟨u,v⟩ := s
  cases u <;> cases v <;> rfl

theorem product (s : State) : sign (diag s) = sign (row s) * sign (col s) := by
  obtain ⟨u,v⟩ := s
  cases u <;> cases v <;> rfl

theorem induced (q : Reading) (h : Admissible q) :
    ∃ f : Bool → Bool, ∀ s : State, q (step s) = f (q s) := by
  rcases h with h|h|h <;> subst q
  · exact ⟨id, fun _ => rfl⟩
  · exact ⟨Bool.not, fun _ => rfl⟩
  · exact ⟨Bool.not, changes⟩

theorem full_record (q : Reading) (h : Admissible q) (s t : State) :
    history q s = history q t ↔ q s = q t := by
  constructor
  · exact fun same => congrFun same 0
  · intro e
    obtain ⟨f,hf⟩ := induced q h
    funext n
    unfold history
    rw [Enclosure.transport step f q hf, Enclosure.transport step f q hf, e]

/-- This is a finite-fiber count even when the outputs are infinite sequences. -/
def compatible (q : Reading) (s : State) := fiber q (q s)

theorem compatible_iff (q : Reading) (h : Admissible q) (s t : State) :
    t ∈ compatible q s ↔ history q t = history q s := by
  rw [full_record q h]
  simp [compatible,fiber,enumeration.2 t]

theorem record_bit (q : Reading) (h : Admissible q) (s : State) :
    Bits states.length (compatible q s).length 1 :=
  (single_bit q h (q s)).1

/-- Relabel the starts by interchanging only C and D. -/
def partner := swap C D

theorem partner_twice (s : State) : partner (partner s) = s :=
  swap_involution C D s

theorem paired (s : State) : history col s = history diag (partner s) := by
  funext n
  induction n with
  | zero =>
    obtain ⟨u,v⟩ := s
    cases u <;> cases v <;> rfl
  | succ n ih =>
    change (!(history col s n)) = diag (step (iter step n (partner s)))
    rw [changes, ih]
    rfl

theorem different_members : col A = col C ∧ diag A ≠ diag C := by decide

theorem same_at_A : history col A = history diag A := paired A

theorem law :
    (states.map (history col)).Perm (states.map (history diag)) := by
  simp only [states, List.map_cons, List.map_nil, paired]
  exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ []))

/-- Uniform sampling, stated as equality of counts for every binary
test of the entire record, including tests of any finite prefix. -/
theorem every_test (P : (Nat → Bool) → Bool) :
    ((states.map (history col)).filter P).length =
    ((states.map (history diag)).filter P).length :=
  (law.filter P).length_eq

theorem distinct_flags_same_law {F : Type} {T : Chart F} (z : ZeroCut T) :
    T.flag col ≠ T.flag diag ∧
    (states.map (history col)).Perm (states.map (history diag)) :=
  ⟨(third_distinct z).2, law⟩

/-- A single exchange that distinguishes column and diagonal pairings. -/
theorem one_test {F : Type} {T : Chart F} (z : ZeroCut T) :
    T.move (swap A C) (T.flag col) = T.flag col ∧
    T.move (swap A C) (T.flag diag) ≠ T.flag diag := by
  have d : Admissible diag := .inr (.inr rfl)
  have h : Carries (swap A C) diag row := by
    intro s t
    obtain ⟨u,v⟩ := s
    obtain ⟨i,j⟩ := t
    cases u <;> cases v <;> cases i <;> cases j <;> rfl
  rw [T.transport _ _ _ d (.inl rfl) (swap_involution A C) h]
  exact ⟨(exchanges T).2.2,(third_distinct z).1⟩

/-- Exhaust the four positions for the third partition as well. -/
theorem diagonal_table : ∀ s t : State,
    (diag s = diag t ∧ Carries (swap s t) diag diag) ∨
    (diag s ≠ diag t ∧ (Carries (swap s t) diag row ∨ Carries (swap s t) diag col)) := by
  intro s t
  unfold Carries
  simp only [all_states]
  obtain ⟨u,v⟩ := s
  obtain ⟨i,j⟩ := t
  cases u <;> cases v <;> cases i <;> cases j <;> decide

theorem diagonal_recovery {F : Type} {T : Chart F} (z : ZeroCut T) (s t : State) :
    diag s = diag t ↔ T.move (swap s t) (T.flag diag) = T.flag diag := by
  have hd : Admissible diag := .inr (.inr rfl)
  have tr := T.transport (swap s t) diag
  obtain ⟨d,e⟩ := third_distinct z
  rcases diagonal_table s t with ⟨h,k⟩|⟨h,k|k⟩
  · exact iff_of_true h (tr _ hd hd (swap_involution _ _) k)
  · rw [tr _ hd (.inl rfl) (swap_involution _ _) k]
    exact iff_of_false h d
  · rw [tr _ hd (.inr (.inl rfl)) (swap_involution _ _) k]
    exact iff_of_false h e

/-- Recover any balanced binary partition, irrespective of the names of
its classes.  The reference is applied to the canonical choice of names. -/
theorem balanced_recovery {F : Type} {T : Chart F} (z : ZeroCut T)
    (q : Reading) (bal : (fiber q false).length = 2) (s t : State) :
    q s = q t ↔ T.move (swap s t) (T.flag (normalized q)) = T.flag (normalized q) := by
  rw [← norm_equiv q]
  rcases classify q bal with h|h|h <;> rw [h]
  · exact (flag_recovery z s t).1
  · exact (flag_recovery z s t).2
  · exact diagonal_recovery z s t

end R2D.Addendum259.Records
