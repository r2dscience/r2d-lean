import R2D.Muscle

/-! The two extensions of the central table in §262.6. Only the muscle
labels on the two added samples differ. The observation windows have the
same length. No choice of kinetic rates enters this construction. -/

namespace R2D.Addendum262

/-- Place one sample on either side of the record of n complete returns. -/
def window (edge : Sample) (n : Nat) : List Sample :=
  edge :: start :: (cycles n ++ [edge])

theorem window_samples (edge : Sample) (n : Nat) :
    (window edge n).length = 2 * n + 3 := by
  have h := cycle_samples n
  simp only [window, List.length_cons, List.length_append, List.length_nil] at h ⊢
  omega

/-- Both new samples show contraction. Repetition changes neither count. -/
theorem constant_edges (n : Nat) :
    transitions Sample.head (window start n) = 2 * n ∧
    transitions Sample.muscle (window start n) = 0 := by
  unfold window
  simp only [transitions, repeat_observation _ start start _ rfl, changes_append_one,
    cycle_return, (cycle_counts n).1, (cycle_counts n).2, step, if_true, Nat.add_zero]
  exact ⟨True.intro, True.intro⟩

/-- Even the two new head observations are identical in the two records. -/
theorem identical_head_records (n : Nat) :
    (window start n).map Sample.head = (window rest n).map Sample.head := by
  simp only [window, List.map_cons, List.map_append]
  rfl

/-- The same head column can accompany muscle counts of zero and two. -/
theorem different_muscle_counts (n : Nat) :
    transitions Sample.muscle (window start n) ≠
    transitions Sample.muscle (window rest n) := by
  rw [(constant_edges n).2]
  intro h
  exact (by decide : 0 ≠ 2) (h.trans (flanked_counts n).2)

/-- A deterministic rule for the head column fails on any domain that
includes both records of the comparison, for any given number of returns. -/
theorem two_windows_obstruction (admissible : List Sample → Prop) (n : Nat)
    (always : admissible (window start n)) (enterLeave : admissible (window rest n)) :
    ¬ ∃ rule : List Head → Nat, ∀ xs, admissible xs →
        rule (xs.map Sample.head) = transitions Sample.muscle xs :=
  no_head_only_rule admissible always enterLeave
    (identical_head_records n) (different_muscle_counts n)

end R2D.Addendum262
