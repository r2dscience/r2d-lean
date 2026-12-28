/-
R²D • What does a question about the next completion distinguish?
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

/-!
An enclosing comparison selects an origin, a unit of return and tests
on passages. A test (B,t) asks whether B returns have been completed
after appending t more to the given passage. Neither the admissibility
of a continuation nor a physical duration is inferred from arithmetic.
-/
namespace R2D.Enclosing

variable {n m B t : Nat} {A : Nat → Prop} {E : Nat → Nat → Prop}

/-- Agreement on exactly the admitted threshold and extension pairs. -/
def Agree (E : Nat → Nat → Prop) (n m : Nat) : Prop :=
  ∀ B t, E B t → (B ≤ n+t ↔ B ≤ m+t)

/-- Every adjacent pair of counts has an admitted separating test. -/
def Covers (E : Nat → Nat → Prop) : Prop :=
  ∀ k, ∃ B t, E B t ∧ B = k+1+t

theorem agree_symm (h : Agree E n m) : Agree E m n :=
  fun b s ok => (h b s ok).symm

theorem separates (h : n < m) (g : m ≤ B) :
    n+(B-m) < B ∧ m+(B-m) = B := by omega

theorem adjacent_iff :
    ¬ Agree E n (n+1) ↔ ∃ b s, E b s ∧ b = n+1+s := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    apply h
    intro b s ok
    have diff : b ≠ n+1+s := fun k => bad ⟨b,s,ok,k⟩
    omega
  · rintro ⟨b,s,ok,k⟩ h
    have := h b s ok
    omega

theorem covers_separates (g : Covers E) (h : n < m) : ¬ Agree E n m := by
  obtain ⟨b,s,ok,k⟩ := g n
  intro a
  have := a b s ok
  omega

/-- Exact counting requires and suffices to cover every cut. The
    general criterion does not assume all continuations are possible. -/
theorem exact_iff_covers :
    (∀ i j, Agree E i j → i = j) ↔ Covers E := by
  constructor
  · intro h k
    apply adjacent_iff.mp
    intro e
    have := h k (k+1) e
    omega
  · intro g i j a
    by_cases h : i < j
    · exact False.elim (covers_separates g h a)
    · by_cases f : j < i
      · exact False.elim (covers_separates g f (agree_symm a))
      · omega

/-- A family of thresholds with unrestricted common extensions. -/
def Same (A : Nat → Prop) (n m : Nat) : Prop :=
  Agree (fun b _ => A b) n m

def Unbounded (A : Nat → Prop) : Prop := ∀ j, ∃ b, A b ∧ j ≤ b
def Largest (A : Nat → Prop) (B : Nat) : Prop := A B ∧ ∀ b, A b → b ≤ B

theorem covers_iff_unbounded :
    Covers (fun b _ => A b) ↔ Unbounded A := by
  constructor
  · intro h j
    obtain ⟨b,s,ok,k⟩ := h j
    exact ⟨b,ok,by omega⟩
  · intro h j
    obtain ⟨b,ok,g⟩ := h (j+1)
    exact ⟨b,b-(j+1),ok,by omega⟩

theorem exact_iff_unbounded :
    (∀ i j, Same A i j → i = j) ↔ Unbounded A :=
  exact_iff_covers.trans covers_iff_unbounded

theorem unbounded_iff_eq (h : Unbounded A) :
    Same A n m ↔ n = m := by
  exact ⟨exact_iff_unbounded.mpr h n m,fun e => by subst m; intro b s _; rfl⟩

theorem same_after_extension (h : Same A n m) (k : Nat) :
    Same A (n+k) (m+k) := by
  intro b s ok
  rw [Nat.add_assoc,Nat.add_assoc]
  exact h b (k+s) ok

theorem clamp_at (ok : A B) (h : Same A n m) :
    min n B = min m B := by
  have x := h B (B-m) ok
  have y := h B (B-n) ok
  omega

/-- Once the largest threshold has been reached, no further extension
    can recover distinctions already absorbed by this classification. -/
theorem largest_iff (g : Largest A B) :
    Same A n m ↔ min n B = min m B := by
  refine ⟨clamp_at g.1,?_⟩
  intro e b s ok
  have := g.2 b ok
  omega

theorem bounded_exact (ok : A B) (hn : n ≤ B) (hm : m ≤ B) :
    Same A n m ↔ n = m := by
  constructor
  · intro h
    have := clamp_at ok h
    omega
  · intro e
    subst m
    intro b s _
    rfl

variable {α : Type} {R : Nat → α}

/-- The stored label determines every admitted answer under every
    common extension. A physical read may distinguish still more. -/
def Sufficient (A : Nat → Prop) (R : Nat → α) : Prop :=
  ∀ i j, R i = R j → Same A i j

theorem sufficient_largest_iff (g : Largest A B) :
    Sufficient A R ↔ ∀ i j, R i = R j → min i B = min j B := by
  exact ⟨fun h i j e => (largest_iff g).mp (h i j e),
         fun h i j e => (largest_iff g).mpr (h i j e)⟩

theorem clamp_sufficient (g : Largest A B) :
    Sufficient A (fun i => min i B) :=
  (sufficient_largest_iff g).mpr (fun _ _ h => h)

theorem sufficient_unbounded_iff (h : Unbounded A) :
    Sufficient A R ↔ ∀ i j, R i = R j → i = j := by
  exact ⟨fun g i j e => (unbounded_iff_eq h).mp (g i j e),
         fun g i j e => (unbounded_iff_eq h).mpr (g i j e)⟩

/-- A contrast between one and two completed groups suffices even if
    the higher observer cannot distinguish zero groups from one. -/
theorem one_two_shift (lt : n < m) (cap : m ≤ B) :
    (n+(2*B-m))/B = 1 ∧ (m+(2*B-m))/B = 2 := by
  constructor
  · apply Nat.div_eq_of_lt_le <;> omega
  · apply Nat.div_eq_of_lt_le <;> omega

variable {L : Nat → Nat → α}

def GroupAgree (A : Nat → Prop) (L : Nat → Nat → α) (n m : Nat) : Prop :=
  ∀ b s, A b → 0 < b → L b ((n+s)/b) = L b ((m+s)/b)

theorem one_two_separates (ok : A B) (dist : L B 1 ≠ L B 2)
    (lt : n < m) (cap : m ≤ B) : ¬ GroupAgree A L n m := by
  intro h
  have e := h B (2*B-m) ok (by omega)
  obtain ⟨x,y⟩ := one_two_shift lt cap
  rw [x,y] at e
  exact dist e

theorem one_two_exact (ok : A B) (dist : L B 1 ≠ L B 2)
    (hn : n ≤ B) (hm : m ≤ B) : GroupAgree A L n m ↔ n = m := by
  constructor
  · intro h
    by_cases x : n < m
    · exact False.elim (one_two_separates ok dist x hm h)
    · by_cases y : m < n
      · have g : GroupAgree A L m n := fun b s z p => (h b s z p).symm
        exact False.elim (one_two_separates ok dist y hn g)
      · omega
  · intro e
    subst m
    intro b s _ _
    rfl

theorem one_two_unbounded (g : Unbounded A)
    (dist : ∀ b, A b → 0 < b → L b 1 ≠ L b 2) :
    GroupAgree A L n m ↔ n = m := by
  obtain ⟨b,ok,cap⟩ := g (n+m+1)
  exact one_two_exact ok (dist b ok (by omega)) (by omega) (by omega)

end R2D.Enclosing
