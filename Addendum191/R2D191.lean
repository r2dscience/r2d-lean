import Std

namespace R2D191

/- Exact reconstruction on the reachable record domain; no physical premise. -/
def Reachable {E R : Type} (read : E → R) := {r : R // ∃ e, read e = r}

def record {E R : Type} (read : E → R) (e : E) : Reachable read := ⟨read e, ⟨e, rfl⟩⟩

theorem reconstruction_iff {E R C : Type} (read : E → R) (compat : E → C) :
    (∃ f : Reachable read → C, ∀ e, f (record read e) = compat e) ↔
    (∀ e₁ e₂, read e₁ = read e₂ → compat e₁ = compat e₂) := by
  constructor
  · rintro ⟨f, hf⟩ e₁ e₂ h
    have hr : record read e₁ = record read e₂ := Subtype.ext h
    rw [← hf e₁, ← hf e₂, hr]
  · intro h
    classical
    let f : Reachable read → C := fun r => compat (Classical.choose r.property)
    refine ⟨f, ?_⟩
    intro e
    exact h _ e (Classical.choose_spec (record read e).property)

theorem collision_no_reconstruction {E R C : Type} (read : E → R) (compat : E → C)
    (e₁ e₂ : E) (hread : read e₁ = read e₂) (hcompat : compat e₁ ≠ compat e₂) :
    ¬ ∃ f : Reachable read → C, ∀ e, f (record read e) = compat e := by
  intro h
  exact hcompat ((reconstruction_iff read compat).mp h e₁ e₂ hread)

theorem postprocess_preserves_collision {E R S : Type} (read : E → R) (f : R → S)
    {e₁ e₂ : E} (h : read e₁ = read e₂) : f (read e₁) = f (read e₂) := congrArg f h

/- An adaptive protocol state includes its full retained transcript and query.
   When the environments give identical updates on shared reachable states,
   further interrogation cannot distinguish them. -/
def run {S : Type} (step : S → S) (s : S) : Nat → S
  | 0 => s
  | n + 1 => step (run step s n)

theorem adaptive_equal_runs {S : Type} (stepA stepB : S → S) (sA sB : S)
    (h₀ : sA = sB) (hstep : ∀ n, stepA (run stepA sA n) = stepB (run stepA sA n)) :
    ∀ n, run stepA sA n = run stepB sB n := by
  intro n
  induction n with
  | zero => exact h₀
  | succ n ih =>
    change stepA (run stepA sA n) = stepB (run stepB sB n)
    rw [← ih]
    exact hstep n

/- Cubes and partial assignments, with the count boundary fixed before enumeration. -/
inductive Word : Nat → Type where
  | nil : Word 0
  | cons {n : Nat} : Bool → Word n → Word (n+1)
  deriving DecidableEq, Repr

inductive Pattern : Nat → Type where
  | nil : Pattern 0
  | cons {n : Nat} : Option Bool → Pattern n → Pattern (n+1)
  deriving Repr

def parity : Word n → Bool
  | .nil => false
  | .cons b w => b.xor (parity w)

def zeroWord : (n : Nat) → Word n
  | 0 => .nil
  | n+1 => .cons false (zeroWord n)

def phaseClass (b : Bool) (w : Word n) : Bool := !(b.xor (parity w))

-- Balanced means exactly one endpoint on every coordinate edge is admitted.
-- At a new coordinate: opposite membership between slices, and balance in
-- both lower-dimensional slices. No parity premise is imposed.
def Balanced : (n : Nat) → (Word n → Bool) → Prop
  | 0, _ => True
  | n+1, f => (∀ w : Word n, f (.cons true w) = !f (.cons false w)) ∧
      Balanced n (fun w => f (.cons false w)) ∧
      Balanced n (fun w => f (.cons true w))

-- Oriented cube edges: a single zero-to-one coordinate change.
inductive Edge : {n : Nat} → Word n → Word n → Prop where
  | head (w : Word n) : Edge (.cons false w) (.cons true w)
  | tail (b : Bool) {w v : Word n} : Edge w v → Edge (.cons b w) (.cons b v)

theorem balanced_iff_edges (n : Nat) (f : Word n → Bool) :
    Balanced n f ↔ ∀ w v, Edge w v → f v = !f w := by
  induction n with
  | zero =>
    constructor
    · intro _ w v h; cases h
    · intro _; trivial
  | succ n ih =>
    constructor
    · intro h w v e
      cases e with
      | head w => exact h.1 w
      | tail b e =>
        cases b
        · exact (ih _).mp h.2.1 _ _ e
        · exact (ih _).mp h.2.2 _ _ e
    · intro h
      refine ⟨?_, (ih _).mpr ?_, (ih _).mpr ?_⟩
      · intro w; exact h _ _ (.head w)
      · intro w v e; exact h _ _ (.tail false e)
      · intro w v e; exact h _ _ (.tail true e)

theorem phaseClass_iff (b : Bool) (w : Word n) :
    phaseClass b w = true ↔ parity w = b := by
  cases b <;> cases hp : parity w <;> simp [phaseClass, hp]

theorem zero_parity (n : Nat) : parity (zeroWord n) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zeroWord, parity, ih]

theorem balanced_classification (n : Nat) (f : Word n → Bool) (h : Balanced n f) :
    ∀ w, f w = (f (zeroWord n)).xor (parity w) := by
  induction n with
  | zero => intro w; cases w; simp [zeroWord, parity]
  | succ n ih =>
    intro w
    cases w with
    | cons b w =>
      have hh := h.1 w
      have hf := ih (fun w => f (.cons false w)) h.2.1 w
      cases b <;> simp [zeroWord, parity, hf, hh]

theorem phaseClass_balanced (n : Nat) (b : Bool) : Balanced n (phaseClass b) := by
  induction n generalizing b with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro w; cases b <;> cases hp : parity w <;> simp [phaseClass, parity, hp]
    · change Balanced n (fun w => !(b.xor (false.xor (parity w))))
      simpa [phaseClass] using ih b
    · have hb : (fun w : Word n => phaseClass b (.cons true w)) = phaseClass (!b) := by
        funext w; cases b <;> cases hp : parity w <;> simp [phaseClass, parity, hp]
      rw [hb]
      exact ih (!b)

theorem exactly_two_classes (n : Nat) (f : Word n → Bool) :
    Balanced n f ↔ f = phaseClass false ∨ f = phaseClass true := by
  constructor
  · intro h
    cases hz : f (zeroWord n) with
    | false =>
      right; funext w
      rw [balanced_classification n f h w, hz]
      cases hp : parity w <;> simp [phaseClass, parity, hp]
    | true =>
      left; funext w
      rw [balanced_classification n f h w, hz]
      cases hp : parity w <;> simp [phaseClass, parity, hp]
  · rintro (rfl | rfl) <;> apply phaseClass_balanced

theorem phases_distinct (n : Nat) : (phaseClass false : Word n → Bool) ≠ phaseClass true := by
  intro h
  have hh := congrFun h (zeroWord n)
  simp [phaseClass, zero_parity] at hh

theorem phases_complementary (w : Word n) : phaseClass false w = !phaseClass true w := by
  cases hp : parity w <;> simp [phaseClass, parity, hp]

-- Partial reads distinguish named coordinates and can forget any of them.
def holes : Pattern n → Nat
  | .nil => 0
  | .cons none p => holes p + 1
  | .cons (some _) p => holes p

def allHoles : (n : Nat) → Pattern n
  | 0 => .nil
  | n+1 => .cons none (allHoles n)

def completions : (p : Pattern n) → Bool → List (Word n)
  | .nil, b => if b then [] else [.nil]
  | .cons (some v) p, b => (completions p (v.xor b)).map (Word.cons v)
  | .cons none p, b => (completions p b).map (Word.cons false) ++
                         (completions p (!b)).map (Word.cons true)

def agrees : Pattern n → Word n → Prop
  | .nil, .nil => True
  | .cons none p, .cons _ w => agrees p w
  | .cons (some v) p, .cons b w => v = b ∧ agrees p w

theorem membership_completions (p : Pattern n) (b : Bool) (w : Word n) :
    w ∈ completions p b ↔ agrees p w ∧ parity w = b := by
  induction p generalizing b with
  | nil => cases w; cases b <;> simp [completions, agrees, parity]
  | cons v p ih =>
    cases w with
    | cons a w =>
      cases v with
      | none =>
        cases a <;> cases b <;> simp [completions, agrees, parity, ih, Bool.not_eq_true, Bool.not_eq_false]
      | some v =>
        cases a <;> cases b <;> cases v <;> simp [completions, agrees, parity, ih, Bool.not_eq_true, Bool.not_eq_false]

-- Each admissible completion is enumerated once, not just counted with
-- duplication. The two first-bit slices are disjoint.
theorem cons_map_nodup {l : List (Word n)} (b : Bool) (h : l.Nodup) :
    (l.map (Word.cons b)).Nodup := by
  change List.Pairwise (· ≠ ·) (l.map (Word.cons b))
  rw [List.pairwise_map]
  have hh : List.Pairwise (· ≠ ·) l := h
  clear h
  induction hh with
  | nil => exact .nil
  | cons hhead _ ih =>
    apply List.Pairwise.cons
    · intro a ha he
      exact hhead a ha (Word.cons.inj he).2
    · exact ih

theorem completions_nodup (p : Pattern n) (b : Bool) : (completions p b).Nodup := by
  induction p generalizing b with
  | nil => cases b <;> simp [completions]
  | cons v p ih =>
    cases v with
    | some v => exact cons_map_nodup v (ih (v.xor b))
    | none =>
      change List.Pairwise (· ≠ ·) ((completions p b).map (Word.cons false) ++
        (completions p (!b)).map (Word.cons true))
      rw [List.pairwise_append]
      refine ⟨cons_map_nodup false (ih b), cons_map_nodup true (ih (!b)), ?_⟩
      intro x hx y hy
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨a', _, rfl⟩ := List.mem_map.mp hy
      intro he
      cases he

def multiplicity (p : Pattern n) (b : Bool) : Nat := (completions p b).length

theorem total_multiplicity (p : Pattern n) : multiplicity p false + multiplicity p true = 2 ^ holes p := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    cases v with
    | none =>
      simp [multiplicity, completions, holes, Nat.pow_succ] at *
      omega
    | some v =>
      cases v <;> simp [multiplicity, completions, holes] at * <;> omega

theorem proper_read_equal (p : Pattern n) (h : 0 < holes p) :
    multiplicity p false = multiplicity p true := by
  induction p with
  | nil => simp [holes] at h
  | cons v p ih =>
    cases v with
    | none => simp [multiplicity, completions, Nat.add_comm]
    | some v =>
      have hh := ih (by simpa [holes] using h)
      cases v <;> simp [multiplicity, completions] at * <;> omega

theorem proper_read_count (p : Pattern n) (h : 0 < holes p) (b : Bool) :
    multiplicity p b = 2 ^ (holes p - 1) := by
  have ht := total_multiplicity p
  have he := proper_read_equal p h
  have hh : holes p = (holes p - 1) + 1 := by omega
  rw [hh, Nat.pow_succ] at ht
  cases b <;> omega

theorem all_holes_count (n : Nat) : holes (allHoles n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [allHoles, holes, ih]

theorem eight_classes_count (b : Bool) : multiplicity (allHoles 8) b = 128 := by
  rw [proper_read_count _ (by decide), all_holes_count]

-- One remaining coordinate has exactly one completion in each phase.
theorem one_hole_count (p : Pattern n) (hp : holes p = 1) (b : Bool) : multiplicity p b = 1 := by
  rw [proper_read_count p (by omega), hp]

-- A fixed tail is a seven-switch read (or any n-switch read), and b selects
-- the compatible value of the missing first switch.
def required (phase : Bool) (w : Word n) : Bool := phase.xor (parity w)

theorem completion_iff (phase a : Bool) (w : Word n) :
    parity (.cons a w) = phase ↔ a = required phase w := by
  cases phase <;> cases a <;> cases hp : parity w <;> simp [parity, required, hp]

theorem opposite_continuations (w : Word n) : required false w = !required true w := by
  cases hp : parity w <;> simp [phaseClass, parity, hp, required]

theorem no_common_continuation (w : Word n) : ¬ ∃ a, parity (.cons a w) = false ∧ parity (.cons a w) = true := by
  rintro ⟨a, h₁, h₂⟩
  rw [h₁] at h₂
  contradiction

theorem no_internal_selector (n : Nat) : ¬ ∃ f : Word n → Bool, ∀ w b, parity (.cons (f w) w) = b := by
  rintro ⟨f, h⟩
  exact no_common_continuation (zeroWord n) ⟨f (zeroWord n), h _ false, h _ true⟩

def profile (n : Nat) (b : Bool) := fun p : {p : Pattern n // 0 < holes p} => multiplicity p.val b

theorem same_complete_proper_profile (n : Nat) : profile n false = profile n true := by
  funext p
  exact proper_read_equal p.val p.property

-- Complete proper-read count profile cannot recover which joint class holds.
theorem profile_no_reconstruction (n : Nat) :
    ¬ ∃ f : Reachable (profile n) → (Word n → Bool), ∀ b, f (record (profile n) b) = phaseClass b :=
  collision_no_reconstruction (profile n) (phaseClass (n := n)) false true
    (same_complete_proper_profile n) (phases_distinct n)

-- Product count of independent fresh episodes along a fixed transcript.
-- The transcript itself may have been chosen adaptively: any legal transcript
-- has this count provided each episode records a proper partial pattern.
def transcriptCount (n : Nat) (b : Bool)
    (ts : List {p : Pattern n // 0 < holes p}) : Nat :=
  (ts.map (profile n b)).foldr (· * ·) 1

theorem all_transcript_counts_equal (n : Nat)
    (ts : List {p : Pattern n // 0 < holes p}) :
    transcriptCount n false ts = transcriptCount n true ts := by
  unfold transcriptCount
  rw [same_complete_proper_profile n]

-- The sign of the conditional continuation imbalance, without probabilities.
def direction (phase : Bool) (w : Word n) : Int :=
  (if required phase w then 1 else 0) - (if required phase w then 0 else 1)

def continuationCount (phase a : Bool) (w : Word n) : Nat :=
  if parity (.cons a w) = phase then 1 else 0

theorem direction_from_counts (phase : Bool) (w : Word n) :
    direction phase w =
      (continuationCount phase true w : Int) - (continuationCount phase false w : Int) := by
  cases phase <;> cases hp : parity w <;>
    simp [direction, continuationCount, required, parity, hp]

theorem unit_continuation_count (phase : Bool) (w : Word n) :
    continuationCount phase false w + continuationCount phase true w = 1 := by
  cases phase <;> cases hp : parity w <;> simp [continuationCount, parity, hp]

theorem direction_reversal (w : Word n) : direction false w = -direction true w := by
  cases hp : parity w <;> simp [direction, required, hp]

theorem direction_nonzero (phase : Bool) (w : Word n) : direction phase w ≠ 0 := by
  cases phase <;> cases hp : parity w <;> simp [direction, required, hp]

-- One additional comparison of the zero word suffices.
theorem extra_comparison_selects (n : Nat) (b₁ b₂ : Bool)
    (h : phaseClass b₁ (zeroWord n) = phaseClass b₂ (zeroWord n)) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp [phaseClass, zero_parity] at h ⊢

end R2D191
