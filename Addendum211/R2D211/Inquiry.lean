import Std

namespace R2D211

/-!
  What can the permitted inquiries settle?

  E is a class of complete candidates, Q is a class of permitted inquiries,
  and Y contains their replies. Each inquiry may itself be an entire trial.
  Using several inquiries together presupposes that the trial can be reset
  on the same candidate, or that all queries can be answered compatibly.
  A binary property and the physical meaning of each trial are supplied
  independently of the criterion being tested.

  The decoding functions below express exact identification on the chosen
  class. They need not be efficiently computable.
-/

namespace Inquiry

variable {E Q Y Z : Type}

/-- A positive or negative verdict is correct on every admitted candidate. -/
def Identifies (r : E → Z) (p : E → Bool) : Prop :=
  ∃ d : Z → Bool, ∀ x, d (r x) = p x

/-- The complete record of x is shared by a candidate of the other kind. -/
def AmbiguousAt (r : E → Z) (p : E → Bool) (x : E) : Prop :=
  ∃ y, r x = r y ∧ p x ≠ p y

theorem identifies_iff (r : E → Z) (p : E → Bool) :
    Identifies r p ↔ ∀ x, ¬ AmbiguousAt r p x := by
  constructor
  · rintro ⟨d, hd⟩ x ⟨y, eq, ne⟩
    exact ne ((hd x).symm.trans ((congrArg d eq).trans (hd y)))
  · intro h
    classical
    let d : Z → Bool := fun z => decide (∃ y, z = r y ∧ p y = true)
    refine ⟨d, fun x => ?_⟩
    cases hx : p x with
    | false =>
      have hf : ¬ ∃ y, r x = r y ∧ p y = true := by
        rintro ⟨y, he, hy⟩
        exact h x ⟨y, he, by simp [hx, hy]⟩
      simp [d, hf]
    | true =>
      have ht : ∃ y, r x = r y ∧ p y = true := ⟨x, rfl, hx⟩
      simp [d, ht]

/-- Failure of a single universal decoder needs just one ambiguous record. -/
theorem failure_iff_some (r : E → Z) (p : E → Bool) :
    ¬ Identifies r p ↔ ∃ x, AmbiguousAt r p x := by
  classical
  simp [identifies_iff]

/-- Local certainty means a uniform label on one fiber. -/
theorem settled_at_iff (r : E → Z) (p : E → Bool) (x : E) :
    ¬ AmbiguousAt r p x ↔ ∀ y, r x = r y → p x = p y := by
  simp [AmbiguousAt]

/-- Every reachable record is inconclusive exactly when each record has
    both a positive and a negative realization. The empty class is vacuous. -/
theorem every_record_iff (r : E → Z) (p : E → Bool) :
    (∀ x, AmbiguousAt r p x) ↔
      ∀ z, (∃ x, r x = z) → ∀ b : Bool, ∃ y, r y = z ∧ p y = b := by
  constructor
  · rintro all z ⟨x, hx⟩ b
    obtain ⟨y, he, hn⟩ := all x
    by_cases hp : p x = b
    · exact ⟨x, hx, hp⟩
    · refine ⟨y, he.symm.trans hx, ?_⟩
      cases h₁ : p x <;> cases h₂ : p y <;> cases b <;> simp_all
  · intro both x
    obtain ⟨y, he, hy⟩ := both (r x) ⟨x, rfl⟩ (!(p x))
    exact ⟨y, he.symm, by rw [hy]; cases p x <;> decide⟩

def PairwiseSeparates (f : E → Q → Y) (p : E → Bool) : Prop :=
  ∀ x y, p x ≠ p y → ∃ q, f x q ≠ f y q

theorem full_profile_iff (f : E → Q → Y) (p : E → Bool) :
    Identifies f p ↔ PairwiseSeparates f p := by
  rw [identifies_iff]
  constructor
  · intro h x y ne
    apply Classical.byContradiction
    intro no
    have eq : f x = f y := by
      funext q
      exact Classical.byContradiction (fun bad => no ⟨q, bad⟩)
    exact h x ⟨y, eq, ne⟩
  · rintro h x ⟨y, eq, ne⟩
    obtain ⟨q, bad⟩ := h x y ne
    exact bad (congrFun eq q)

/-- A tree terminates on every path. With infinitely many possible replies,
    no uniform depth bound is required by this definition. -/
inductive Plan (Q Y : Type) : Type where
  | done
  | ask (q : Q) (next : Y → Plan Q Y)

def run (reply : Q → Y) : Plan Q Y → List (Q × Y)
  | .done => []
  | .ask q k => (q, reply q) :: run reply (k (reply q))

def fixed : List Q → Plan Q Y
  | [] => .done
  | q :: qs => .ask q (fun _ => fixed qs)

theorem fixed_record (reply : Q → Y) (qs : List Q) :
    (run reply (fixed qs)).map Prod.snd = qs.map reply := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [run, fixed, ih]

/-- Agreement only along the realized path suffices for equality of logs. -/
theorem agree_along_path (a b : Q → Y) (t : Plan Q Y)
    (h : ∀ q ∈ (run a t).map Prod.fst, a q = b q) :
    run a t = run b t := by
  induction t with
  | done => rfl
  | ask q k ih =>
    have same : a q = b q := h q (by simp [run])
    have rest := ih (a q) (fun z hz => h z (by simp [run, hz]))
    simp only [run, ← same, rest]

theorem adaptive_iff_profile (a b : Q → Y) :
    (∀ t : Plan Q Y, run a t = run b t) ↔ a = b := by
  constructor
  · intro h
    funext q
    have eq := h (.ask q (fun _ => .done))
    simpa [run] using eq
  · intro h t
    rw [h]

theorem adaptive_iff_fixed (a b : Q → Y) :
    (∀ t : Plan Q Y, run a t = run b t) ↔ ∀ qs : List Q, qs.map a = qs.map b := by
  rw [adaptive_iff_profile]
  constructor
  · intro eq qs
    rw [eq]
  · intro h
    funext q
    simpa using h [q]

/-- One witness test for each relevant pair can be collected without
    presupposing a decidable procedure for the property. -/
theorem finite_witnesses {f : E → Q → Y} {p : E → Bool} (h : PairwiseSeparates f p)
    (xs ys : List E) :
    ∃ qs : List Q, ∀ x ∈ xs, ∀ y ∈ ys, p x ≠ p y → ∃ q ∈ qs, f x q ≠ f y q := by
  have one (x : E) (ls : List E) :
      ∃ qs : List Q, ∀ y ∈ ls, p x ≠ p y → ∃ q ∈ qs, f x q ≠ f y q := by
    induction ls with
    | nil => exact ⟨[], by simp⟩
    | cons y ls ih =>
      obtain ⟨qs, ok⟩ := ih
      by_cases eq : p x = p y
      · refine ⟨qs, fun z hz ne => ?_⟩
        rcases List.mem_cons.mp hz with rfl | mem
        · exact False.elim (ne eq)
        · exact ok z mem ne
      · obtain ⟨q, diff⟩ := h x y eq
        refine ⟨q :: qs, fun z hz ne => ?_⟩
        rcases List.mem_cons.mp hz with rfl | mem
        · exact ⟨q, by simp, diff⟩
        · obtain ⟨t, ht, hd⟩ := ok z mem ne
          exact ⟨t, List.mem_cons_of_mem q ht, hd⟩
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons x xs ih =>
    obtain ⟨left, hl⟩ := one x ys
    obtain ⟨right, hr⟩ := ih
    refine ⟨left ++ right, fun z hz y hy ne => ?_⟩
    rcases List.mem_cons.mp hz with rfl | mem
    · obtain ⟨t, ht, hd⟩ := hl y hy ne
      exact ⟨t, List.mem_append.mpr (.inl ht), hd⟩
    · obtain ⟨t, ht, hd⟩ := hr z mem y hy ne
      exact ⟨t, List.mem_append.mpr (.inr ht), hd⟩

theorem equal_maps_agree (a b : Q → Y) (qs : List Q) (h : qs.map a = qs.map b) :
    ∀ q ∈ qs, a q = b q := by
  induction qs with
  | nil => simp
  | cons u us ih =>
    have parts := List.cons.inj h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact parts.1
    · exact ih parts.2 q hq

/-- If the listed candidates exhaust the class, a single finite battery
    of compatible trials suffices exactly when the full profile suffices. -/
theorem finite_list_iff (f : E → Q → Y) (p : E → Bool)
    (xs : List E) (covers : ∀ x, x ∈ xs) :
    (∃ qs : List Q, Identifies (fun x => qs.map (f x)) p) ↔ Identifies f p := by
  constructor
  · rintro ⟨qs, d, hd⟩
    exact ⟨fun g => d (qs.map g), hd⟩
  · intro complete
    obtain ⟨qs, ok⟩ := finite_witnesses ((full_profile_iff f p).mp complete) xs xs
    refine ⟨qs, (identifies_iff _ _).mpr ?_⟩
    rintro x ⟨y, eq, ne⟩
    obtain ⟨q, hq, diff⟩ := ok x (covers x) y (covers y) ne
    exact diff (equal_maps_agree _ _ qs eq q hq)

/-- On a finite class with reset, adaptation cannot turn a negative
    global identifiability result into a positive one. -/
theorem finite_plan_iff (f : E → Q → Y) (p : E → Bool)
    (xs : List E) (covers : ∀ x, x ∈ xs) :
    (∃ t, Identifies (fun x => run (f x) t) p) ↔ Identifies f p := by
  constructor
  · rintro ⟨t, d, hd⟩
    exact ⟨fun g => d (run g t), hd⟩
  · intro complete
    obtain ⟨qs, d, hd⟩ := (finite_list_iff f p xs covers).mpr complete
    refine ⟨fixed qs, fun log => d (log.map Prod.snd), ?_⟩
    intro x
    change d ((run (f x) (fixed qs)).map Prod.snd) = p x
    rw [fixed_record]
    exact hd x


/-! A null case and an unbounded family of possible triggers.
    Tests here are defined by exact natural-number equality. -/
namespace Trigger

def response : Option Nat → Nat → Bool
  | none, _ => false
  | some n, q => decide (n = q)

def active : Option Nat → Bool
  | none => false
  | some _ => true

theorem every_opposite_pair : PairwiseSeparates response active := by
  intro x y ne
  cases x with
  | none =>
    cases y with
    | none => exact False.elim (ne rfl)
    | some n => exact ⟨n, by simp [response]⟩
  | some m =>
    cases y with
    | none => exact ⟨m, by simp [response]⟩
    | some _ => exact False.elim (ne rfl)

theorem all_tests_settle : Identifies response active :=
  (full_profile_iff _ _).mpr every_opposite_pair

theorem finite_bound (qs : List Nat) : ∃ n : Nat, ∀ q ∈ qs, q < n := by
  induction qs with
  | nil => exact ⟨0, by simp⟩
  | cons u us ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + u + 1, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · omega
    · have := hn q hq
      omega

theorem null_has_mimic (t : Plan Nat Bool) :
    ∃ n, run (response none) t = run (response (some n)) t := by
  obtain ⟨n, hn⟩ := finite_bound ((run (response none) t).map Prod.fst)
  refine ⟨n, agree_along_path _ _ t ?_⟩
  intro q hq
  have hne : n ≠ q := Nat.ne_of_gt (hn q hq)
  simp [response, hne]

theorem no_terminating_plan (t : Plan Nat Bool) :
    ¬ Identifies (fun e => run (response e) t) active := by
  obtain ⟨n, eq⟩ := null_has_mimic t
  exact (failure_iff_some _ _).mpr ⟨none, some n, eq, by simp [active]⟩

theorem positive_settled (n : Nat) :
    ¬ AmbiguousAt (fun e => response e n) active (some n) := by
  rw [settled_at_iff]
  intro y eq
  cases y with
  | none => simp [response] at eq
  | some _ => rfl

end Trigger

end Inquiry

namespace Inquiry
variable {E Z Q Y : Type}

/-- Here a replacement chooses another admitted organization. It need
not be a physical operation by the observer, a bijection, or a symmetry. -/
theorem replacement_iff (r : E → Z) (p : E → Bool) :
    (∀ e, AmbiguousAt r p e) ↔
    ∃ change : E → E, ∀ e, r (change e) = r e ∧ p (change e) = !(p e) := by
  constructor
  · intro h
    have other := (every_record_iff r p).mp h
    have choose : ∀ e, ∃ t, r t = r e ∧ p t = !(p e) :=
      fun e => other (r e) ⟨e,rfl⟩ (!(p e))
    exact ⟨fun e => Classical.choose (choose e), fun e => Classical.choose_spec (choose e)⟩
  · rintro ⟨change,h⟩ e
    exact ⟨change e,(h e).1.symm, by rw [(h e).2]; cases p e <;> decide⟩

/-- An opposite label is incompatible with preserving the complete
comparison that defines that label, even when all reports are preserved. -/
theorem must_change_key (k : E → Z) (p : E → Bool)
    (valid : ∀ x y, k x = k y → p x = p y)
    (t : E → E) (flip : ∀ x, p (t x) = !(p x)) (x : E) : k (t x) ≠ k x := by
  intro eq
  have e := valid (t x) x eq
  rw [flip] at e
  cases h : p x <;> simp [h] at e

/-- Protocols may be mutually exclusive. Each can be an entire inquiry
including interventions and all of its observed results. -/
theorem no_guarantee_iff (f : Q → E → Y) (p : E → Bool) :
    (¬ ∃ q, Identifies (f q) p) ↔
    ∀ q, ∃ x y, f q x = f q y ∧ p x ≠ p y := by
  simp only [not_exists, failure_iff_some, AmbiguousAt]

/-- Reinterpreting a settled record can make a previously settled target
ambiguous, but cannot settle an ambiguous one. -/
theorem postprocess (r : E → Z) (p : E → Bool) (g : Z → Y) (e : E)
    (h : AmbiguousAt r p e) : AmbiguousAt (g ∘ r) p e := by
  obtain ⟨t,same,diff⟩ := h
  exact ⟨t,congrArg g same,diff⟩
end Inquiry

end R2D211
