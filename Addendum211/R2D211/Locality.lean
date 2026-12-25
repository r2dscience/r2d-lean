import Std

namespace R2D211

/-!
Two comparisons of retained use.

The enclosing trial relation supplies two retained marks x,y, a present
condition u and a currently supplied cue v. A controller produces a binary
prediction and implements its complement as the local action. The trial
table contains no stipulation about sentience, organisms, specific devices,
or the physical feasibility of isolated interventions.

First comparison: at each fixed u the trial domain contains all eight
assignments of x,y,v once. Read any pair from x,y,prediction, without v.
Second comparison: permit only v = x xor y, and expose all four input marks,
the prediction and the action. The response maps are kept fixed between
comparisons. Expanding the trial domain can separate them.
-/

namespace Locality

inductive Mode where
  | playback
  | cue
  deriving DecidableEq, Repr

structure Trial where
  x : Bool
  y : Bool
  u : Bool
  v : Bool
  deriving DecidableEq, Repr

def forecast (m : Mode) (s : Trial) : Bool :=
  match m with
  | .playback => (s.x ^^ s.y) ^^ s.u
  | .cue => s.v ^^ s.u

def action (m : Mode) (s : Trial) : Bool :=
  !(forecast m s)

def response (m : Mode) (s : Trial) : Bool × Bool :=
  (forecast m s, action m s)

def flipX (s : Trial) : Trial := { s with x := !s.x }
def flipY (s : Trial) : Trial := { s with y := !s.y }

/-- Conditional on permission to perform the matched substitution. -/
def dependsOnRecord (m : Mode) : Prop :=
  ∃ s t : Trial, s.u = t.u ∧ s.v = t.v ∧
    forecast m s ≠ forecast m t ∧ action m s ≠ action m t

theorem both_marks_operative (s : Trial) :
    forecast .playback (flipX s) ≠ forecast .playback s ∧
    action .playback (flipX s) ≠ action .playback s ∧
    forecast .playback (flipY s) ≠ forecast .playback s ∧
    action .playback (flipY s) ≠ action .playback s := by
  rcases s with ⟨x,y,u,v⟩
  cases x <;> cases y <;> cases u <;> cases v <;> decide

theorem playback_uses_record : dependsOnRecord .playback := by
  let s : Trial := ⟨false,false,false,false⟩
  exact ⟨flipX s, s, rfl, rfl, (both_marks_operative s).1,
    (both_marks_operative s).2.1⟩

theorem cue_invariant (s t : Trial) (hu : s.u = t.u) (hv : s.v = t.v) :
    response .cue s = response .cue t := by
  simp only [response, action, forecast, hu, hv]

theorem cue_ignores_record : ¬ dependsOnRecord .cue := by
  rintro ⟨s,t,hu,hv,diff,_⟩
  exact diff (congrArg Prod.fst (cue_invariant s t hu hv))

/- Comparison 1. This is an enumeration of the native domain.
It is not a set of samples from an unknown distribution. -/

def bits : List Bool := [false, true]

def domain (u : Bool) : List Trial :=
  bits.flatMap fun x =>
    bits.flatMap fun y =>
      bits.map (fun v => ⟨x,y,u,v⟩)

theorem domain_exact (u : Bool) (s : Trial) :
    s ∈ domain u ↔ s.u = u := by
  rcases s with ⟨x,y,w,v⟩
  cases x <;> cases y <;> cases w <;> cases v <;> cases u <;> decide

theorem domain_once (u : Bool) :
    (domain u).length = 8 ∧ (domain u).Nodup := by
  cases u <;> decide

inductive PairProbe where
  | xy
  | xp
  | yp
  deriving DecidableEq, Repr

def pairRead (q : PairProbe) (m : Mode) (s : Trial) : Bool × Bool :=
  match q with
  | .xy => (s.x,s.y)
  | .xp => (s.x,forecast m s)
  | .yp => (s.y,forecast m s)

def pairCount (q : PairProbe) (m : Mode) (u a b : Bool) : Nat :=
  ((domain u).map (pairRead q m)).count (a,b)

theorem all_pair_counts (q : PairProbe) (m : Mode) (u a b : Bool) :
    pairCount q m u a b = 2 := by
  cases q <;> cases m <;> cases u <;> cases a <;> cases b <;> decide

def jointCount (m : Mode) (u a b p : Bool) : Nat :=
  ((domain u).map (fun s => (s.x,s.y,forecast m s))).count (a,b,p)

theorem joint_playback (u a b p : Bool) :
    jointCount .playback u a b p =
      if p = ((a ^^ b) ^^ u) then 2 else 0 := by
  cases u <;> cases a <;> cases b <;> cases p <;> decide

theorem joint_cue (u a b p : Bool) :
    jointCount .cue u a b p = 1 := by
  cases u <;> cases a <;> cases b <;> cases p <;> decide

theorem every_joint_count_differs (u a b p : Bool) :
    jointCount .playback u a b p ≠ jointCount .cue u a b p := by
  rw [joint_playback, joint_cue]
  split <;> decide

/-- In the same eight-case domain, count matching predictions and records. -/
def agreements (m : Mode) (u : Bool) : Nat :=
  ((domain u).filter (fun s => forecast m s == ((s.x ^^ s.y) ^^ s.u))).length

theorem agreement_counts (u : Bool) :
    agreements .playback u = 8 ∧ agreements .cue u = 4 := by
  cases u <;> decide

/- Comparison 2. The current cue and the retained parity coincide. -/
def coupled (s : Trial) : Prop := s.v = (s.x ^^ s.y)

theorem responses_agree_iff (s : Trial) :
    response .playback s = response .cue s ↔ coupled s := by
  rcases s with ⟨x,y,u,v⟩
  cases x <;> cases y <;> cases u <;> cases v <;> unfold coupled <;> decide

/-- The paired trial leaves both current inputs unchanged. -/
theorem separated_flip (s : Trial) (hs : coupled s) :
    (flipX s).u = s.u ∧ (flipX s).v = s.v ∧
    response .playback s = response .cue s ∧
    response .playback (flipX s) ≠ response .cue (flipX s) := by
  have h0 := (responses_agree_iff s).mpr hs
  refine ⟨rfl,rfl,h0,?_⟩
  intro h
  have eq : response .playback (flipX s) = response .playback s :=
    h.trans ((cue_invariant (flipX s) s rfl rfl).trans h0.symm)
  exact (both_marks_operative s).1 (congrArg Prod.fst eq)

/-- The log includes the full input and both output marks. Newest first. -/
abbrev Entry := Trial × (Bool × Bool)

def history (D : Trial → Prop) (choose : List Entry → {s // D s})
    (m : Mode) : Nat → List Entry → List Entry
  | 0, log => log
  | n + 1, log =>
    let s := (choose log).val
    history D choose m n ((s, response m s) :: log)

theorem equal_histories (D : Trial → Prop) (h : ∀ s, D s → coupled s)
    (choose : List Entry → {s // D s}) (n : Nat) (log : List Entry) :
    history D choose .playback n log = history D choose .cue n log := by
  induction n generalizing log with
  | zero => rfl
  | succ n ih =>
    have heq := (responses_agree_iff (choose log).val).mpr
      (h _ (choose log).property)
    simp only [history, heq]
    exact ih _

theorem passive_histories (choose : List Entry → {s // coupled s})
    (n : Nat) (log : List Entry) :
    history coupled choose .playback n log = history coupled choose .cue n log :=
  equal_histories coupled (fun _ h => h) choose n log

/-- For these two deterministic, repeatable trials, a test distinguishes
exactly when a permitted trial breaks the coupling. -/
theorem test_iff (D : Trial → Prop) :
    (∃ (choose : List Entry → {s // D s}) (n : Nat),
      history D choose .playback n [] ≠ history D choose .cue n []) ↔
    (∃ s, D s ∧ ¬ coupled s) := by
  constructor
  · rintro ⟨choose,n,diff⟩
    apply Classical.byContradiction
    intro missing
    have h : ∀ s, D s → coupled s := by
      intro s hs
      apply Classical.byContradiction
      intro hc
      exact missing ⟨s,hs,hc⟩
    exact diff (equal_histories D h choose n [])
  · rintro ⟨s,hs,hc⟩
    refine ⟨fun _ => ⟨s,hs⟩,1,?_⟩
    intro eq
    have same : response .playback s = response .cue s :=
      congrArg Prod.snd (List.cons.inj eq).1
    exact hc ((responses_agree_iff s).mp same)

end Locality

end R2D211
