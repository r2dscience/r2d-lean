import R2DPartI.TerminalOrientation

/-!
# A terminal sign and the orientation of subordinate comparisons

Links are specified by the enclosing relation. Each preserves (false)
or reverses (true) the sign in the chosen local conventions. No magnitude
of terminal asymmetry is assigned. A forward route follows the direction
of the supplied enclosing links. Solving their equations is a different
operation, since equality can be used in either direction.

The results concern compatibility and determination. The cause of the
terminal order and the physical authority of the links are separate inputs.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace R2D.PartI.OrientationSource
open Returns TerminalOrientation

variable {I M : Type}

/-- Apply a change of sign or keep the original sign. -/
def act (change u : Bool) := if change then !u else u

theorem involutive (e u : Bool) : act e (act e u) = u := by
  cases e <;> cases u <;> rfl

theorem commute (e u : Bool) : act e (!u) = !(act e u) := by
  cases e <;> cases u <;> rfl

theorem compose (e f u : Bool) : act (act e f) u = act e (act f u) := by
  cases e <;> cases f <;> cases u <;> rfl

theorem faithful (u : Bool) : Function.Injective (fun e => act e u) := by
  intro e f h
  cases e <;> cases f <;> cases u <;> first | rfl | contradiction

abbrev Links (I : Type) := I → I → Bool → Prop

def Fits (L : Links I) (d : I → Bool) : Prop :=
  ∀ ⦃a b e⦄, L a b e → d b = act e (d a)

def Anchored (L : Links I) (top : I) (sign : Bool) (d : I → Bool) : Prop :=
  Fits L d ∧ d top = sign

/-- Reach a comparison with the indicated parity of sign changes. -/
inductive Route (L : Links I) (top : I) : I → Bool → Prop
  | base : Route L top top false
  | next {a b e f} : Route L top a f → L a b e → Route L top b (act e f)

def Reaches (L : Links I) (top : I) : Prop := ∀ a, ∃ f, Route L top a f

def Consistent (L : Links I) (top : I) : Prop :=
  ∀ ⦃a e f⦄, Route L top a e → Route L top a f → e = f

variable {L : Links I} {top : I} {d : I → Bool} {sign : Bool}

theorem along (h : Fits L d) {a : I} {e : Bool} (path : Route L top a e) :
    d a = act e (d top) := by
  induction path with
  | base => rfl
  | next _ edge ih => rw [h edge, ih, compose]

theorem necessary (h : Fits L d) (t : I) : Consistent L t := by
  intro a e f p q
  exact faithful (d t) ((along h p).symm.trans (along h q))

theorem agree (reach : Reaches L top) {d' : I → Bool}
    (h : Fits L d) (h' : Fits L d') (same : d top = d' top) : d = d' := by
  funext a
  obtain ⟨e,p⟩ := reach a
  rw [along h p, along h' p, same]

/-- If the terminal comparison reaches every subordinate comparison by
forward links, agreement of the forward parities is necessary and
sufficient. The constructed signs are read along those routes alone. -/
theorem downward (reach : Reaches L top) (s : Bool) :
    (∃! d, Anchored L top s d) ↔ Consistent L top := by
  constructor
  · rintro ⟨d,h,_⟩
    exact necessary h.1 top
  · intro con
    have reach2 := reach
    choose parity paths using reach2
    let u := fun a => act (parity a) s
    have ok : Fits L u := by
      intro a b e link
      unfold u
      rw [con (paths b) (.next (paths a) link), compose]
    have anchor : u top = s := by
      unfold u
      rw [con (paths top) .base]
      rfl
    exact ⟨u,⟨ok,anchor⟩,fun v hv => agree reach hv.1 ok (hv.2.trans anchor.symm)⟩

/-- Signed equations may be tested along either direction of a link.
This does not add physical replacements to the stipulated family. -/
def both (L : Links I) : Links I := fun a b e => L a b e ∨ L b a e

theorem equations : Fits (both L) d ↔ Fits L d := by
  constructor
  · exact fun h _ _ _ e => h (Or.inl e)
  · intro h a b e link
    rcases link with u | v
    · exact h u
    · rw [h v, involutive]

/-- Absent an anchor, even a fully connected family admits the opposite
assignment whenever it admits any assignment. -/
theorem opposite (h : Fits L d) : Fits L (fun a => !(d a)) := by
  intro a b e edge
  dsimp
  rw [h edge, commute]

/-- Keep the entire component of the given anchor and reverse all
other components. The anchor itself cannot detect the change. -/
def outside (L : Links I) (t : I) (u : I → Bool) (a : I) :=
  if ∃ e, Route (both L) t a e then u a else !(u a)

theorem free_outside (h : Anchored L top sign d) :
    Anchored L top sign (outside L top d) := by
  constructor
  · intro a b e link
    have eq : (∃ f, Route (both L) top b f) ↔ (∃ f, Route (both L) top a f) := by
      constructor
      · rintro ⟨f,p⟩
        exact ⟨_,.next p (Or.inr link)⟩
      · rintro ⟨f,p⟩
        exact ⟨_,.next p (Or.inl link)⟩
    unfold outside
    simp only [eq,h.1 link]
    split <;> first | rfl | exact (commute _ _).symm
  · exact (if_pos (show ∃ e, Route (both L) top top e from ⟨false,.base⟩)).trans h.2

theorem connected (uniq : ∃! d, Anchored L top sign d) : Reaches (both L) top := by
  obtain ⟨u,h,alone⟩ := uniq
  intro a
  by_contra missing
  have e := congrFun (alone _ (free_outside h)) a
  rw [outside, if_neg missing] at e
  cases ha : u a <;> rw [ha] at e <;> contradiction

/-- Exact uniqueness of numerical orientations under the signed
compatibility equations, without a forward-reach assumption. -/
theorem unique_iff (L : Links I) (top : I) (s : Bool) :
    (∃! d, Anchored L top s d) ↔ Reaches (both L) top ∧ Consistent (both L) top := by
  constructor
  · intro u
    refine ⟨connected u,?_⟩
    obtain ⟨d,h,_⟩ := u
    exact necessary (equations.mpr h.1) top
  · rintro ⟨reach,con⟩
    have u := (downward reach s).mpr con
    simpa only [Anchored, equations] using u

/-- The order on labels names the two signs. The directed record
distinguishes the two ends. This is no choice of a preferred order
among two admissible reversed records. -/
def source [LinearOrder M] (p : Path M) : Bool := decide (start p < finish p)

theorem reversed [LinearOrder M] {p : Path M} (op : IsOpen p) :
    source (backwards p) = !(source p) := by
  unfold source
  rw [(back_ends p).1, (back_ends p).2]
  rcases lt_or_gt_of_ne op with h|h
  · simp [h, not_lt_of_gt h]
  · simp [h, not_lt_of_gt h]

theorem reversed_assignment [LinearOrder M] {p : Path M} (op : IsOpen p)
    (h : Anchored L top (source p) d) :
    Anchored L top (source (backwards p)) (fun a => !(d a)) :=
  ⟨opposite h.1, by dsimp; rw [reversed op,h.2]⟩

/-- With all compatibility equations linked to the terminal comparison,
reversing the ordered endpoints forces reversal at every level. -/
theorem reversal_forced [LinearOrder M] {p : Path M} (op : IsOpen p)
    (reach : Reaches (both L) top) {u : I → Bool}
    (h : Anchored L top (source p) d) (g : Anchored L top (source (backwards p)) u) :
    ∀ i, u i ≠ d i := by
  have z := reversed_assignment op h
  have eq := agree reach (equations.mpr g.1) (equations.mpr z.1) (g.2.trans z.2.symm)
  intro i
  rw [eq]
  dsimp
  cases d i <;> decide

/-- Two comparisons supply opposite contributions to one subordinate
sign. Knowing the first and the joint constraints determines the second,
although no forward route leads from the first to the second. -/
def shared : Links (Fin 3) := fun a b e =>
  (a = 0 ∧ b = 2 ∧ e = false) ∨ (a = 1 ∧ b = 2 ∧ e = true)

theorem unique_without_forward :
    (∃! d, Anchored shared 0 true d) ∧ ¬ Reaches shared 0 := by
  constructor
  · let d : Fin 3 → Bool := fun a => decide (a ≠ 1)
    refine ⟨d,⟨?_,rfl⟩,?_⟩
    · intro a b e l
      rcases l with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> rfl
    · intro u hu
      have z := hu.2
      have x := hu.1 (show shared 0 2 false from Or.inl ⟨rfl,rfl,rfl⟩)
      have y := hu.1 (show shared 1 2 true from Or.inr ⟨rfl,rfl,rfl⟩)
      rw [z] at x
      rw [x] at y
      have one : u 1 = false := by
        cases h : u 1
        · rfl
        · rw [h] at y
          contradiction
      funext i
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
      · exact z
      · exact one
      · exact x
  · intro reach
    obtain ⟨e,p⟩ := reach 1
    cases p with
    | next _ edge =>
      rcases edge with ⟨_,eq,_⟩|⟨_,eq,_⟩ <;> contradiction

end R2D.PartI.OrientationSource
