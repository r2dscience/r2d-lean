import Mathlib.Data.Finset.Dedup
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Zip

/-!
# Reconstructing histories from observed single additions

A word starts at the state of the empty prefix. It may stop exactly at a state where
some admitted word stops. Recording the stopping states lets the result apply even
to an empty family, an empty word, or words of different lengths.
-/

namespace R2D197.Splicing

variable {E S : Type*}

/-- Appending the same event preserves equality of retained states. -/
def Stable (state : List E → S) : Prop :=
  ∀ ⦃x y⦄, state x = state y → ∀ e, state (x ++ [e]) = state (y ++ [e])

/-- Each edge records the state immediately before the event. -/
def edges (state : List E → S) (H : Set (List E)) : Set (S × E) :=
  {p | ∃ x u, x ++ p.2 :: u ∈ H ∧ state x = p.1}

/-- Every step from the empty prefix belongs to the given edge set. -/
def Path (state : List E → S) (G : Set (S × E)) (w : List E) : Prop :=
  ∀ x e u, x ++ e :: u = w → (state x, e) ∈ G

def reconstruct (state : List E → S) (H : Set (List E)) : Set (List E) :=
  {w | Path state (edges state H) w ∧ state w ∈ state '' H}

/-- Swapping the witnesses gives the other half of the exchange. -/
def Closed (state : List E → S) (H : Set (List E)) : Prop :=
  ∀ ⦃x u y v⦄, x ++ u ∈ H → y ++ v ∈ H → state x = state y → x ++ v ∈ H

variable {state : List E → S} {H : Set (List E)} {G : Set (S × E)}
  {x y u v : List E}

theorem stable_append (hs : Stable state) (he : state x = state y) (z : List E) :
    state (x ++ z) = state (y ++ z) := by
  induction z using List.reverseRecOn with
  | nil => simpa using he
  | append_singleton z e ih => simpa using hs ih e

theorem subset_reconstruct (state : List E → S) (H : Set (List E)) :
    H ⊆ reconstruct state H := by
  intro w hw
  refine ⟨?_, w, hw, rfl⟩
  rintro p e t rfl
  exact ⟨p, t, hw, rfl⟩

theorem path_prefix (h : Path state G (x ++ u)) : Path state G x := by
  rintro p e t rfl
  exact h p e (t ++ u) (by simp)

/-- An edge of the exchanged path belongs either to its old beginning or to
the transferred tail. Stability identifies the states in the latter case. -/
theorem path_exchange (hs : Stable state) (hx : Path state G (x ++ u))
    (hy : Path state G (y ++ v)) (he : state x = state y) : Path state G (x ++ v) := by
  intro p e t hp
  rcases List.append_eq_append_iff.mp hp with ⟨z, hxz, hz⟩ | ⟨z, hpz, hz⟩
  · cases z with
    | nil =>
      simp only [List.append_nil] at hxz
      subst x
      rw [he]
      exact hy y e t (congrArg (fun l => y ++ l) hz)
    | cons a z =>
      simp only [List.cons_append, List.cons.injEq] at hz
      exact hx p e (z ++ u) (by simp [hxz, hz.1])
  · rw [hpz, stable_append hs he z]
    exact hy (y ++ z) e t (by simp [hz])

theorem reconstruct_closed (hs : Stable state) (H : Set (List E)) :
    Closed state (reconstruct state H) := by
  intro x u y v hx hy he
  refine ⟨path_exchange hs hx.1 hy.1 he, ?_⟩
  rw [stable_append hs he v]
  exact hy.2

/-- Inductively extend the desired prefix using a witness for the last edge. -/
theorem path_extends (hc : Closed state H) (hne : H.Nonempty)
    (hp : Path state (edges state H) x) : ∃ u, x ++ u ∈ H := by
  induction x using List.reverseRecOn with
  | nil => exact hne
  | append_singleton p e ih =>
    obtain ⟨u, hu⟩ := ih (path_prefix hp)
    obtain ⟨q, v, hv, hq⟩ := hp p e [] rfl
    refine ⟨v, ?_⟩
    rw [List.append_assoc]
    exact hc hu hv hq.symm

/-- Exact recovery is equivalent to closure under exchange of tails. -/
theorem reconstruct_eq_iff (hs : Stable state) (H : Set (List E)) :
    reconstruct state H = H ↔ Closed state H := by
  constructor
  · intro h
    exact h ▸ reconstruct_closed hs H
  · intro hc
    refine Set.Subset.antisymm ?_ (subset_reconstruct state H)
    rintro w ⟨hp, y, hy, he⟩
    obtain ⟨u, hu⟩ := path_extends hc ⟨y, hy⟩ hp
    simpa using hc (v := []) hu (by simpa using hy) he.symm

/-- A visited state either has an observed next event or is a stopping state. -/
theorem visited_states (state : List E → S) (H : Set (List E)) :
    {s | ∃ x u, x ++ u ∈ H ∧ state x = s} =
      Prod.fst '' edges state H ∪ state '' H := by
  apply Set.ext
  intro s
  constructor
  · rintro ⟨p, _ | ⟨e, t⟩, hp, he⟩
    · exact Or.inr ⟨p, by simpa using hp, he⟩
    · exact Or.inl ⟨(s, e), ⟨p, t, hp, he⟩, rfl⟩
  · rintro (⟨⟨s, e⟩, ⟨p, t, hp, he⟩, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨p, e :: t, hp, he⟩
    · exact ⟨p, [], by simpa using hp, rfl⟩

theorem edges_union (state : List E → S) (H K : Set (List E)) :
    edges state (H ∪ K) = edges state H ∪ edges state K := by
  apply Set.ext
  intro p
  constructor
  · rintro ⟨x, u, hx | hx, he⟩
    · exact Or.inl ⟨x, u, hx, he⟩
    · exact Or.inr ⟨x, u, hx, he⟩
  · rintro (⟨x, u, hx, he⟩ | ⟨x, u, hx, he⟩)
    · exact ⟨x, u, Or.inl hx, he⟩
    · exact ⟨x, u, Or.inr hx, he⟩

section Completed

variable [DecidableEq E]

/-- A completed set remembers each occurrence label and forgets order. -/
def completed (w : List E) : Finset E := w.toFinset

theorem completed_stable : Stable (completed (E := E)) := by
  intro x y he e
  apply Finset.ext
  intro a
  have ha := Finset.ext_iff.mp he a
  simp only [completed, List.mem_toFinset] at ha ⊢
  simp [ha]

theorem completed_recovery (H : Set (List E)) :
    reconstruct completed H = H ↔ Closed completed H :=
  reconstruct_eq_iff completed_stable H

/-- A path cannot repeat a label if every observed addition was fresh. -/
theorem path_nodup (hn : ∀ w ∈ H, w.Nodup) (hp : Path completed (edges completed H) x) :
    x.Nodup := by
  induction x using List.reverseRecOn with
  | nil => exact List.nodup_nil
  | append_singleton p e ih =>
    obtain ⟨q, t, hq, he⟩ := hp p e [] rfl
    change q.toFinset = p.toFinset at he
    rw [List.nodup_append_comm]
    refine List.nodup_cons.mpr ⟨?_, ih (path_prefix hp)⟩
    intro hem
    have hmem : e ∈ q.toFinset := he.symm ▸ List.mem_toFinset.mpr hem
    exact List.disjoint_of_nodup_append (hn _ hq) (List.mem_toFinset.mp hmem)
      List.mem_cons_self

/-- For a fixed list of distinct labels, the full paths are permutations. -/
theorem full_path_perm (hf : y.Nodup) (hperm : ∀ w ∈ H, w.Perm y)
    (hp : Path completed (edges completed H) x) (he : completed x = completed y) :
    x.Perm y := by
  have hx := path_nodup (fun w hw => (hperm w hw).nodup_iff.mpr hf) hp
  apply (List.perm_ext_iff_of_nodup hx hf).mpr
  intro e
  simpa only [completed, List.mem_toFinset] using Finset.ext_iff.mp he e

/-- For nonempty families of permutations the only stopping state is the full set.
The reconstruction ranges over all words, even before one checks for repetitions. -/
theorem permutation_recovery (full : List E) (hne : H.Nonempty)
    (hperm : ∀ w ∈ H, w.Perm full) :
    {w | Path completed (edges completed H) w ∧ completed w = completed full} = H ↔
      Closed completed H := by
  have same (w : List E) (hw : w ∈ H) : completed w = completed full := by
    apply Finset.ext
    intro e
    simp only [completed, List.mem_toFinset, (hperm w hw).mem_iff]
  have hstop (w : List E) : completed w ∈ completed '' H ↔ completed w = completed full := by
    constructor
    · rintro ⟨v, hv, he⟩
      exact he.symm.trans (same v hv)
    · intro he
      obtain ⟨v, hv⟩ := hne
      exact ⟨v, hv, (same v hv).trans he.symm⟩
  simpa only [reconstruct, hstop] using completed_recovery H

end Completed

/-! ## Finite certificates for concrete families -/

/-- All decompositions of words into a beginning and a remaining part. -/
def cuts (r : List (List E)) : List (List E × List E) :=
  r.flatMap fun w => w.inits.zip w.tails

theorem mem_cuts {r : List (List E)} : (x, u) ∈ cuts r ↔ x ++ u ∈ r := by
  rw [cuts, List.mem_flatMap]
  constructor
  · rintro ⟨w, hw, he⟩
    rw [List.mem_zip_inits_tails.mp he]
    exact hw
  · exact fun h => ⟨_, h, List.mem_zip_inits_tails.mpr rfl⟩

def edgeList (state : List E → S) (r : List (List E)) : List (S × E) :=
  (cuts r).filterMap fun c => c.2.head?.map (fun e => (state c.1, e))

theorem mem_edgeList {r : List (List E)} (p : S × E) :
    p ∈ edgeList state r ↔ p ∈ edges state {w | w ∈ r} := by
  constructor
  · intro hp
    obtain ⟨⟨a, t⟩, hat, he⟩ := List.mem_filterMap.mp hp
    cases t with
    | nil => cases he
    | cons b t =>
      change some (state a, b) = some p at he
      cases Option.some.inj he
      exact ⟨a, t, mem_cuts.mp hat, rfl⟩
  · rintro ⟨a, t, hat, he⟩
    exact List.mem_filterMap.mpr ⟨(a, p.2 :: t), mem_cuts.mpr hat, by simp [he]⟩

theorem closed_of_cuts {r : List (List E)}
    (h : ∀ c ∈ cuts r, ∀ d ∈ cuts r, state c.1 = state d.1 → c.1 ++ d.2 ∈ r) :
    Closed state {w | w ∈ r} := by
  intro a t b z hat hbz he
  exact h (a, t) (mem_cuts.mpr hat) (b, z) (mem_cuts.mpr hbz) he

namespace Four

inductive Event where
  | A | B | C | D
  deriving DecidableEq

open Event

def first : List (List Event) := [[A, B, C, D], [B, A, D, C]]
def second : List (List Event) := [[A, B, D, C], [B, A, C, D]]
def H₁ : Set (List Event) := {w | w ∈ first}
def H₂ : Set (List Event) := {w | w ∈ second}

theorem after_AB (v : List Event) :
    ([A, B] ++ v ∈ H₁ ↔ v = [C, D]) ∧ ([A, B] ++ v ∈ H₂ ↔ v = [D, C]) := by
  simp [H₁, H₂, first, second]

theorem disjoint_histories : Disjoint H₁ H₂ := by
  rw [Set.disjoint_left]
  intro w
  simp only [H₁, H₂, first, second, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil,
    or_false]
  rintro (rfl | rfl) <;> decide

/-- For each ordered pair count the records placing its first event earlier. -/
def earlierCount (r : List (List Event)) (a b : Event) : ℕ :=
  r.countP (fun w => decide (w.idxOf a < w.idxOf b))

theorem same_pair_counts (a b : Event) : earlierCount first a b = earlierCount second a b := by
  cases a <;> cases b <;> decide

theorem same_edges : edges completed H₁ = edges completed H₂ := by
  have he : (edgeList completed first).toFinset = (edgeList completed second).toFinset := by
    decide
  apply Set.ext
  intro p
  simpa only [List.mem_toFinset, mem_edgeList] using Finset.ext_iff.mp he p

theorem same_endpoints : completed '' H₁ = completed '' H₂ := by
  have he : (first.map completed).toFinset = (second.map completed).toFinset := by decide
  apply Set.ext
  intro s
  simpa only [List.mem_toFinset, List.mem_map] using Finset.ext_iff.mp he s

theorem same_states :
    {s | ∃ x u, x ++ u ∈ H₁ ∧ completed x = s} =
      {s | ∃ x u, x ++ u ∈ H₂ ∧ completed x = s} := by
  rw [visited_states, visited_states, same_edges, same_endpoints]

theorem union_closed : Closed completed (H₁ ∪ H₂) := by
  have hu : H₁ ∪ H₂ = {w | w ∈ first ++ second} := by
    ext w
    simp [H₁, H₂]
  rw [hu]
  apply closed_of_cuts
  decide

/-- Merging equal completed sets admits precisely the four displayed records. -/
theorem both_reconstruct :
    reconstruct completed H₁ = H₁ ∪ H₂ ∧ reconstruct completed H₂ = H₁ ∪ H₂ := by
  have hu := (completed_recovery _).mpr union_closed
  simp only [reconstruct, edges_union, Set.image_union, same_edges, same_endpoints,
    Set.union_self] at hu ⊢
  exact ⟨hu, hu⟩

end Four

end R2D197.Splicing
