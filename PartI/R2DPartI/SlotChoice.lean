import R2DPartI.Occupied

/-!
# Which occupied pairs are fixed by their two projections?

The occurrence indices and the productive extension indices are fixed
before a relation is chosen. Each pair belongs to one local alternative.
A finite set of these pairs cannot contain a duplicate. Surjective
projections use every index on each side at least once. They do not,
in general, require every compatible pair to occur.

The interpretation of the number of pairs as a physical occupancy is
a separate premise. Here we compare distinct candidate readings under
the same projection and retention data.
-/

set_option autoImplicit false
noncomputable section
namespace R2D.PartI.SlotChoice

open Occupied Realization

variable {X Y : Type} (i : ClassData X) (k : ClassData Y)

/-- A relation uses every occurrence and every admitted extension.
The common first coordinate of a pair enforces compatibility. -/
def Onto (s : Finset (Pairs i)) : Prop :=
  (∀ x (a : Fin (i.reps x)), ∃ b, (⟨x, a, b⟩ : Pairs i) ∈ s) ∧
  (∀ x (b : Fin (i.admitted x)), ∃ a, (⟨x, a, b⟩ : Pairs i) ∈ s)

/-- Every alternative occurs and has a productive extension. -/
def Live : Prop := ∀ x, 0 < i.reps x ∧ 0 < i.admitted x

/-- At each alternative at least one projection has at most one index. -/
def Thin : Prop := ∀ x, i.reps x ≤ 1 ∨ i.admitted x ≤ 1

variable [Fintype X] [Fintype Y]

theorem all_onto (h : Live i) : Onto i Finset.univ :=
  ⟨fun x _ => ⟨⟨0, (h x).2⟩, Finset.mem_univ _⟩,
   fun x _ => ⟨⟨0, (h x).1⟩, Finset.mem_univ _⟩⟩

theorem forced (thin : Thin i) {s : Finset (Pairs i)} (hs : Onto i s) :
    s = Finset.univ := by
  apply Finset.eq_univ_of_forall
  rintro ⟨x, a, b⟩
  rcases thin x with h | h
  · obtain ⟨a', ha'⟩ := hs.2 x b
    have : a' = a := Fin.ext (by omega)
    rwa [this] at ha'
  · obtain ⟨b', hb'⟩ := hs.1 x a
    have : b' = b := Fin.ext (by omega)
    rwa [this] at hb'

private theorem another {n : ℕ} (h : 1 < n) (a : Fin n) : ∃ b : Fin n, b ≠ a := by
  by_cases hz : a.val = 0
  · exact ⟨⟨1,h⟩, fun e => by simpa [hz] using congrArg Fin.val e⟩
  · exact ⟨⟨0, by omega⟩, fun e => hz (congrArg Fin.val e.symm)⟩

/-- A single pair can be deleted if both sides of its own alternative
have a spare index. All other alternatives are untouched. -/
theorem erase_onto [DecidableEq (Pairs i)] (h : Live i) (p : Pairs i)
    (hr : 1 < i.reps p.1) (ha : 1 < i.admitted p.1) :
    Onto i (Finset.univ.erase p) := by
  constructor
  · intro x a
    let b : Fin (i.admitted x) := ⟨0, (h x).2⟩
    by_cases he : (⟨x, a, b⟩ : Pairs i) = p
    · subst p
      obtain ⟨b', hb'⟩ := another ha b
      exact ⟨b', Finset.mem_erase.mpr ⟨by simpa using hb', Finset.mem_univ _⟩⟩
    · exact ⟨b, Finset.mem_erase.mpr ⟨he, Finset.mem_univ _⟩⟩
  · intro x b
    let a : Fin (i.reps x) := ⟨0, (h x).1⟩
    by_cases he : (⟨x, a, b⟩ : Pairs i) = p
    · subst p
      obtain ⟨a', ha'⟩ := another hr a
      exact ⟨a', Finset.mem_erase.mpr ⟨by simpa using ha', Finset.mem_univ _⟩⟩
    · exact ⟨a, Finset.mem_erase.mpr ⟨he, Finset.mem_univ _⟩⟩

theorem all_count : (Finset.univ : Finset (Pairs i)).card = joint i :=
  (Finset.card_univ).trans (count i (Equiv.refl _))

/-- Whenever some alternative has at least two indices on both sides,
even the number of occupied pairs is undetermined. -/
theorem one_fewer_iff (h : Live i) :
    (∃ s : Finset (Pairs i), Onto i s ∧ s.card + 1 = joint i) ↔ ¬ Thin i := by
  classical
  constructor
  · rintro ⟨s, hs, hc⟩ thin
    rw [forced i thin hs, all_count] at hc
    omega
  · intro hth
    unfold Thin at hth
    push_neg at hth
    obtain ⟨x, hr, ha⟩ := hth
    let p : Pairs i := ⟨x, ⟨0, (h x).1⟩, ⟨0, (h x).2⟩⟩
    refine ⟨Finset.univ.erase p, erase_onto i h p hr ha, ?_⟩
    rw [← all_count]
    exact Finset.card_erase_add_one (Finset.mem_univ p)

/-- With live alternatives, projection coverage uniquely determines the
relation exactly when one side is a singleton at each alternative. -/
theorem unique_iff (h : Live i) :
    (∃! s : Finset (Pairs i), Onto i s) ↔ Thin i := by
  constructor
  · rintro ⟨s, _, uniq⟩
    by_contra hn
    obtain ⟨t, ht, hc⟩ := (one_fewer_iff i h).mpr hn
    rw [uniq t ht, ← uniq _ (all_onto i h), all_count] at hc
    omega
  · intro thin
    exact ⟨Finset.univ, all_onto i h, fun _ hs => forced i thin hs⟩

theorem positive_slots (h : Live i) (hi : Positive i)
    {s : Finset (Pairs i)} (hs : Onto i s) : 0 < s.card := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hi.native
  let a : Fin (i.reps x) := ⟨0, (h x).1⟩
  obtain ⟨b, hb⟩ := hs.1 x a
  exact Finset.card_pos.mpr ⟨⟨x, a, b⟩, hb⟩

/-- P2 when occupied slots are identified with the selected pairs. -/
def ReadsP2 (s : Finset (Pairs i)) (t : Finset (Pairs k)) (dR : ℝ) : Prop :=
  BiasedOccupancy (Real.log ((t.card : ℝ) / s.card))
    (Real.log ((nu k : ℝ) / nu i)) (asymmetry (Readings.deltaP (K i) (K k)) dR)

variable (hi : Positive i) (hk : Positive k) (bi : Balanced i) (bk : Balanced k)
    {dR : ℝ} (calibration : dR = Real.log (q i) - Real.log (q k))

include hi hk bi bk calibration in
/-- For balanced full products, P2 requires the same fraction of pairs
on both sides. Full pairing suffices but is stronger than necessary. -/
theorem p2_iff_equal_fraction {s : Finset (Pairs i)} {t : Finset (Pairs k)}
    (hs : 0 < s.card) (ht : 0 < t.card) :
    ReadsP2 i k s t dR ↔ t.card * joint i = s.card * joint k := by
  have hf := p2_of_balance i k (Equiv.refl _) (Equiv.refl _) hi hk calibration bi bk
  rw [count k (Equiv.refl _), count i (Equiv.refl _)] at hf
  have hsi := Nat.cast_pos (α := ℝ) |>.mpr hs
  have htk := Nat.cast_pos (α := ℝ) |>.mpr ht
  have hji := Nat.cast_pos (α := ℝ) |>.mpr hi.slots
  have hjk := Nat.cast_pos (α := ℝ) |>.mpr hk.slots
  unfold ReadsP2 BiasedOccupancy
  unfold BiasedOccupancy at hf
  rw [← hf, Real.log_injOn_pos.eq_iff (div_pos htk hsi) (div_pos hjk hji),
    div_eq_div_iff hsi.ne' hji.ne', mul_comm (joint k : ℝ)]
  norm_cast

include hi hk bi bk calibration in
/-- With independent choices of the two relations, projection coverage
forces the P2 reading for all choices exactly in the unique case. -/
theorem universal_p2_iff (li : Live i) (lk : Live k) :
    (∀ s t, Onto i s → Onto k t → ReadsP2 i k s t dR) ↔ Thin i ∧ Thin k := by
  have test (s t) (hs : Onto i s) (ht : Onto k t) :=
    p2_iff_equal_fraction i k hi hk bi bk calibration
      (positive_slots i li hi hs) (positive_slots k lk hk ht)
  constructor
  · intro h
    constructor
    · by_contra hn
      obtain ⟨s, hs, hc⟩ := (one_fewer_iff i li).mpr hn
      have eq := (test s _ hs (all_onto k lk)).mp (h s _ hs (all_onto k lk))
      rw [all_count, mul_comm (joint k)] at eq
      have := Nat.eq_of_mul_eq_mul_right hk.slots eq
      omega
    · by_contra hn
      obtain ⟨t, ht, hc⟩ := (one_fewer_iff k lk).mpr hn
      have eq := (test _ t (all_onto i li) ht).mp (h _ t (all_onto i li) ht)
      rw [all_count, mul_comm (joint i)] at eq
      have := Nat.eq_of_mul_eq_mul_right hi.slots eq
      omega
  · rintro ⟨fi, fk⟩ s t hs ht
    apply (test s t hs ht).mpr
    rw [forced i fi hs, forced k fk ht, all_count, all_count, mul_comm]

/-! ## One fixed comparison

There are two local alternatives in the source and three in the target.
Every alternative has exactly two occurrences and two productive extensions.
The unrestricted extension counts are three and four per alternative,
respectively. Only one target pair changes between the two readings.
-/

def source : ClassData Bool :=
  ⟨fun _ => 2, fun _ => 3, fun _ => 2, fun _ => by norm_num⟩

def target : ClassData (Fin 3) :=
  ⟨fun _ => 2, fun _ => 4, fun _ => 2, fun _ => by norm_num⟩

def retention : ℝ := Real.log (q source) - Real.log (q target)

def omitted : Pairs target := ⟨0, ⟨0, by decide⟩, ⟨0, by decide⟩⟩

def reduced : Finset (Pairs target) := Finset.univ.erase omitted

theorem fixed_data :
    Live source ∧ Live target ∧
    nu source = 4 ∧ nu target = 6 ∧ theta source = 6 ∧ theta target = 12 ∧
    kept source = 4 ∧ kept target = 6 ∧
    K source = 3 ∧ K target = 4 ∧ q source = 2 / 3 ∧ q target = 1 / 2 ∧
    Proportional (Real.log ((nu target : ℝ) / nu source))
      (Real.log ((Fintype.card (Fin 3) : ℝ) / Fintype.card Bool)) 0 := by
  have counts : nu source = 4 ∧ nu target = 6 ∧ theta source = 6 ∧ theta target = 12 ∧
      kept source = 4 ∧ kept target = 6 := by decide
  obtain ⟨a,b,c,d,e,f⟩ := counts
  refine ⟨fun _ => by norm_num [source, target], fun _ => by norm_num [source, target], a,b,c,d,e,f, ?_⟩
  norm_num [K, Readings.K, q, Proportional, a,b,c,d,e,f]

theorem same_projections :
    Onto source Finset.univ ∧ Onto target Finset.univ ∧ Onto target reduced ∧
    (Finset.univ : Finset (Pairs source)).card = 8 ∧
    (Finset.univ : Finset (Pairs target)).card = 12 ∧ reduced.card = 11 ∧
    reduced ≠ Finset.univ := by
  have li := fixed_data.1
  have lk := fixed_data.2.1
  refine ⟨all_onto source li, all_onto target lk,
    erase_onto target lk omitted (by decide) (by decide), ?_, ?_, ?_, ?_⟩
  · rw [all_count]; decide
  · rw [all_count]; decide
  · rw [reduced, Finset.card_erase_of_mem (Finset.mem_univ _), all_count]; decide
  · intro he
    exact Finset.not_mem_erase omitted Finset.univ (he.symm ▸ Finset.mem_univ omitted)

/-- Identical native, occurrence, extension and productive data with
identical projections. The full and reduced assignments disagree on P2. -/
theorem different_p2 :
    ReadsP2 source target Finset.univ Finset.univ retention ∧
    ¬ ReadsP2 source target Finset.univ reduced retention := by
  have hi : Positive source := by constructor <;> decide
  have hk : Positive target := by constructor <;> decide
  have bi : Balanced source := balanced_repetitions source (r := 2) (fun _ => rfl)
  have bk : Balanced target := balanced_repetitions target (r := 2) (fun _ => rfl)
  obtain ⟨_, _, _, h1, h2, h3, _⟩ := same_projections
  have test (t : Finset (Pairs target)) (ht : 0 < t.card) :=
    p2_iff_equal_fraction source target hi hk bi bk (dR := retention) rfl
      (s := Finset.univ) (t := t) (by omega) ht
  rw [test Finset.univ (by omega), test reduced (by omega), h1, h2, h3]
  decide

end R2D.PartI.SlotChoice
