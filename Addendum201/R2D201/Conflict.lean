import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-!
# Addendum 201, Theorem 1 — the sharp incompatibility bound

A pair answer is one bit, with 0 for agreement and 1 for disagreement.
Native possibilities may repeat the same mark assignment.  No cyclic order
is an input.  The cycle certificate is connectedness and degree two on all
marks, with no loops or parallel edges.

The proof uses binary arithmetic to avoid choosing paths in advance.
Take a minimal inconsistent subfamily S. Removing answer i gives a coloring
wᵢ that fails just i inside S. A binary linear combination of these
colorings is normalized at one arbitrary mark so that its value there
records the parity of the coefficients. That value together with the
answers on S recovers every coefficient. Hence there are at most as many
members of S as marks.

Double counting at equality makes the encoding bijective. This proves
connectedness and lets the wᵢ detect any extra answer. Its failures on
the wᵢ have to be concentrated on one edge of S. The extra answer then
coincides with that edge as a function on all binary assignments.
Finally every degree is positive and even, and the sum of degrees forces
all degrees to be two.
-/

namespace R2D201.Conflict

open Finset
abbrev Bit := ZMod 2

private lemma twice (a : Bit) : a + a = 0 := by revert a; decide
private lemma zero_or_one (a : Bit) : a = 0 ∨ a = 1 := by revert a; decide
private lemma same (a b : Bit) : a + b = 0 ↔ a = b := by revert a b; decide
private lemma toggle (a b : Bit) : a + b + b = a := by rw [add_assoc, twice, add_zero]

variable {V E Ω : Type} [Fintype V] [Fintype E] [Fintype Ω]
  [DecidableEq V] [DecidableEq E]

/-- A simple family of marked pairs. Edges are indexed once, in either order. -/
structure Table (V E : Type) where
  left : E → V
  right : E → V
  target : E → Bit
  distinct : ∀ e, left e ≠ right e
  simple : ∀ e f, ((left e = left f ∧ right e = right f) ∨
    (left e = right f ∧ right e = left f)) → e = f

def Table.answer (T : Table V E) (x : V → Bit) (e : E) : Bit :=
  x (T.left e) + x (T.right e)

/-- Equal to one precisely for a failed pair answer. -/
def Table.fault (T : Table V E) (x : V → Bit) (e : E) : Bit :=
  T.answer x e + T.target e

/-- The failure count in a single native possibility, as a natural number. -/
def Table.miss (T : Table V E) (x : V → Bit) (e : E) : ℕ :=
  if T.fault x e = 0 then 0 else 1

def Table.failures (T : Table V E) (x : Ω → V → Bit) (e : E) : ℕ :=
  ∑ q, T.miss (x q) e

def Table.inconsistent (T : Table V E) : Prop :=
  ¬ ∃ x, ∀ e, T.answer x e = T.target e

private structure Core (T : Table V E) where
  S : Finset E
  conflict : ¬ ∃ x, ∀ i : S, T.answer x i = T.target i
  w : S → (V → Bit)
  witness : ∀ i j : S, T.fault (w i) j = if i = j then 1 else 0

variable {T : Table V E}

private theorem core_exists (h : T.inconsistent) : Nonempty (Core T) := by
  classical
  let fail (s : Finset E) := ¬ ∃ x, ∀ i : s, T.answer x i = T.target i
  have hu : fail univ := by
    rintro ⟨x,hx⟩
    exact h ⟨x, fun e => hx ⟨e,mem_univ _⟩⟩
  obtain ⟨s,hs,hmin⟩ := exists_min_image (univ.filter fail) Finset.card
    ⟨univ,by simpa using hu⟩
  have hi : fail s := (mem_filter.mp hs).2
  have drop (i : s) : ∃ x, ∀ j : s, T.fault x j = if i = j then 1 else 0 := by
    have ok : ¬ fail (s.erase i) := fun h' =>
      (not_lt.mpr (hmin _ (mem_filter.mpr ⟨mem_univ _,h'⟩))) (card_erase_lt_of_mem i.property)
    unfold fail at ok
    obtain ⟨x,hx⟩ := not_not.mp ok
    have other (j : s) (hne : i ≠ j) : T.answer x j = T.target j :=
      hx ⟨j, mem_erase.mpr ⟨fun eq => hne (Subtype.ext eq.symm), j.property⟩⟩
    refine ⟨x,fun j => ?_⟩
    split_ifs with hij
    · apply (zero_or_one _).resolve_left
      intro hz
      apply hi
      refine ⟨x,fun k => ?_⟩
      by_cases he : i = k
      · rw [← he, hij]
        exact (same _ _).mp hz
      · exact other k he
    · exact (same _ _).mpr (other j hij)
  choose w hw using drop
  exact ⟨⟨s,hi,w,hw⟩⟩

private def Core.combine (K : Core T) (t : K.S → Bit) : V → Bit :=
  fun v => ∑ i, t i * K.w i v

omit [Fintype V] [Fintype E] [DecidableEq V] in
private theorem Core.answer_combine (K : Core T) (t : K.S → Bit) (e : E) :
    T.answer (K.combine t) e = ∑ i, t i * T.answer (K.w i) e := by
  simp only [Table.answer, combine, mul_add, sum_add_distrib]

omit [Fintype V] [Fintype E] [DecidableEq V] in
private theorem Core.answer_at (K : Core T) (t : K.S → Bit) (j : K.S) :
    T.answer (K.combine t) j = t j + (∑ i, t i) * T.target j := by
  rw [K.answer_combine]
  have ev (i : K.S) : T.answer (K.w i) j =
      (if i = j then 1 else 0) + T.target j := by
    rw [← K.witness, Table.fault, toggle]
  simp_rw [ev, mul_add]
  rw [sum_add_distrib, ← sum_mul]
  simp [mul_ite]

omit [Fintype V] [Fintype E] [DecidableEq V] in
private theorem Core.parity (K : Core T) (x : V → Bit) :
    ∑ i : K.S, T.fault x i = 1 := by
  let t (i : K.S) := T.fault x i
  apply (zero_or_one _).resolve_left
  intro hz
  apply K.conflict
  refine ⟨fun v => K.combine t v + x v, fun i => ?_⟩
  have he : T.answer (K.combine t) i = T.fault x i := by
    rw [K.answer_at, show ∑ i, t i = 0 from hz, zero_mul, add_zero]
  change K.combine t (T.left i) + x (T.left i) +
    (K.combine t (T.right i) + x (T.right i)) = _
  rw [add_add_add_comm]
  change T.answer (K.combine t) i + T.answer x i = _
  rw [he, Table.fault, add_comm (T.answer _ _), toggle]

private def Core.encode (K : Core T) (o : V) (t : K.S → Bit) (v : V) :=
  K.combine t v + K.combine t o + ∑ i, t i

omit [Fintype V] [Fintype E] [DecidableEq V] in
private theorem Core.base (K : Core T) (o : V) (t : K.S → Bit) :
    K.encode o t o = ∑ i, t i := by rw [encode, twice, zero_add]

omit [Fintype V] [Fintype E] [DecidableEq V] in
private theorem Core.edge (K : Core T) (o : V) (t : K.S → Bit) (j : K.S) :
    T.answer (K.encode o t) j = t j + (∑ i, t i) * T.target j := by
  rw [← K.answer_at, Table.answer, Table.answer]
  unfold encode
  rw [add_add_add_comm, twice, add_zero, add_add_add_comm, twice, add_zero]

omit [Fintype V] [Fintype E] [DecidableEq V] in
private theorem Core.injective (K : Core T) (o : V) : Function.Injective (K.encode o) := by
  intro s t h
  have hb := congrFun h o
  rw [K.base,K.base] at hb
  funext j
  have he := congrArg (fun y => T.answer y j) h
  dsimp only at he
  rw [K.edge,K.edge,hb] at he
  exact add_right_cancel he

omit [Fintype E] in
private theorem Core.bound (K : Core T) (o : V) :
    Fintype.card K.S ≤ Fintype.card V := by
  have h := Fintype.card_le_of_injective _ (K.injective o)
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at h
  exact h

omit [Fintype E] in
private theorem Core.reaches (K : Core T) (o : V) (h : Fintype.card K.S = Fintype.card V) :
    Function.Surjective (K.encode o) :=
  ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨K.injective o,by rw [Fintype.card_fun,Fintype.card_fun,h]⟩).2


/-- An edgewise constant binary function must be globally constant.
This is the cut characterization of connectedness. -/
def Table.connected (T : Table V E) : Prop :=
  ∀ x : V → Bit, (∀ e, x (T.left e) = x (T.right e)) → ∀ u v, x u = x v

omit [Fintype E] in
private theorem Core.connected (K : Core T) (h : Fintype.card K.S = Fintype.card V)
    (x : V → Bit) (hx : ∀ i : K.S, T.answer x i = 0) (u v : V) : x u = x v := by
  obtain ⟨t,ht⟩ := K.reaches u h (fun k => x k + x u)
  have hb := congrFun ht u
  rw [K.base] at hb
  change (∑ i, t i) = x u + x u at hb
  rw [twice] at hb
  have zero : ∀ i, t i = 0 := by
    intro i
    have he := K.edge u t i
    rw [ht,hb,zero_mul,add_zero] at he
    rw [← he, Table.answer, add_add_add_comm, twice, add_zero]
    exact hx i
  have hv := congrFun ht v
  rw [← (same _ _), add_comm]
  change K.encode u t v = x v + x u at hv
  rw [← hv]
  simp [encode,combine,zero]

omit [Fintype E] in
private theorem Core.interpolate (K : Core T) (h : Fintype.card K.S = Fintype.card V)
    (x : V → Bit) (e : E) :
    T.fault x e = ∑ i : K.S, T.fault x i * T.fault (K.w i) e := by
  let t (i : K.S) := T.fault x i
  have ht : ∑ i, t i = 1 := K.parity x
  have he (j : K.S) : T.answer (K.combine t) j = T.answer x j := by
    rw [K.answer_at,ht,one_mul]
    exact toggle _ _
  have hf (j : K.S) : T.answer (fun v => K.combine t v + x v) j = 0 := by
    rw [Table.answer, add_add_add_comm]
    exact (same _ _).mpr (he j)
  have ha : T.answer (K.combine t) e = T.answer x e := by
    have hh := (same _ _).mpr (K.connected h _ hf (T.left e) (T.right e))
    rw [add_add_add_comm] at hh
    exact (same _ _).mp hh
  change T.answer x e + T.target e =
     ∑ i, t i * (T.answer (K.w i) e + T.target e)
  simp_rw [mul_add]
  rw [sum_add_distrib, ← K.answer_combine, ha, ← sum_mul, ht, one_mul]

omit [Fintype V] [Fintype E] [Fintype Ω] [DecidableEq V] in
private theorem Core.sum_bound (K : Core T) (x : Ω → V → Bit) (q : Ω) :
    1 ≤ ∑ i : K.S, T.miss (x q) i := by
  by_contra! hn
  have zero : (∑ i : K.S, T.miss (x q) i) = 0 := by omega
  have hz := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp zero
  apply K.conflict
  refine ⟨x q,fun i => (same _ _).mp ?_⟩
  simpa [Table.miss,Table.fault] using hz i (mem_univ _)

omit [Fintype V] [Fintype E] [DecidableEq V] in
private theorem Core.count (K : Core T) (x : Ω → V → Bit) :
    Fintype.card Ω ≤ ∑ i : K.S, T.failures x i := by
  have h := Finset.sum_le_sum (s := univ) (fun q _ => K.sum_bound x q)
  rw [sum_comm] at h
  simpa [Table.failures] using h

/-- Theorem 201.1, bound in counts. At least one prescribed answer fails
on at least 1/n of the native possibilities. -/
theorem sharp_bound (hn : 3 ≤ Fintype.card V)
    (hT : T.inconsistent) (x : Ω → V → Bit) :
    ∃ e, Fintype.card Ω ≤ Fintype.card V * T.failures x e := by
  obtain ⟨o⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨K⟩ := core_exists hT
  have hs : Nonempty K.S := by
    by_contra h
    exact K.conflict ⟨0,fun i => (h ⟨i⟩).elim⟩
  obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset K.S)
    (fun j => T.failures x j) univ_nonempty
  refine ⟨i, (K.count x).trans ?_⟩
  calc
    _ ≤ ∑ _j : K.S, T.failures x i := sum_le_sum hi
    _ = Fintype.card K.S * T.failures x i := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (K.bound o)

omit [Fintype E] in
private theorem Core.saturate (K : Core T) (hn : 3 ≤ Fintype.card V)
    (x : Ω → V → Bit) [Nonempty Ω]
    (hs : ∀ e, Fintype.card V * T.failures x e ≤ Fintype.card Ω) :
    Fintype.card K.S = Fintype.card V ∧
    (∀ i : K.S, Fintype.card V * T.failures x i = Fintype.card Ω) ∧
    ∀ q, (∑ i : K.S, T.miss (x q) i) = 1 := by
  obtain ⟨o⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have hm := Fintype.card_pos (α := Ω)
  have hle : Fintype.card V * (∑ i : K.S, T.failures x i) ≤
      Fintype.card K.S * Fintype.card Ω := by
    rw [mul_sum]
    simpa only [sum_const,card_univ,smul_eq_mul] using
      sum_le_sum (s := univ) (fun i : K.S => fun _ => hs i)
  have hsize : Fintype.card K.S = Fintype.card V := by
    apply le_antisymm (K.bound o)
    exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ (K.count x)).trans hle) hm
  have ht : (∑ i : K.S, T.failures x i) = Fintype.card Ω := by
    rw [hsize] at hle
    exact le_antisymm (Nat.le_of_mul_le_mul_left hle (by omega)) (K.count x)
  refine ⟨hsize,?_,?_⟩
  · have hu : (∑ i : K.S, Fintype.card V * T.failures x i) =
        ∑ _ : K.S, Fintype.card Ω := by rw [← mul_sum, ht]; simp only [sum_const,card_univ,smul_eq_mul,hsize]
    exact fun i => (sum_eq_sum_iff_of_le (fun (j : K.S) _ => hs j)).mp hu i (mem_univ _)
  · have hu : (∑ _ : Ω, (1 : ℕ)) = ∑ q, ∑ i : K.S, T.miss (x q) i := by
      rw [sum_comm (s := univ) (t := univ)]
      simpa [Table.failures] using ht.symm
    exact fun q => ((sum_eq_sum_iff_of_le (fun q _ => K.sum_bound x q)).mp
      hu q (mem_univ _)).symm


omit [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E] in
private theorem unique_one {A : Type} [Fintype A] [DecidableEq A] (f : A → ℕ)
    (hf : (∑ i, f i) = 1) : ∃ i, ∀ j, f j = if j = i then 1 else 0 := by
  have h : ∃ i, 1 ≤ f i := by
    by_contra! hn
    have ht : (∑ i, f i) = 0 := sum_eq_zero (fun i _ => by specialize hn i; omega)
    omega
  obtain ⟨i,hi⟩ := h
  have he : (∑ j, if j = i then 1 else 0 : ℕ) = ∑ j, f j := by simp [hf]
  have hl : ∀ j ∈ univ, (if j = i then 1 else 0) ≤ f j := by
    intro j _
    split
    · subst j; exact hi
    · exact Nat.zero_le _
  exact ⟨i,fun j => ((sum_eq_sum_iff_of_le hl).mp he j (mem_univ _)).symm⟩

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
private theorem bit_miss (x : V → Bit) (e : E) :
    ((T.miss x e : ℕ) : Bit) = T.fault x e := by
  rcases zero_or_one (T.fault x e) with h|h <;> simp [Table.miss,h]

omit [Fintype E] in
private theorem Core.transfer (K : Core T) (h : Fintype.card K.S = Fintype.card V)
    (y : V → Bit) (hm : (∑ i : K.S, T.miss y i) = 1) (e : E) :
    T.miss y e = ∑ i : K.S, T.miss y i * T.miss (K.w i) e := by
  obtain ⟨j,hj⟩ := unique_one _ hm
  have hbit (i : K.S) : T.fault y i = if i = j then 1 else 0 := by
    rw [← bit_miss, hj]; split <;> simp
  have hval : T.fault y e = T.fault (K.w j) e := by
    rw [K.interpolate h]
    simp_rw [hbit]
    simp [ite_mul]
  simp_rw [hj]
  rw [sum_eq_single_of_mem j (mem_univ _) (fun b _ hb => by rw [if_neg hb,zero_mul]), if_pos rfl,one_mul]
  simp only [Table.miss,hval]

omit [Fintype E] [Fintype V] [DecidableEq E] in
private theorem separates (e : E) : ∃ y, T.fault y e ≠ 0 := by
  by_cases ht : T.target e = 0
  · refine ⟨fun k => if k = T.left e then 1 else 0, ?_⟩
    simp [Table.fault, Table.answer, ht, (T.distinct e).symm]
  · exact ⟨0, by simpa [Table.fault,Table.answer] using ht⟩

omit [Fintype E] [Fintype V] [DecidableEq E] in
private theorem same_pair (e f : E) (h : ∀ y, T.fault y e = T.fault y f) :
    e = f := by
  have ht : T.target e = T.target f := by
    simpa [Table.fault, Table.answer] using h 0
  have ha (v : V) (hv : v = T.left e ∨ v = T.right e) :
      v = T.left f ∨ v = T.right f := by
    by_contra! hn
    have hh := h (fun k => if v = k then 1 else 0)
    rw [Table.fault,Table.fault,ht] at hh
    have he := add_right_cancel hh
    simp only [Table.answer,if_neg hn.1,if_neg hn.2,add_zero] at he
    rcases hv with hv | hv
    · simp [hv,T.distinct e] at he
    · simp [hv,(T.distinct e).symm] at he
  apply T.simple
  have hne := T.distinct e
  rcases ha _ (Or.inl rfl) with hl|hl <;> rcases ha _ (Or.inr rfl) with hr|hr
  · exact (hne (hl.trans hr.symm)).elim
  · exact Or.inl ⟨hl,hr⟩
  · exact Or.inr ⟨hl,hr⟩
  · exact (hne (hl.trans hr.symm)).elim

private theorem Core.no_extra (K : Core T) (h : Fintype.card K.S = Fintype.card V)
    (x : Ω → V → Bit) [Nonempty Ω]
    (hs : ∀ e, Fintype.card V * T.failures x e ≤ Fintype.card Ω)
    (hsat : ∀ i : K.S, Fintype.card V * T.failures x i = Fintype.card Ω)
    (hu : ∀ q, (∑ i : K.S, T.miss (x q) i) = 1) : K.S = univ := by
  apply eq_univ_of_forall
  intro e
  have ht : Fintype.card V * T.failures x e =
      Fintype.card Ω * ∑ i : K.S, T.miss (K.w i) e := by
    unfold Table.failures
    simp_rw [fun q => K.transfer h (x q) (hu q) e]
    rw [sum_comm, mul_sum, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← sum_mul, ← mul_assoc, show Fintype.card V *
      (∑ q, T.miss (x q) i) = Fintype.card Ω from hsat i]
  have hle : ∑ i : K.S, T.miss (K.w i) e ≤ 1 := by
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := Ω))
    rw [← ht,mul_one]
    exact hs e
  have hpos : (∑ i : K.S, T.miss (K.w i) e) ≠ 0 := by
    intro heq
    have hz := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp heq
    have hzero (i : K.S) : T.fault (K.w i) e = 0 := by
      rw [← bit_miss, hz i (mem_univ _), Nat.cast_zero]
    obtain ⟨y,hy⟩ := separates (T := T) e
    apply hy
    rw [K.interpolate h]
    simp [hzero]
  obtain ⟨j,hj⟩ := unique_one (fun i : K.S => T.miss (K.w i) e) (le_antisymm hle (Nat.one_le_iff_ne_zero.mpr hpos))
  have hbit (i : K.S) : T.fault (K.w i) e = if i = j then 1 else 0 := by
    rw [← bit_miss,hj]
    split <;> simp
  have he : e = (j : E) := by
    apply same_pair (T := T)
    intro y
    rw [K.interpolate h]
    simp_rw [hbit]
    simp [mul_ite]
  exact he.symm ▸ j.property


/-- The number of times vertex v occurs as an endpoint. -/
def Table.degree (T : Table V E) (v : V) : ℕ :=
  ∑ e, ((if T.left e = v then 1 else 0) + (if T.right e = v then 1 else 0))

/-- A simple, connected, 2-regular graph on all the marks. -/
def Table.isCycle (T : Table V E) : Prop :=
  T.connected ∧ ∀ v, T.degree v = 2

omit [Fintype V] [DecidableEq V] in
private theorem Core.to_univ {R : Type} [AddCommMonoid R]
    (K : Core T) (hu : K.S = univ) (g : E → R) :
    (∑ i : K.S, g i) = ∑ e, g e := by
  rw [univ_eq_attach, sum_attach, hu]

omit [Fintype V] [DecidableEq V] in
private theorem Core.even (K : Core T) (hu : K.S = univ) (x : V → Bit) :
    ∑ e, T.answer x e = 0 := by
  have h1 := K.parity x
  have h0 := K.parity 0
  rw [K.to_univ hu (T.fault x)] at h1
  rw [K.to_univ hu (T.fault 0)] at h0
  simp only [Table.fault,Table.answer,Pi.zero_apply,add_zero,zero_add] at h0
  simp only [Table.fault,sum_add_distrib,h0] at h1
  exact add_right_cancel (h1.trans (zero_add _).symm)

private theorem Core.mindeg (K : Core T) (h : Fintype.card K.S = Fintype.card V)
    (hu : K.S = univ) (hn : 3 ≤ Fintype.card V) (v : V) : 2 ≤ T.degree v := by
  let y (i : V) : Bit := if i = v then 1 else 0
  have hz : (T.degree v : Bit) = 0 := by
    rw [← K.even hu y]
    simp [Table.degree,Table.answer,y]
  have hp : T.degree v ≠ 0 := by
    intro hd
    unfold Table.degree at hd
    have hf := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hd
    have hy (i : K.S) : T.answer y i = 0 := by
      have hi := hf i (mem_univ _)
      obtain ⟨ha,hb⟩ := Nat.add_eq_zero.mp hi
      simp at ha hb
      simp [Table.answer,y,ha,hb]
    obtain ⟨w,hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
    have hw' := K.connected h y hy w v
    simp [y,hw] at hw'
  have hn1 : T.degree v ≠ 1 := by intro h1; rw [h1,Nat.cast_one] at hz; contradiction
  omega

private theorem Core.degree_two (K : Core T) (h : Fintype.card K.S = Fintype.card V)
    (hu : K.S = univ) (hn : 3 ≤ Fintype.card V) (v : V) : T.degree v = 2 := by
  have he : Fintype.card E = Fintype.card V := by simpa [hu] using h
  have hs : (∑ _ : V, (2 : ℕ)) = ∑ i : V, T.degree i := by
    unfold Table.degree
    rw [sum_comm (s := univ) (t := univ)]
    simp_rw [sum_add_distrib]
    simp [he,mul_two]
  exact ((sum_eq_sum_iff_of_le (fun u _ => K.mindeg h hu hn u)).mp hs v (mem_univ _)).symm

/-- Theorem 201.1, equality. If each proposed answer fails on at most 1/n
of all possibilities, incompatibility forces all n marks into one cycle.
Every native possibility has one failure, with equal positive multiplicity at
each edge. The final assertion gives the unique relative assignment per edge. -/
theorem saturation [Nonempty Ω] (hn : 3 ≤ Fintype.card V)
    (hT : T.inconsistent) (x : Ω → V → Bit)
    (hs : ∀ e, Fintype.card V * T.failures x e ≤ Fintype.card Ω) :
    T.isCycle ∧ Fintype.card E = Fintype.card V ∧
    (∀ q, (∑ e, T.miss (x q) e) = 1) ∧
    (∀ e, Fintype.card V * T.failures x e = Fintype.card Ω) ∧
    (∀ e, ∃ q, T.fault (x q) e = 1) ∧
    (∀ y z, (∀ e, T.fault y e = T.fault z e) →
      ∀ i j, y i + y j = z i + z j) := by
  obtain ⟨K⟩ := core_exists hT
  obtain ⟨h,hsat,hone⟩ := K.saturate hn x hs
  have hu := K.no_extra h x hs hsat hone
  have hconn : T.connected := by
    intro y hy
    exact K.connected h y (fun i => (same _ _).mpr (hy i))
  have hedges : ∀ e, Fintype.card V * T.failures x e = Fintype.card Ω :=
    fun e => hsat ⟨e,by rw [hu]; exact mem_univ e⟩
  refine ⟨⟨hconn,K.degree_two h hu hn⟩, by simpa [hu] using h, ?_, hedges, ?_, ?_⟩
  · intro q
    rw [← K.to_univ hu]
    exact hone q
  · intro e
    by_contra! hh
    have hz (q : Ω) : T.fault (x q) e = 0 := (zero_or_one _).resolve_right (hh q)
    have hm := hedges e
    simp [Table.failures,Table.miss,hz] at hm
    exact (Nat.ne_of_gt (Fintype.card_pos (α := Ω))) hm.symm
  · intro y z hyz i j
    have hc (e : E) : y (T.left e) + z (T.left e) = y (T.right e) + z (T.right e) := by
      apply (same _ _).mp
      rw [add_add_add_comm]
      exact (same _ _).mpr (add_right_cancel (hyz e))
    have hv := hconn (fun k => y k + z k) hc i j
    apply (same _ _).mp
    rw [add_add_add_comm]
    exact (same _ _).mpr hv


/-- All pair answers coincide. This forgets only a global color reversal. -/
def Relative (y z : V → Bit) : Prop :=
  ∀ u v, y u + y v = z u + z v

/-- Membership in the family of relative readings presented by x. -/
def Admitted (x : Ω → V → Bit) (y : V → Bit) : Prop :=
  ∃ q, Relative y (x q)

/-- The unique exceptional pair of a reading is e. -/
def Table.atPlace (T : Table V E) (y : V → Bit) (e : E) : Prop :=
  ∀ j, T.fault y j = if j = e then 1 else 0

/-- Pairs incident to mark v. -/
def Table.star (T : Table V E) (v : V) : Finset E :=
  univ.filter (fun e => T.left e = v ∨ T.right e = v)

def flip (v : V) (y : V → Bit) : V → Bit := fun w =>
  y w + (if w = v then 1 else 0)

/-- Two readings become equal upon deletion of v. -/
def Hide (v : V) (y z : V → Bit) : Prop :=
  ∀ i j, i ≠ v → j ≠ v → y i + y j = z i + z j

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
private theorem relative_fault {y z : V → Bit} (h : Relative y z) (e : E) :
    T.fault y e = T.fault z e :=
  congrArg (· + T.target e) (h (T.left e) (T.right e))

omit [Fintype V] [DecidableEq E] in
theorem card_star (v : V) : (T.star v).card = T.degree v := by
  rw [Table.star,Table.degree]
  have h := Finset.sum_boole (α := ℕ) (fun e => T.left e = v ∨ T.right e = v) univ
  simp only [Nat.cast_id] at h
  rw [← h]
  apply sum_congr rfl
  intro e _
  by_cases h1 : T.left e = v
  · have h2 : T.right e ≠ v := fun h2 => (T.distinct e) (h1.trans h2.symm)
    simp [h1,h2]
  · simp [h1]

omit [Fintype V] in
theorem fault_flip (v : V) (y : V → Bit) (e : E) :
    T.fault (flip v y) e = T.fault y e + (if e ∈ T.star v then 1 else 0) := by
  simp only [Table.fault, Table.answer, flip, Table.star,mem_filter,mem_univ,true_and]
  by_cases h1 : T.left e = v
  · have h2 : T.right e ≠ v := fun h2 => (T.distinct e) (h1.trans h2.symm)
    simp [h1,h2]
    ring
  · simp [h1]
    ring

omit [Fintype V] [DecidableEq V] in
private theorem atPlace_of_total {y : V → Bit} (h : (∑ e, T.miss y e) = 1) :
    ∃ e, T.atPlace y e := by
  obtain ⟨e,he⟩ := unique_one _ h
  refine ⟨e,fun j => ?_⟩
  rw [← bit_miss,he]
  split <;> simp

/-- Saturation determines the entire relative support. Each exceptional edge
occurs, and occupying one edge is necessary and sufficient for admission. -/
theorem admitted_iff [Nonempty Ω] (hn : 3 ≤ Fintype.card V)
    (hT : T.inconsistent) (x : Ω → V → Bit)
    (hs : ∀ e, Fintype.card V * T.failures x e ≤ Fintype.card Ω) :
    (∀ e, ∃ q, T.atPlace (x q) e) ∧
    (∀ y, Admitted x y ↔ ∃ e, T.atPlace y e) := by
  obtain ⟨_, _, hrow, _, hcover, hrel⟩ := saturation hn hT x hs
  have occ (e : E) : ∃ q, T.atPlace (x q) e := by
    obtain ⟨q,hq⟩ := hcover e
    obtain ⟨j,hj⟩ := atPlace_of_total (hrow q)
    have he : e = j := by
      by_contra hne
      have h := hj e
      rw [if_neg hne,hq] at h
      contradiction
    exact ⟨q,he.symm ▸ hj⟩
  refine ⟨occ, fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨q,hq⟩
    obtain ⟨j,hj⟩ := atPlace_of_total (hrow q)
    exact ⟨j,fun i => (relative_fault hq i).trans (hj i)⟩
  · rintro ⟨e,he⟩
    obtain ⟨q,hq⟩ := occ e
    exact ⟨q,hrel _ _ (fun i => (he i).trans (hq i).symm)⟩

omit [Fintype V] in
private theorem two_incident {v : V} {e f : E}
    (hdeg : T.degree v = 2) (hne : e ≠ f)
    (he : e ∈ T.star v) (hf : f ∈ T.star v) : T.star v = {e,f} := by
  symm
  apply eq_of_subset_of_card_le
  · intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact he
    · exact hf
  · rw [card_pair hne,card_star,hdeg]

omit [Fintype V] in
private theorem flip_place {v : V} {y : V → Bit} {e f : E}
    (hd : T.degree v = 2) (he : T.atPlace y e) :
    T.atPlace (flip v y) f ↔ e ≠ f ∧ T.star v = {e,f} := by
  constructor
  · intro hf
    have hne : e ≠ f := by
      intro h
      subst f
      obtain ⟨j,hj,_⟩ := exists_mem_ne (show 1 < (T.star v).card by
        rw [card_star,hd]; decide) e
      have h := (hf j).trans (he j).symm
      rw [fault_flip, if_pos hj] at h
      exact one_ne_zero (add_left_cancel (h.trans (add_zero _).symm))
    refine ⟨hne,two_incident hd hne ?_ ?_⟩
    · by_contra h
      have he' := hf e
      rw [fault_flip, if_neg h, he, if_pos rfl, if_neg hne,add_zero] at he'
      contradiction
    · by_contra h
      have hf' := hf f
      rw [fault_flip, if_neg h, he, if_neg (Ne.symm hne), if_pos rfl,add_zero] at hf'
      contradiction
  · rintro ⟨hne,hs⟩ j
    rw [fault_flip, he, hs]
    by_cases hj : j = e
    · subst j
      simp [hne,twice]
    · simp [hj]


/-- Theorems 201.1–2. A single flip produces an admitted relative reading
precisely at one of the two endpoints of the current exceptional pair. Its
new location is the other edge incident to the flipped mark. -/
theorem elementary [Nonempty Ω] (hn : 3 ≤ Fintype.card V)
    (hT : T.inconsistent) (x : Ω → V → Bit)
    (hs : ∀ e, Fintype.card V * T.failures x e ≤ Fintype.card Ω)
    {y : V → Bit} {e : E} (he : T.atPlace y e) (v : V) :
    (Admitted x (flip v y) ↔ T.left e = v ∨ T.right e = v) ∧
    (∀ f, T.atPlace (flip v y) f ↔ e ≠ f ∧ T.star v = {e,f}) := by
  have hd := (saturation hn hT x hs).1.2 v
  have hm := (admitted_iff hn hT x hs).2 (flip v y)
  refine ⟨?_,fun _ => flip_place hd he⟩
  have hstar : e ∈ T.star v ↔ T.left e = v ∨ T.right e = v := by
    simp [Table.star]
  rw [hm, ← hstar]
  constructor
  · rintro ⟨f,hf⟩
    rw [((flip_place hd he).mp hf).2]
    exact mem_insert_self _ _
  · intro h
    obtain ⟨f,hf,hne⟩ := exists_mem_ne (show 1 < (T.star v).card by
      rw [card_star,hd]; decide) e
    exact ⟨f,(flip_place hd he).mpr ⟨hne.symm,two_incident hd hne.symm h hf⟩⟩

/-- The graph-based test for two positions to become equal on hiding v.
No indexing of marks or prior choice of neighborhood is used. -/
theorem hide_iff [Nonempty Ω] (hn : 3 ≤ Fintype.card V)
    (hT : T.inconsistent) (x : Ω → V → Bit)
    (hs : ∀ e, Fintype.card V * T.failures x e ≤ Fintype.card Ω)
    {y z : V → Bit} {e f : E} (he : T.atPlace y e) (hf : T.atPlace z f)
    (hne : e ≠ f) (v : V) :
    Hide v y z ↔ T.star v = {e,f} := by
  obtain ⟨hc, _, _, _, _, hrel⟩ := saturation hn hT x hs
  constructor
  · intro h
    have hh (j : E) (hj : j ∉ T.star v) : T.fault y j = T.fault z j := by
      simp [Table.star] at hj
      exact congrArg (· + T.target j) (h _ _ hj.1 hj.2)
    apply two_incident (hc.2 v) hne
    · by_contra hmem
      have heq := hh _ hmem
      rw [he,hf,if_pos rfl,if_neg hne] at heq
      contradiction
    · by_contra hmem
      have heq := hh _ hmem
      rw [he,hf,if_neg hne.symm,if_pos rfl] at heq
      contradiction
  · intro h
    have hg : T.atPlace (flip v y) f := (flip_place (hc.2 v) he).mpr ⟨hne,h⟩
    intro i j hi hj
    have heq := hrel (flip v y) z (fun k => (hg k).trans (hf k).symm) i j
    simpa [flip,hi,hj] using heq

/-- Every vertex has exactly two incident positions. The two positions
are both attained by actual members of the possibility family. -/
theorem hidden_pair [Nonempty Ω] (hn : 3 ≤ Fintype.card V)
    (hT : T.inconsistent) (x : Ω → V → Bit)
    (hs : ∀ e, Fintype.card V * T.failures x e ≤ Fintype.card Ω)
    (v : V) :
    ∃ e f q r, e ≠ f ∧ T.atPlace (x q) e ∧ T.atPlace (x r) f ∧
      Hide v (x q) (x r) ∧ T.star v = {e,f} := by
  have hd := (saturation hn hT x hs).1.2 v
  obtain ⟨e,f,hne,h⟩ := card_eq_two.mp ((card_star v).trans hd)
  have hcov := (admitted_iff hn hT x hs).1
  obtain ⟨q,hq⟩ := hcov e
  obtain ⟨r,hr⟩ := hcov f
  exact ⟨e,f,q,r,hne,hq,hr,(hide_iff hn hT x hs hq hr hne v).mpr h,h⟩


/-- The two permissible single-mark changes yield distinct relative readings.
For n ≥ 3 the two flipped words differ on exactly two of at least three marks. -/
theorem two_neighbors [Nonempty Ω] (hn : 3 ≤ Fintype.card V)
    (hT : T.inconsistent) (x : Ω → V → Bit)
    (hs : ∀ e, Fintype.card V * T.failures x e ≤ Fintype.card Ω)
    {y : V → Bit} {e : E} (he : T.atPlace y e) :
    Admitted x (flip (T.left e) y) ∧ Admitted x (flip (T.right e) y) ∧
    ¬Relative (flip (T.left e) y) (flip (T.right e) y) := by
  refine ⟨(elementary hn hT x hs he _).1.mpr (Or.inl rfl),
    (elementary hn hT x hs he _).1.mpr (Or.inr rfl), ?_⟩
  have h : ∃ v : V, v ∉ ({T.left e,T.right e} : Finset V) := by
    by_contra! h
    have hc := eq_univ_of_forall h
    have hd := congrArg Finset.card hc
    rw [card_pair (T.distinct e), card_univ] at hd
    omega
  obtain ⟨v,hv⟩ := h
  simp at hv
  intro hall
  have heq := hall (T.left e) v
  simp [flip,T.distinct e,hv.1,hv.2] at heq

/-- A fractional version of the same sharp bound. The counts are exact
and the lower bound on the success share may be any rational number. -/
theorem sharp_fraction [Nonempty Ω] (hn : 3 ≤ Fintype.card V)
    (hT : T.inconsistent) (x : Ω → V → Bit) {p : ℚ}
    (hp : ∀ e, p ≤ 1 - (T.failures x e : ℚ) / Fintype.card Ω) :
    p ≤ 1 - 1 / (Fintype.card V : ℚ) := by
  obtain ⟨e,he⟩ := sharp_bound hn hT x
  apply (hp e).trans
  apply sub_le_sub_left
  have hV : (0:ℚ) < Fintype.card V := by
    exact_mod_cast (show 0 < Fintype.card V by omega)
  have hΩ : (0:ℚ) < Fintype.card Ω := by exact_mod_cast (Fintype.card_pos (α := Ω))
  apply (div_le_div_iff₀ hV hΩ).mpr
  rw [one_mul,mul_comm]
  exact_mod_cast he

end R2D201.Conflict

