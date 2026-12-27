import R2D216.Discovery

/-! The six-type comparison on 2m places. A private extension of a minimal
    forbidden request is a full row containing that request and no other
    minimal forbidden request. -/

namespace R2D216.Discovery.Counts

def minimalForbidden (p : Counts) (m : Nat) : Prop :=
  p.width ≤ 2 * m ∧ p.K = 2 * m + 2 ∧
  (p.a = 0 ∨ p.f = 0) ∧ (p.c = 0 ∨ p.d = 0) ∧
  (p.b = 0 ∨ p.b % 2 = 1) ∧ (p.e = 0 ∨ p.e % 2 = 1)

variable {p q r : Counts} {m : Nat}

private theorem one_more (hc : q.covers p) (hw : p.width < q.width) :
    ∃ w : Counts, w.covers p ∧ q.covers w ∧ w.width = p.width + 1 := by
  unfold covers at hc
  unfold width at hw
  by_cases ha : p.a < q.a
  · exact ⟨{p with a := p.a + 1}, by simp only [covers, width]; omega⟩
  by_cases hb : p.b < q.b
  · exact ⟨{p with b := p.b + 1}, by simp only [covers, width]; omega⟩
  by_cases hc' : p.c < q.c
  · exact ⟨{p with c := p.c + 1}, by simp only [covers, width]; omega⟩
  by_cases hd : p.d < q.d
  · exact ⟨{p with d := p.d + 1}, by simp only [covers, width]; omega⟩
  by_cases he : p.e < q.e
  · exact ⟨{p with e := p.e + 1}, by simp only [covers, width]; omega⟩
  exact ⟨{p with f := p.f + 1}, by simp only [covers, width]; omega⟩

private theorem between (hc : q.covers p) (n : Nat)
    (lo : p.width ≤ n) (hi : n ≤ q.width) :
    ∃ w : Counts, w.covers p ∧ q.covers w ∧ w.width = n := by
  induction lo with
  | refl => exact ⟨p, by unfold covers; omega, hc, rfl⟩
  | @step n _ ih =>
    obtain ⟨w, hwp, hqw, hw⟩ := ih (by omega)
    obtain ⟨v, hvw, hqv, hv⟩ := one_more hqw (by omega)
    exact ⟨v, by unfold covers at hvw hwp ⊢; omega, hqv, by omega⟩

private def up (x : Nat) := x + x % 2

/-- Opposite counts stay strictly below a positive maximum. B and E may
    round upwards without increasing the number of required pairs. -/
private def cap (p : Counts) : Counts :=
  ⟨p.a + (p.f - 1), up p.b, p.c + (p.d - 1), p.d + (p.c - 1),
   up p.e, p.f + (p.a - 1)⟩

private theorem cap_size (hp : p.minimalForbidden m) :
    (cap p).covers p ∧ 2 * m ≤ (cap p).width := by
  obtain ⟨_, hk, haf, hcd, _, _⟩ := hp
  have bound (x y : Nat) (h : x = 0 ∨ y = 0) :
      2 * max x y ≤ x + (y - 1) + (y + (x - 1)) + 1 := by omega
  have h₁ := bound _ _ haf
  have h₂ := bound _ _ hcd
  clear haf hcd
  simp only [K, L] at hk
  simp only [cap, covers, width, up]
  omega

private theorem K_parts (h : q.covers p) (hk : p.K = q.K) :
    max p.a p.f = max q.a q.f ∧ max p.c p.d = max q.c q.d ∧
    up p.b = up q.b ∧ up p.e = up q.e := by
  have le (x y : Nat) (h : x ≤ y) : up x ≤ up y := by unfold up; omega
  obtain ⟨ha, hb, hc, hd, he, hf⟩ := h
  have h₁ : max p.a p.f ≤ max q.a q.f := by omega
  have h₂ : max p.c p.d ≤ max q.c q.d := by omega
  have h₃ := le _ _ hb
  have h₄ := le _ _ he
  clear ha hb hc hd he hf
  unfold K L at hk
  unfold up at *
  omega

private theorem K_between (hp : p.minimalForbidden m)
    (hlo : q.covers p) (hhi : (cap p).covers q) : q.K = p.K := by
  have same (x y u v : Nat) (h : x = 0 ∨ y = 0)
      (hx : x ≤ u) (hy : y ≤ v) (hu : u ≤ x + (y - 1))
      (hv : v ≤ y + (x - 1)) : max u v = max x y := by omega
  have round (x u : Nat) (hx : x ≤ u) (hu : u ≤ up x) :
      up u = up x := by unfold up at *; omega
  obtain ⟨_, _, haf, hcd, _, _⟩ := hp
  obtain ⟨a, b, c, d, e, f⟩ := hlo
  obtain ⟨a', b', c', d', e', f'⟩ := hhi
  have k₁ := same _ _ _ _ haf a f a' f'
  have k₂ := same _ _ _ _ hcd c d c' d'
  have k₃ := round _ _ b b'
  have k₄ := round _ _ e e'
  clear a b c d e f a' b' c' d' e' f' haf hcd
  unfold K L
  unfold up at *
  omega

private theorem unique_under_cap (hp : p.minimalForbidden m)
    (hr : r.minimalForbidden m) (h : (cap p).covers r)
    (h₁ : max r.a r.f = max p.a p.f) (h₂ : max r.c r.d = max p.c p.d)
    (h₃ : up r.b = up p.b) (h₄ : up r.e = up p.e) : r = p := by
  have unlike (x y u v : Nat) (hx : x = 0 ∨ y = 0) (hu : u = 0 ∨ v = 0)
      (h₁ : u ≤ x + (y - 1)) (h₂ : v ≤ y + (x - 1))
      (h₃ : max u v = max x y) : u = x ∧ v = y := by omega
  have self (x u : Nat) (hx : x = 0 ∨ x % 2 = 1) (hu : u = 0 ∨ u % 2 = 1)
      (he : up u = up x) : u = x := by unfold up at he; omega
  obtain ⟨_, _, af, cd, b, e⟩ := hp
  obtain ⟨_, _, af', cd', b', e'⟩ := hr
  obtain ⟨ha, _, hc, hd, _, hf⟩ := h
  obtain ⟨ea, ef⟩ := unlike _ _ _ _ af af' ha hf h₁
  obtain ⟨ec, ed⟩ := unlike _ _ _ _ cd cd' hc hd h₂
  have eb := self _ _ b b' h₃
  have ee := self _ _ e e' h₄
  change Counts.mk r.a r.b r.c r.d r.e r.f = p
  rw [ea, eb, ec, ed, ee, ef]

theorem private_extension (hp : p.minimalForbidden m) :
    ∃ q : Counts, q.width = 2 * m ∧ q.covers p ∧ q.K = 2 * m + 2 ∧
      ∀ r : Counts, r.minimalForbidden m → q.covers r → r = p := by
  obtain ⟨hc, hw⟩ := cap_size hp
  obtain ⟨q, hlo, hhi, hq⟩ := between hc _ hp.1 hw
  have hk := K_between hp hlo hhi
  refine ⟨q, hq, hlo, hk.trans hp.2.1, ?_⟩
  intro r hr hqr
  have hpr : (cap p).covers r := by unfold covers at hhi hqr ⊢; omega
  obtain ⟨a, b, c, d⟩ := K_parts hlo hk.symm
  obtain ⟨a', b', c', d'⟩ := K_parts hqr (hr.2.1.trans (hk.trans hp.2.1).symm)
  exact unique_under_cap hp hr hpr (a'.trans a.symm) (b'.trans b.symm)
    (c'.trans c.symm) (d'.trans d.symm)

private theorem reduce (hw : p.width ≤ 2 * m) (hk : 2 * m < p.K)
    (hmin : ∀ r : Counts, p.covers r → r.width < p.width → r.K ≤ 2 * m) :
    p.minimalForbidden m := by
  have da (h : 0 < p.a) : ({p with a := p.a - 1} : Counts).K ≤ 2 * m :=
    hmin _ (by simp only [covers]; omega) (by simp only [width]; omega)
  have db (h : 0 < p.b) : ({p with b := p.b - 1} : Counts).K ≤ 2 * m :=
    hmin _ (by simp only [covers]; omega) (by simp only [width]; omega)
  have dc (h : 0 < p.c) : ({p with c := p.c - 1} : Counts).K ≤ 2 * m :=
    hmin _ (by simp only [covers]; omega) (by simp only [width]; omega)
  have dd (h : 0 < p.d) : ({p with d := p.d - 1} : Counts).K ≤ 2 * m :=
    hmin _ (by simp only [covers]; omega) (by simp only [width]; omega)
  have de (h : 0 < p.e) : ({p with e := p.e - 1} : Counts).K ≤ 2 * m :=
    hmin _ (by simp only [covers]; omega) (by simp only [width]; omega)
  have df (h : 0 < p.f) : ({p with f := p.f - 1} : Counts).K ≤ 2 * m :=
    hmin _ (by simp only [covers]; omega) (by simp only [width]; omega)
  refine ⟨hw, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [K, L] at hk ⊢
    by_cases a : 0 < p.a
    · specialize da a
      simp only [K, L] at da
      omega
    by_cases b : 0 < p.b
    · specialize db b
      simp only [K, L] at db
      omega
    by_cases c : 0 < p.c
    · specialize dc c
      simp only [K, L] at dc
      omega
    by_cases d : 0 < p.d
    · specialize dd d
      simp only [K, L] at dd
      omega
    by_cases e : 0 < p.e
    · specialize de e
      simp only [K, L] at de
      omega
    by_cases f : 0 < p.f
    · specialize df f
      simp only [K, L] at df
      omega
    omega
  · by_cases a : p.a = 0
    · exact .inl a
    by_cases f : p.f = 0
    · exact .inr f
    specialize da (by omega)
    specialize df (by omega)
    simp only [K, L] at hk da df
    omega
  · by_cases c : p.c = 0
    · exact .inl c
    by_cases d : p.d = 0
    · exact .inr d
    specialize dc (by omega)
    specialize dd (by omega)
    simp only [K, L] at hk dc dd
    omega
  · by_cases b : p.b = 0
    · exact .inl b
    specialize db (by omega)
    simp only [K, L] at hk db
    omega
  · by_cases e : p.e = 0
    · exact .inl e
    specialize de (by omega)
    simp only [K, L] at hk de
    omega

/-- Every infeasible prescription of legal width contains a minimal obstruction. -/
theorem contains_minimal {p : Counts} {m : Nat} (hw : p.width ≤ 2 * m) (hf : ¬p.fits paired (2 * m)) :
    ∃ r : Counts, r.minimalForbidden m ∧ p.covers r := by
  rw [paired_iff] at hf
  by_cases h : ∃ r : Counts, p.covers r ∧ r.width < p.width ∧ 2 * m < r.K
  · obtain ⟨r, hr, hlt, hbad⟩ := h
    obtain ⟨w, hm, hsub⟩ := contains_minimal (p := r) (m := m)
      (by omega) (by rw [paired_iff]; omega)
    exact ⟨w, hm, by unfold covers at hr hsub ⊢; omega⟩
  · refine ⟨p, reduce hw (by omega) ?_, by unfold covers; omega⟩
    intro r hr hlt
    exact Nat.le_of_not_gt fun hbad => h ⟨r, hr, hlt, hbad⟩
termination_by p.width

/-- Any forbidden query that detects this extra row has to contain p. -/
theorem private_test (hp : p.minimalForbidden m) :
    ∃ q : Counts, q.width = 2 * m ∧ q.covers p ∧ q.K = 2 * m + 2 ∧
      ∀ r : Counts, ¬r.fits paired (2 * m) → q.covers r → r.covers p := by
  obtain ⟨q, hw, hqp, hk, hu⟩ := private_extension hp
  refine ⟨q, hw, hqp, hk, ?_⟩
  intro r hf hqr
  have hr : r.width ≤ 2 * m := by
    unfold width at hw ⊢
    unfold covers at hqr
    omega
  obtain ⟨s, hs, hrs⟩ := contains_minimal hr hf
  have hqs : q.covers s := by unfold covers at hqr hrs ⊢; omega
  exact hu s hs hqs ▸ hrs

/-- The normal form describes exactly the inclusion-minimal refusals. -/
theorem minimalForbidden_iff :
    p.minimalForbidden m ↔
    p.width ≤ 2 * m ∧ ¬p.fits paired (2 * m) ∧
      ∀ r : Counts, p.covers r → ¬r.fits paired (2 * m) → r = p := by
  constructor
  · intro hp
    obtain ⟨q, _, hqp, _, htest⟩ := private_test hp
    have hk := hp.2.1
    refine ⟨hp.1, by rw [paired_iff]; omega, ?_⟩
    intro r hpr hf
    have hqr : q.covers r := by unfold covers at hqp hpr ⊢; omega
    have hrp := htest r hf hqr
    cases r
    cases p
    simp only [covers, Counts.mk.injEq] at hpr hrp ⊢
    omega
  · rintro ⟨hw, hf, hu⟩
    rw [paired_iff] at hf
    refine reduce hw (by omega) ?_
    intro r hpr hlt
    apply Nat.le_of_not_gt
    intro hk
    have heq := hu r hpr (by rw [paired_iff]; omega)
    exact (Nat.ne_of_lt hlt) (congrArg width heq)

end R2D216.Discovery.Counts
