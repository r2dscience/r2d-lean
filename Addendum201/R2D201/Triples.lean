import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# 201.5. What can be inferred from missing triple patterns?
Every pair of comparisons against a common reference omits a joint
answer. A nonsingular full pair table then forces a chain of normalized
column supports. All counts here concern possible readings.
-/
namespace R2D201.Triples

open Finset Matrix
variable {I Q : Type} [Fintype I] [DecidableEq I] [Fintype Q]
variable (X : Matrix I Q ℚ)

def Missing : Prop :=
  ∀ a i j : I, ∃ s t : ℚ, s^2 = 1 ∧ t^2 = 1 ∧
    ∀ q, X a q * X i q ≠ s ∨ X a q * X j q ≠ t

def profile (a : I) (S : Finset I) (q : Q) :=
  S.filter (fun i => X a q * X i q = -1)

def rows (a : I) (S : Finset I) := univ.image (profile X a S)

theorem sign_dichotomy {x : ℚ} (hx : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (show x ^ 2 = (1:ℚ)^2 by simpa using hx)

omit [Fintype I] [DecidableEq I] [Fintype Q] in
theorem rel_sq (hx : ∀ i q, X i q ^ 2 = 1) (a i : I) (q : Q) :
    (X a q * X i q)^2 = 1 := by rw [mul_pow, hx, hx, one_mul]

omit [Fintype I] [Fintype Q] in
theorem profile_value (hx : ∀ i q, X i q ^ 2 = 1) {a i : I} {q : Q}
    {S : Finset I} (hi : i ∈ S) :
    X a q * X i q = (if i ∈ profile X a S q then (-1:ℚ) else 1) := by
  simp only [profile,mem_filter,hi,true_and]
  split
  · assumption
  · exact (sign_dichotomy (rel_sq X hx a i q)).resolve_right (by assumption)

omit [Fintype I] [Fintype Q] in
theorem agree (hx : ∀ i q, X i q ^ 2 = 1) {a i : I} {p q : Q}
    {S : Finset I} (h : profile X a S p = profile X a S q) (hi : i ∈ S) :
    X a p * X i p = X a q * X i q := by
  rw [profile_value X hx (q:=p) hi,profile_value X hx (q:=q) hi,h]

omit [Fintype I] in
/-- Two different old readings cannot both admit both new answers. -/
theorem one_split (hx : ∀ i q, X i q ^ 2 = 1) (h : Missing X)
    (a i : I) (S : Finset I) :
    ((univ.filter (fun q => X a q * X i q = 1)).image (profile X a S) ∩
      (univ.filter (fun q => X a q * X i q = -1)).image (profile X a S)).card ≤ 1 := by
  apply card_le_one.mpr
  intro A ha B hb
  have both (C : Finset I)
      (hc : C ∈ (univ.filter (fun q => X a q * X i q = 1)).image (profile X a S) ∩
          (univ.filter (fun q => X a q * X i q = -1)).image (profile X a S))
      (s : ℚ) (hs : s^2 = 1) :
      ∃ q, X a q * X i q = s ∧ profile X a S q = C := by
    rcases sign_dichotomy hs with rfl|rfl
    · obtain ⟨q,hq,hq'⟩ := mem_image.mp (mem_inter.mp hc).1
      exact ⟨q,(mem_filter.mp hq).2,hq'⟩
    · obtain ⟨q,hq,hq'⟩ := mem_image.mp (mem_inter.mp hc).2
      exact ⟨q,(mem_filter.mp hq).2,hq'⟩
  ext j
  obtain ⟨s,t,hs,ht,H⟩ := h a i j
  obtain ⟨p,hp,rfl⟩ := both A ha s hs
  obtain ⟨q,hq,rfl⟩ := both B hb s hs
  have eq : X a p * X j p = X a q * X j q := by
    have hp' := (H p).resolve_left (not_not.mpr hp)
    have hq' := (H q).resolve_left (not_not.mpr hq)
    rcases sign_dichotomy (rel_sq X hx a j p) with h1|h1 <;>
      rcases sign_dichotomy (rel_sq X hx a j q) with h2|h2 <;>
        rcases sign_dichotomy ht with h3|h3 <;> first | exact (hp' (h1.trans h3.symm)).elim | exact (hq' (h2.trans h3.symm)).elim | exact h1.trans h2.symm
  simp [profile,eq]

omit [Fintype I] in
theorem insertion_bound (hx : ∀ i q, X i q ^ 2 = 1) (h : Missing X)
    (a i : I) (S : Finset I) :
    (rows X a (insert i S)).card ≤ (rows X a S).card + 1 := by
  classical
  let A := (univ.filter (fun q => X a q * X i q = 1)).image (profile X a S)
  let B := (univ.filter (fun q => X a q * X i q = -1)).image (profile X a S)
  have he : rows X a S = A ∪ B := by
    unfold A B rows
    rw [← image_union]
    congr 1
    ext q
    simpa using sign_dichotomy (rel_sq X hx a i q)
  have ht : rows X a (insert i S) ⊆ A ∪ B.image (insert i) := by
    intro R hr
    obtain ⟨q,_,rfl⟩ := mem_image.mp hr
    rcases sign_dichotomy (rel_sq X hx a i q) with hv|hv
    · apply mem_union_left
      exact mem_image.mpr ⟨q,by simp [hv],by norm_num [profile,filter_insert,hv]⟩
    · apply mem_union_right
      exact mem_image.mpr ⟨profile X a S q,mem_image.mpr ⟨q,by simp [hv],rfl⟩,
        by norm_num [profile,filter_insert,hv]⟩
  have hj : (A ∩ B).card ≤ 1 := one_split X hx h a i S
  rw [he]
  exact (card_le_card ht).trans ((card_union_le _ _).trans
    ((Nat.add_le_add_left card_image_le _).trans
       ((card_union_add_card_inter A B).symm.le.trans (Nat.add_le_add_left hj _))))

omit [Fintype I] in
theorem row_bound (hx : ∀ i q, X i q ^ 2 = 1) (h : Missing X)
    (a : I) (S : Finset I) : (rows X a S).card ≤ S.card + 1 := by
  induction S using Finset.induction_on with
  | empty =>
    have hu : rows X a ∅ ⊆ {∅} := by
      intro R hr
      obtain ⟨q,_,rfl⟩ := mem_image.mp hr
      simp [profile]
    simpa using card_le_card hu
  | @insert i S hi ih =>
    have ht := insertion_bound X hx h a i S
    simp only [card_insert_of_not_mem hi]
    omega

variable [DecidableEq Q]

theorem row_lower (hx : ∀ i q, X i q ^ 2 = 1) (w : Q → ℚ)
    (hdet : IsUnit (X * diagonal w * Xᵀ).det) (a : I) :
    Fintype.card I ≤ (rows X a univ).card := by
  let U := rows X a univ
  let Y : Matrix (↥U) I ℚ := Matrix.of fun r i => if i ∈ r.val then -1 else 1
  have inj : Function.Injective Y.mulVecLin := by
    intro v z hv
    have H : Xᵀ.mulVec v = Xᵀ.mulVec z := by
      funext q
      let u : ↥U := ⟨profile X a univ q,mem_image.mpr ⟨q,mem_univ _,rfl⟩⟩
      have he (i : I) : Y u i = X a q * X i q :=
        (profile_value X hx (q:=q) (a:=a) (mem_univ i)).symm
      have hp := congrFun hv u
      simp only [mulVecLin_apply, mulVec, dotProduct, he, mul_assoc, ← Finset.mul_sum] at hp
      have hn : X a q ≠ 0 := fun ha => by have hk := hx a q; simp [ha] at hk
      exact mul_left_cancel₀ hn hp
    apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hdet)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, H,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  have hi := LinearMap.finrank_le_finrank_of_injective inj
  simpa [U,Module.finrank_pi] using hi


omit [Fintype Q] [DecidableEq Q] in
theorem profile_inter (a : I) (S : Finset I) (q : Q) :
    profile X a univ q ∩ S = profile X a S q := by
  ext i
  simp [profile,and_comm]

/-- Full rank forces every mark to be indispensable under the triple test. -/
theorem indispensable (hx : ∀ i q, X i q ^ 2 = 1) (w : Q → ℚ)
    (hdet : IsUnit (X * diagonal w * Xᵀ).det) (h : Missing X)
    (hn : 3 ≤ Fintype.card I) (a : I) :
    ∃ p q, ∀ j, j ≠ a → X a p * X j p = -(X a q * X j q) := by
  haveI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨b,hb⟩ := exists_ne a
  let S := (univ.erase a).erase b
  have hs : S.card + 2 = Fintype.card I := by
    have e := card_erase_add_one (s:=univ.erase a) (a:=b) (by simp [hb])
    have e' := card_erase_add_one (s:=univ) (a:=a) (mem_univ _)
    rw [card_univ] at e'
    unfold S
    omega
  have hu := row_lower X hx w hdet b
  have hc : (rows X b S).card < (rows X b univ).card := by
    have hm := row_bound X hx h b S
    omega
  have map : ∀ R ∈ rows X b univ, R ∩ S ∈ rows X b S := by
    intro R hr
    obtain ⟨q,_,rfl⟩ := mem_image.mp hr
    exact mem_image.mpr ⟨q,mem_univ _,(profile_inter X b S q).symm⟩
  obtain ⟨U,hU,V,hV,hne,he⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to hc (f:=fun T => T ∩ S) map
  obtain ⟨p,_,rfl⟩ := mem_image.mp hU
  obtain ⟨q,_,rfl⟩ := mem_image.mp hV
  simp only [profile_inter] at he
  have same (j : I) (hj : j ≠ a) : X b p * X j p = X b q * X j q := by
    by_cases hbj : j = b
    · subst j; simp only [← sq,hx]
    exact agree X hx he (by simp [S,hj,hbj])
  have diff : X b p * X a p ≠ X b q * X a q := by
    intro ha
    apply hne
    ext j
    by_cases hja : j = a
    · simp [profile,hja,ha]
    simp [profile,same j hja]
  have neg := (sq_eq_sq_iff_eq_or_eq_neg.mp
    ((rel_sq X hx b a p).trans (rel_sq X hx b a q).symm)).resolve_left diff
  refine ⟨p,q,fun j hj => ?_⟩
  calc
    _ = (X b p * X a p) * (X b p * X j p) := by
      linear_combination -(X a p * X j p) * hx b p
    _ = _ := by
      rw [same j hj,neg]
      linear_combination -(X a q * X j q) * hx b q

def support (a : I) (p : Q) (i : I) :=
  univ.filter (fun q => X a q * X i q = X a p * X i p)

omit [DecidableEq I] [Fintype I] [DecidableEq Q] in
theorem support_mem (a : I) (p q : Q) (i : I) :
    q ∈ support X a p i ↔ X a q * X i q = X a p * X i p := by
  simp [support]

omit [DecidableEq I] [Fintype I] [DecidableEq Q] in
theorem off_support (hx : ∀ i q, X i q ^ 2 = 1) {a : I} {p q : Q} {i : I}
    (h : q ∉ support X a p i) : X a q * X i q = -(X a p * X i p) :=
  (sq_eq_sq_iff_eq_or_eq_neg.mp
    ((rel_sq X hx a i q).trans (rel_sq X hx a i p).symm)).resolve_left
    (mt (support_mem X a p q i).mpr h)

omit [DecidableEq I] [Fintype I] [DecidableEq Q] in
theorem support_full (hx : ∀ i q, X i q ^ 2 = 1) (a : I) (p : Q) :
    support X a p a = univ := by
  ext q
  simp [support_mem,← sq,hx]

omit [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q] in
theorem relative_mul (hx : ∀ i q, X i q ^ 2 = 1) (a i j : I) (q : Q) :
    X i q * X j q = (X a q * X i q)*(X a q * X j q) := by
  linear_combination -(X i q * X j q) * hx a q

omit [Fintype I] [DecidableEq I] [DecidableEq Q] in
theorem support_relation (hx : ∀ i q, X i q ^ 2 = 1) (a : I) (p q : Q) (i j : I) :
    (q ∈ support X a p i ↔ q ∈ support X a p j) ↔
      X i q * X j q = X i p * X j p := by
  have hne : X i p * X j p ≠ 0 := fun h0 => by
    have := rel_sq X hx i j p; simp [h0] at this
  rw [relative_mul X hx a i j p] at hne
  rw [relative_mul X hx a i j q,relative_mul X hx a i j p]
  by_cases hi : q ∈ support X a p i <;> by_cases hj : q ∈ support X a p j
  · simp [hi,hj,(support_mem _ _ _ _ _).mp hi,(support_mem _ _ _ _ _).mp hj]
  · rw [(support_mem _ _ _ _ _).mp hi,off_support X hx hj,mul_neg]
    simp [hi,hj]; intro h; apply hne; linarith
  · rw [off_support X hx hi,(support_mem _ _ _ _ _).mp hj,neg_mul]
    simp [hi,hj]; intro h; apply hne; linarith
  · simp [hi,hj,off_support X hx hi,off_support X hx hj]

theorem strict_support (hx : ∀ i q, X i q ^ 2 = 1) (w : Q → ℚ)
    (hdet : IsUnit (X * diagonal w * Xᵀ).det) (h : Missing X)
    (hn : 3 ≤ Fintype.card I) (a : I) (p : Q) :
    Function.Injective (support X a p) := by
  intro i j hij
  by_contra hne
  obtain ⟨q,r,hqr⟩ := indispensable X hx w hdet h hn i
  have H (u : Q) := (support_relation X hx a p u i j).mp (by rw [hij])
  have h0 := hqr j (Ne.symm hne)
  rw [H q,H r] at h0
  have hk := rel_sq X hx i j p
  nlinarith

omit [DecidableEq I] [Fintype I] [DecidableEq Q] in
theorem nested_support (hx : ∀ i q, X i q ^ 2 = 1) (h : Missing X)
    (a : I) (p r : Q) (op : ∀ j, j ≠ a → X a p * X j p = -(X a r * X j r)) :
    ∀ i j, support X a p i ⊆ support X a p j ∨ support X a p j ⊆ support X a p i := by
  intro i j
  by_cases hi : i = a
  · right; rw [hi,support_full X hx]; exact subset_univ _
  by_cases hj : j = a
  · left; rw [hj,support_full X hx]; exact subset_univ _
  by_contra! hc
  obtain ⟨u,hu,hu'⟩ := not_subset.mp hc.1
  obtain ⟨v,hv,hv'⟩ := not_subset.mp hc.2
  obtain ⟨s,t,hs,ht,H⟩ := h a i j
  have neg_i := op i hi
  have neg_j := op j hj
  have ss := sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans (rel_sq X hx a i p).symm)
  have tt := sq_eq_sq_iff_eq_or_eq_neg.mp (ht.trans (rel_sq X hx a j p).symm)
  rcases ss with rfl|rfl <;> rcases tt with rfl|rfl
  · simpa using H p
  · simpa [(support_mem _ _ _ _ _).mp hu,off_support X hx hu'] using H u
  · simpa [(support_mem _ _ _ _ _).mp hv,off_support X hx hv'] using H v
  · simpa [neg_i,neg_j] using H r

end R2D201.Triples
