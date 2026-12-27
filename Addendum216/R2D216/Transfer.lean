import R2D216.Threshold
import R2D214.Joint
/-!
# Equal joint totals versus complementary pairing
The explicit witness is the return submitted in guided session C, round 3.
-/
namespace R2D216
open R2D214 R2D214.Wholes
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 5000000

noncomputable def equalTotals (ms : Marks) (k : Nat) (q : Request ms k) : Bool :=
  decide (∃ ys, Fits ms ys ∧ chooseSlots true q.mask ys = q.xs ∧
    ∀ u : State, visits ys u = 2 * ms.length)

def cWord : Block :=
  [root,leftOnly,(true,true),rightOnly,root,rightOnly,(true,true),leftOnly]

theorem c_valid : ∀ s ∈ states, verified s (cut cWord s) = true ∧
    ∀ u ∈ states, (cut cWord s).count u = 2 := by decide +kernel

theorem c_unpaired : ∀ s ∈ states, ∀ t ∈ states, ∀ j ∈ List.range 8,
    cut cWord t ≠ shift (opposite (cut cWord s)) j := by decide +kernel

theorem c_row (ms : Marks) : Fits ms (ms.map (cut cWord)) ∧
    ∀ u : State, visits (ms.map (cut cWord)) u = 2 * ms.length := by
  induction ms with
  | nil => exact ⟨trivial,fun _ => rfl⟩
  | cons s ms ih =>
    obtain ⟨cert,w⟩ := c_valid s (all_states s)
    refine ⟨⟨certified cert,ih.1⟩,?_⟩
    intro u
    have a := ih.2 u
    simp only [visits,List.map_cons,List.sum_cons,w u (all_states u),List.length_cons] at a ⊢
    omega

private noncomputable def flag (x : Block) : Nat :=
  if ∃ s, x = cut cWord s then 1 else 0
private noncomputable def copies (ys : Row) := (ys.map flag).sum

private theorem pair_cap {x y : Block} (hp : Partners x y) :
    flag x + flag y ≤ 1 := by
  unfold flag
  split <;> split <;> try omega
  rename_i a b
  obtain ⟨s,rfl⟩ := a
  obtain ⟨t,rfl⟩ := b
  obtain ⟨j,hj,e⟩ := hp
  exact False.elim (c_unpaired s (all_states s) t (all_states t) j (List.mem_range.mpr hj) e)

private theorem packed_cap {ys : Row} (hp : Packed ys) :
    2 * copies ys ≤ ys.length := by
  induction hp with
  | nil => exact Nat.le_refl 0
  | step hp _ ih =>
    have c := pair_cap hp
    simp only [copies,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

private theorem copies_perm {ys zs : Row} (p : ys.Perm zs) :
    copies ys = copies zs := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [copies,List.map_cons,List.sum_cons] at ih ⊢; omega
  | swap x y zs => simp only [copies,List.map_cons,List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

private theorem paired_cap {ys : Row} (hp : Paired ys) : 2 * copies ys ≤ ys.length := by
  obtain ⟨zs,p,hz⟩ := hp
  have e : copies ys = copies zs := copies_perm p
  rw [e,p.length_eq]
  exact packed_cap hz

private theorem chosen_cap (mask : List Bool) (ys : Row) :
    copies (chooseSlots true mask ys) ≤ copies ys := by
  induction mask generalizing ys with
  | nil => exact Nat.zero_le _
  | cons b bs ih =>
    cases ys with
    | nil => exact Nat.le_refl 0
    | cons x xs =>
      have a := ih xs
      cases b <;> simp [chooseSlots,copies] at * <;> omega

private theorem full_count (ms : Marks) : copies (ms.map (cut cWord)) = ms.length := by
  induction ms with
  | nil => rfl
  | cons s ms ih =>
    have e : flag (cut cWord s) = 1 := if_pos ⟨s,rfl⟩
    simp only [copies,List.map_cons,List.sum_cons,e,List.length_cons] at ih ⊢
    omega

private theorem masked (ms : Marks) (mask : List Bool) :
    chooseSlots true mask (ms.map (cut cWord)) =
      (chooseSlots true mask ms).map (cut cWord) := by
  induction mask generalizing ms with
  | nil => rfl
  | cons b bs ih =>
    cases ms with
    | nil => rfl
    | cons s ss => cases b <;> simp [chooseSlots,ih]

private theorem fits_length {ms : Marks} {ys : Row} (h : Fits ms ys) :
    ys.length = ms.length := by
  induction ms generalizing ys with
  | nil => cases ys <;> simp [Fits] at *
  | cons s ss ih =>
    cases ys with
    | nil => exact False.elim h
    | cons x xs => exact congrArg Nat.succ (ih h.2)

variable {ms : Marks} {m k : Nat}

theorem c_separates {mask : List Bool} (len : mask.length = ms.length)
    (width : mask.count true ≤ k) (big : ms.length < 2 * mask.count true) :
    ∃ q : Request ms k, q.mask = mask ∧
      q.xs = (chooseSlots true mask ms).map (cut cWord) ∧
      equalTotals ms k q = true ∧ paired ms k q = false := by
  let q : Request ms k := ⟨mask,_,len,width,(c_row _).1⟩
  refine ⟨q,rfl,rfl,?_,?_⟩
  · exact decide_eq_true ⟨_,(c_row ms).1,masked ms mask,(c_row ms).2⟩
  · apply decide_eq_false
    change ¬ PairedExtension ms mask ((chooseSlots true mask ms).map (cut cWord))
    rintro ⟨ys,hf,e,hp⟩
    have h := chosen_cap mask ys
    have p := paired_cap hp
    rw [fits_length hf] at p
    rw [e,full_count,(slot_lengths len).1] at h
    omega

theorem transfer_threshold (len : ms.length = 2*m) (pos : 0 < m) :
    Resolves (equalTotals ms k) (paired ms k) ↔ m+1 ≤ k := by
  rw [resolves_iff]
  constructor
  · rintro ⟨q,ne⟩
    apply Nat.lt_of_not_le
    intro hk
    have a := q.within
    have p := extend_half available_partner plus_one q.length_ok
      (by omega) (by omega) q.legal
    have hp : paired ms k q = true := decide_eq_true p
    obtain ⟨ys,hf,e,h⟩ := p
    have he : equalTotals ms k q = true :=
      decide_eq_true ⟨ys,hf,e,paired_joint hf h⟩
    exact ne (he.trans hp.symm)
  · intro hk
    obtain ⟨q,w,_,_,_⟩ := width_witness len pos hk
    obtain ⟨r,_,_,a,b⟩ := c_separates q.length_ok q.within (by omega)
    exact ⟨r,by rw [a,b]; decide⟩

theorem second_box (len : ms.length = 30) :
    Resolves (equalTotals ms k) (paired ms k) ↔ 16 ≤ k :=
  transfer_threshold (m := 15) len (by decide)

end R2D216
