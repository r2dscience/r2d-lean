import R2D214.Joint
/-! The comparison for one catalogue, with a second row in the same order.
A mask may select any subset of the variable places. -/
namespace R2D214
open Wholes
set_option autoImplicit false

theorem ordered_marks {ms : Marks} {xs : Row} (hf : Fits ms xs) : xs.map mark = ms := by
  induction ms generalizing xs with
  | nil => cases xs with
    | nil => rfl
    | cons => exact False.elim hf
  | cons s ms ih => cases xs with
    | nil => exact False.elim hf
    | cons x xs =>
      rw [Fits] at hf
      rw [List.map_cons,hf.1.2,ih hf.2]

theorem carried_record {xs : Row} (h : Fits marks xs) :
    (catalogue ++ xs).map mark = marks ++ marks ∧
    size ((catalogue ++ xs).map mark) = (116,232,116) := by
  rw [List.map_append,ordered_marks h]
  exact ⟨rfl,carried.2⟩

theorem free_profiles (v : Counts) :
    (∃ xs, Fits marks xs ∧ tally (catalogue ++ xs) = v) ↔
    ∃ i : Fin 465, profile i = v :=
  all_profiles any_value bounded v

theorem paired_profiles (v : Counts) :
    (∃ xs, Fits marks xs ∧ Paired xs ∧ tally (catalogue ++ xs) = v) ↔
      v = (928,1856,928) := by
  constructor
  · rintro ⟨xs,h,p,rfl⟩
    exact (zero_iff h).mpr (paired_drift cancels h p)
  · rintro rfl
    obtain ⟨xs,h,p⟩ := paired_exists available_partner plus_one
      (ms := marks) (by rw [marks_size])
    exact ⟨xs,h,p,(zero_iff h).mpr (paired_drift cancels h p)⟩

/-- Compatibility at the selected places. Each selected return is specified
in full, with no prior information about which places are partners. -/
def Extends (rule : Row → Prop) (mask : List Bool) (xs : Row) : Prop :=
  ∃ ys, Fits marks ys ∧ chooseSlots true mask ys = xs ∧ rule ys

def SameChoices (rule : Row → Prop) (mask : List Bool) : Prop :=
  ∀ xs, Fits (chooseSlots true mask marks) xs → Extends rule mask xs

theorem free_everywhere {mask : List Bool} (h : mask.length = 232) :
    SameChoices (fun _ => True) mask := by
  intro xs hx
  obtain ⟨ys,f,e⟩ := free_extension plus_one (h.trans marks_size.symm) hx
  exact ⟨ys,f,e,trivial⟩

theorem half_iff {mask : List Bool} (h : mask.length = 232) :
    SameChoices Paired mask ↔ mask.count true ≤ 116 := by
  have a := projection_iff available_partner plus_one cancels bounded
    (h.trans marks_size.symm) (by rw [marks_size])
  change (∀ xs, Fits (chooseSlots true mask marks) xs →
    PairedExtension marks mask xs) ↔ _
  rw [a,marks_size]
  omega

/-- All positive returns fit the selected positions. At r selected positions
their contribution forces a total drift at least 2r - 232. -/
theorem unavoidable {mask : List Bool} (h : mask.length = 232) :
    ∃ xs, Fits (chooseSlots true mask marks) xs ∧
    Extends (fun _ => True) mask xs ∧
    ∀ ys, Fits marks ys → chooseSlots true mask ys = xs →
      2 * (mask.count true : Int) - 232 ≤ drift ys := by
  have len := h.trans marks_size.symm
  obtain ⟨xs,hx,e⟩ := positive_choices plus_one (chooseSlots true mask marks)
  refine ⟨xs,hx,free_everywhere h xs hx,?_⟩
  intro ys hy q
  have a := partial_bound bounded len hy
  rw [q,e,(slot_lengths len).1,marks_size] at a
  omega

theorem at_117 {mask : List Bool} (h : mask.length = 232) (c : mask.count true = 117) :
    ∃ xs, Extends (fun _ => True) mask xs ∧ ¬ PairedExtension marks mask xs ∧
      ∀ ys, Fits marks ys → chooseSlots true mask ys = xs → 2 ≤ drift ys := by
  obtain ⟨xs,_,a,b⟩ := unavoidable h
  rw [c] at b
  refine ⟨xs,a,?_,b⟩
  rintro ⟨ys,hy,e,p⟩
  have d : (2 : Int) ≤ drift ys := b ys hy e
  rw [paired_drift cancels hy p] at d
  omega

/-- Every rule forcing the native triple has this upper bound.
It is attained by a rule given entirely in terms of complementary words. -/
theorem optimal (rule : Row → Prop)
    (exactness : ∀ ys, Fits marks ys → rule ys → tally (catalogue ++ ys) = (928,1856,928))
    {mask : List Bool} (h : mask.length = 232) (a : SameChoices rule mask) :
    mask.count true ≤ 116 := by
  obtain ⟨xs,hx,_,lower⟩ := unavoidable h
  obtain ⟨ys,hy,e,p⟩ := a xs hx
  have q := lower ys hy e
  rw [(zero_iff hy).mp (exactness ys hy p)] at q
  omega

theorem general_half {ms : Marks} {mask : List Bool}
    (len : mask.length = ms.length) (even : ms.length % 2 = 0) :
    (∀ xs, Fits (chooseSlots true mask ms) xs → PairedExtension ms mask xs) ↔
      2 * mask.count true ≤ ms.length :=
  projection_iff available_partner plus_one cancels bounded len even

theorem positive_end : ∃ xs, Fits marks xs ∧
    tally (catalogue ++ xs) = (696,1856,1160) :=
  (free_profiles _).mpr ⟨⟨464,by decide⟩,rfl⟩

/-- Repeated entire comparison groups, with repetition expressly admitted. -/
def repeatRow (xs : Row) : Nat → Row
  | 0 => []
  | k+1 => xs ++ repeatRow xs k

theorem repeated_total (xs : Row) (k : Nat) :
    tally (repeatRow xs k) =
    (k*(tally xs).1,k*(tally xs).2.1,k*(tally xs).2.2) := by
  induction k with
  | zero => simp [repeatRow,tally,hist]
  | succ k ih =>
    rw [repeatRow,tally_concat,ih]
    simp [Nat.succ_mul,Nat.add_comm]

theorem persistent : ∃ xs, Fits marks xs ∧ ∀ k : Nat, 0 < k →
    let v := tally (repeatRow (catalogue ++ xs) k)
    0 < v.1 ∧ 3 * v.2.1 = 8 * v.1 ∧ v.2.1 > 2 * v.1 := by
  obtain ⟨xs,h,e⟩ := positive_end
  refine ⟨xs,h,?_⟩
  intro k hk
  dsimp only
  rw [repeated_total,e]
  dsimp only
  omega
end R2D214
