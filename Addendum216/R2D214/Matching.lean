import R2D214.Records
/-!
# Complete matching and partial observations

The mask is a list of positions in the original whole, one Boolean per slot.
A true position is inspected. Its entire marked cycle is prescribed.
We may pair arbitrary slots, keeping both original positions and their marks.
Neither a partner identifier nor an ordering of pairs is part of the observation.
-/
namespace R2D214
open Wholes
set_option autoImplicit false

/-- Adjacent pairs in a witness ordering. The two slots have complete
complementary cycles, up to moving the cut on the second cycle. -/
inductive Packed : Row → Prop where
  | nil : Packed []
  | step {x y : Block} {zs : Row} : Partners x y → Packed zs → Packed (x::y::zs)

/-- The pairing is allowed to depend on the entire assignment. A permutation
witnesses disjoint pairs. It is not an operation on the original record. -/
def Paired (xs : Row) : Prop := ∃ zs, xs.Perm zs ∧ Packed zs

/-- Restrict a list to the positions having the indicated flag.
All extension theorems require a mask of the full length. -/
def chooseSlots {α : Type} (keep : Bool) : List Bool → List α → List α
  | b::bs, x::xs =>
    if b = keep then x :: chooseSlots keep bs xs else chooseSlots keep bs xs
  | _, _ => []

def PairedExtension (ms : Marks) (mask : List Bool) (xs : Row) : Prop :=
  ∃ ys, Fits ms ys ∧ chooseSlots true mask ys = xs ∧ Paired ys

variable (mate : ∀ {s : State} {x : Block}, AtMark s x → ∀ t : State,
    ∃ y : Block, AtMark t y ∧ Partners x y)
  (avail : ∀ s : State, ∃ x : Block, AtMark s x ∧ delta x = 1)
  (cancel : ∀ {s : State} {x y : Block}, AtMark s x → Partners x y →
    delta x + delta y = 0)
  (bound : ∀ {s : State} {x : Block}, AtMark s x → -1 ≤ delta x ∧ delta x ≤ 1)

private theorem perm_total (f : Block → Int) {xs ys : Row} (p : xs.Perm ys) :
    (xs.map f).sum = (ys.map f).sum := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons, List.sum_cons] at *; omega
  | swap x y zs => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ h k => exact h.trans k

private theorem good_members {ms : Marks} {xs : Row} (hf : Fits ms xs) :
    ∀ x ∈ xs, AtMark (mark x) x := by
  induction ms generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons x xs => simp [Fits] at hf
  | cons s ms ih =>
    cases xs with
    | nil => simp [Fits] at hf
    | cons x xs =>
      simp only [Fits] at hf
      intro y hy
      rcases List.mem_cons.mp hy with e | h
      · subst y
        exact ⟨hf.1.1,rfl⟩
      · exact ih hf.2 y h

/-- Any integer contribution which reverses on complementary cycles
has zero sum on a paired assignment. -/
theorem paired_sum (f : Block → Int)
    (c : ∀ {s : State} {x y : Block}, AtMark s x → Partners x y → f x + f y = 0)
    {ms : Marks} {xs : Row} (hf : Fits ms xs) (hp : Paired xs) :
    (xs.map f).sum = 0 := by
  obtain ⟨zs,p,hz⟩ := hp
  rw [perm_total f p]
  have good : ∀ x ∈ zs, AtMark (mark x) x :=
    fun x hx => good_members hf x (p.mem_iff.mpr hx)
  clear p hf
  induction hz with
  | nil => rfl
  | @step x y zs h _ ih =>
    have a := c (good x (by simp)) h
    have b := ih (fun z h' => good z (by simp [h']))
    simp only [List.map_cons, List.sum_cons] at b ⊢
    omega

include cancel in
theorem paired_drift {ms : Marks} {xs : Row} (hf : Fits ms xs) (hp : Paired xs) :
    drift xs = 0 := paired_sum delta cancel hf hp

private theorem prepend_pair {x y : Block} {xs ys : Row} (h : Partners x y)
    (hp : Paired (xs ++ ys)) : Paired ((x::xs) ++ y::ys) := by
  obtain ⟨zs,p,hz⟩ := hp
  refine ⟨x::y::zs,?_,.step h hz⟩
  exact List.Perm.cons x (List.perm_middle.trans (List.Perm.cons y p))

include mate avail in
theorem paired_exists {ms : Marks} (he : ms.length % 2 = 0) :
    ∃ ys, Fits ms ys ∧ Paired ys := by
  match ms with
  | [] => exact ⟨[],trivial,[],.nil,.nil⟩
  | [_] => simp at he
  | s::t::ss =>
    obtain ⟨x,hx,_⟩ := avail s
    obtain ⟨y,hy,hxy⟩ := mate hx t
    have hh : ss.length % 2 = 0 := by simp only [List.length_cons] at he; omega
    obtain ⟨zs,hzs,us,p,hp⟩ := paired_exists hh
    exact ⟨x::y::zs,⟨hx,hy,hzs⟩,x::y::us,.cons x (.cons y p),.step hxy hp⟩

include mate avail in
private theorem complete_split {selected vacant : Marks} {xs : Row}
    (hf : Fits selected xs) (hle : selected.length ≤ vacant.length)
    (he : (selected.length + vacant.length) % 2 = 0) :
    ∃ ys, Fits vacant ys ∧ Paired (xs ++ ys) := by
  induction selected generalizing vacant xs with
  | nil =>
    cases xs with
    | nil =>
      simp only [List.length_nil, Nat.zero_add] at he
      exact paired_exists mate avail he
    | cons x xs => simp [Fits] at hf
  | cons s ss ih =>
    cases xs with
    | nil => simp [Fits] at hf
    | cons x xs =>
      cases vacant with
      | nil => simp at hle
      | cons t ts =>
        simp only [Fits] at hf
        simp only [List.length_cons] at hle he
        obtain ⟨y,hy,hxy⟩ := mate hf.1 t
        obtain ⟨ys,hys,hp⟩ := ih (vacant := ts) hf.2 (by omega) (by omega)
        exact ⟨y::ys,⟨hy,hys⟩,prepend_pair hxy hp⟩


/-- Put the chosen blocks back in their original places. The permutation
is used solely to transport the disjoint matching witness. -/
private theorem weave {ms : Marks} {mask : List Bool} {xs ys : Row}
    (h : mask.length = ms.length) (hx : Fits (chooseSlots true mask ms) xs)
    (hy : Fits (chooseSlots false mask ms) ys) :
    ∃ zs, Fits ms zs ∧ chooseSlots true mask zs = xs ∧ zs.Perm (xs ++ ys) := by
  induction mask generalizing ms xs ys with
  | nil =>
    cases ms with
    | nil =>
      cases xs <;> cases ys <;> simp [chooseSlots, Fits] at hx hy
      exact ⟨[],trivial,rfl,.nil⟩
    | cons s ms => simp at h
  | cons b bs ih =>
    cases ms with
    | nil => simp at h
    | cons s ms =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      cases b with
      | false =>
        cases ys with
        | nil => simp [chooseSlots,Fits] at hy
        | cons y ys =>
          simp [chooseSlots,Fits] at hx hy
          obtain ⟨zs,hz,e,p⟩ := ih h hx hy.2
          refine ⟨y::zs,⟨hy.1,hz⟩,?_,(List.Perm.cons y p).trans List.perm_middle.symm⟩
          simp [chooseSlots,e]
      | true =>
        cases xs with
        | nil => simp [chooseSlots,Fits] at hx
        | cons x xs =>
          simp [chooseSlots,Fits] at hx hy
          obtain ⟨zs,hz,e,p⟩ := ih h hx.2 hy
          refine ⟨x::zs,⟨hx.1,hz⟩,?_,List.Perm.cons x p⟩
          simp [chooseSlots,e]

theorem slot_lengths {ms : Marks} {mask : List Bool} (h : mask.length = ms.length) :
    (chooseSlots true mask ms).length = mask.count true ∧
    (chooseSlots false mask ms).length + mask.count true = ms.length := by
  induction mask generalizing ms with
  | nil => cases ms <;> simp [chooseSlots] at *
  | cons b bs ih =>
    cases ms with
    | nil => simp at h
    | cons s ms =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      have a := ih h
      cases b <;> simp [chooseSlots,List.count_cons] <;> omega

include avail in
theorem positive_choices (ms : Marks) :
    ∃ xs, Fits ms xs ∧ drift xs = (ms.length : Int) := by
  induction ms with
  | nil => exact ⟨[],trivial,rfl⟩
  | cons s ss ih =>
    obtain ⟨xs,hxs,e⟩ := ih
    obtain ⟨x,hx,h⟩ := avail s
    refine ⟨x::xs,⟨hx,hxs⟩,?_⟩
    simp only [drift, List.map_cons, List.sum_cons, List.length_cons] at e ⊢
    omega

include avail in
theorem free_extension {ms : Marks} {mask : List Bool} {xs : Row}
    (h : mask.length = ms.length) (hf : Fits (chooseSlots true mask ms) xs) :
    ∃ ys, Fits ms ys ∧ chooseSlots true mask ys = xs := by
  obtain ⟨ys,hy,_⟩ := positive_choices avail (chooseSlots false mask ms)
  obtain ⟨zs,hz,e,_⟩ := weave h hf hy
  exact ⟨zs,hz,e⟩

include mate avail in
theorem extend_half {ms : Marks} {mask : List Bool} {xs : Row}
    (h : mask.length = ms.length) (he : ms.length % 2 = 0)
    (hhalf : 2 * mask.count true ≤ ms.length)
    (hf : Fits (chooseSlots true mask ms) xs) : PairedExtension ms mask xs := by
  have a := slot_lengths h
  obtain ⟨ys,hy,us,p,hp⟩ := complete_split mate avail
    (vacant := chooseSlots false mask ms) hf (by omega) (by omega)
  obtain ⟨zs,hz,e,q⟩ := weave h hf hy
  exact ⟨zs,hz,e,us,q.trans p,hp⟩

include bound in
theorem partial_bound {ms : Marks} {mask : List Bool} {ys : Row}
    (h : mask.length = ms.length) (hf : Fits ms ys) :
    drift (chooseSlots true mask ys) + (mask.count true : Int) ≤
      drift ys + (ms.length : Int) := by
  induction mask generalizing ms ys with
  | nil =>
    cases ms <;> cases ys <;> simp [Fits] at h hf
    simp [drift,chooseSlots]
  | cons b bs ih =>
    cases ms with
    | nil => simp at h
    | cons s ss =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      cases ys with
      | nil => simp [Fits] at hf
      | cons y ys =>
        simp only [Fits] at hf
        have a := ih h hf.2
        have c := bound hf.1
        unfold drift at a ⊢
        cases b <;> simp [chooseSlots, List.count_cons] <;> omega

include avail cancel bound in
theorem separates_above_half {ms : Marks} {mask : List Bool}
    (h : mask.length = ms.length) (hbig : ms.length < 2 * mask.count true) :
    ∃ xs, Fits (chooseSlots true mask ms) xs ∧
      (∃ ys, Fits ms ys ∧ chooseSlots true mask ys = xs) ∧
      ¬ PairedExtension ms mask xs := by
  obtain ⟨xs,hx,e⟩ := positive_choices avail (chooseSlots true mask ms)
  refine ⟨xs,hx,free_extension avail h hx,?_⟩
  rintro ⟨ys,hy,eq,hp⟩
  have a := partial_bound bound h hy
  rw [eq,e,(slot_lengths h).1,paired_drift cancel hy hp] at a
  omega

include mate avail cancel bound in
/-- Every valid observation of the specified positions extends in both
models exactly up to half the variable row, for every ordered mark list. -/
theorem projection_iff {ms : Marks} {mask : List Bool}
    (h : mask.length = ms.length) (he : ms.length % 2 = 0) :
    (∀ xs, Fits (chooseSlots true mask ms) xs → PairedExtension ms mask xs) ↔
      2 * mask.count true ≤ ms.length := by
  constructor
  · intro all
    apply Nat.le_of_not_lt
    intro hbad
    obtain ⟨xs,hx,_,hn⟩ := separates_above_half avail cancel bound h hbad
    exact hn (all xs hx)
  · exact fun hh _ hx => extend_half mate avail h he hh hx

end R2D214
