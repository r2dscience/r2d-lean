import R2D211.Common
import R2D211.Counts
import R2D211.Grouped

namespace R2D211

/-! A single overlap verdict and the price of retaining that verdict for
arbitrary later pairings. Every Boolean profile and every pair is admitted
in the reuse theorem. The observer's candidate count is separate. -/
namespace Partners
variable {X Y : Type} {n : Nat}

abbrev Profile (n : Nat) := Fin n → Bool
def meet (u v : Profile n) : Prop := ∃ i, u i = true ∧ v i = true
def single (i : Fin n) : Profile n := fun j => decide (j = i)

theorem right (u : Profile n) (i : Fin n) : meet u (single i) ↔ u i = true := by
  simp [meet, single]

theorem left (v : Profile n) (i : Fin n) : meet (single i) v ↔ v i = true := by
  simp [meet, single]

def works (f : Profile n → X) (g : Profile n → Y) :=
  ∃ d : X → Y → Bool, ∀ u v, d (f u) (g v) = true ↔ meet u v

def separates {A B : Type} (f : A → B) := ∀ a b, f a = f b → a = b

theorem full_reuse (f : Profile n → X) (g : Profile n → Y) :
    works f g ↔ separates f ∧ separates g := by
  constructor
  · rintro ⟨d,hd⟩
    constructor
    · intro a b eq
      funext i
      apply Bool.eq_iff_iff.mpr
      rw [←right, ←right, ←hd, ←hd, eq]
    · intro a b eq
      funext i
      apply Bool.eq_iff_iff.mpr
      rw [←left, ←left, ←hd, ←hd, eq]
  · rintro ⟨hf,hg⟩
    classical
    refine ⟨fun x y => decide (∃ a b, f a = x ∧ g b = y ∧ meet a b), ?_⟩
    intro u v
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨a,b,ea,eb,hit⟩
      rwa [← hf _ _ ea, ← hg _ _ eb]
    · exact fun hit => ⟨u,v,rfl,rfl,hit⟩

theorem report_count (f : Profile n → X) (sf : separates f) :
    ((Common.words n).map f).Nodup ∧
    ((Common.words n).map f).length = 2^n ∧
    ∀ x, x ∈ (Common.words n).map f ↔ ∃ a, f a = x := by
  refine ⟨Common.map_once f sf (Common.word_once n), ?_, ?_⟩
  · simp [Common.word_count]
  · intro x
    simp [List.mem_map, Common.word_cover]

theorem counts_for_both (f : Profile n → X) (g : Profile n → Y) (ok : works f g) :
    ((Common.words n).map f).Nodup ∧ ((Common.words n).map g).Nodup ∧
    ((Common.words n).map f).length = 2^n ∧ ((Common.words n).map g).length = 2^n := by
  obtain ⟨a,b⟩ := (full_reuse f g).mp ok
  exact ⟨(report_count f a).1,(report_count g b).1,
    (report_count f a).2.1,(report_count g b).2.1⟩

theorem common_choice {E A Z : Type} [Nonempty A] (ok : E → A → Prop) (r : E → Z) :
    Whole.CanMeet ok r ↔
      ∀ z, (∃ e, r e = z) → ∃ a, ∀ e, r e = z → ok e a := by
  constructor
  · rintro ⟨f,hf⟩ z _
    exact ⟨f z,fun e eq => eq ▸ hf e⟩
  · intro h
    classical
    have all : ∀ z, ∃ a, ∀ e, r e = z → ok e a := by
      intro z
      by_cases hz : ∃ x, r x = z
      · exact h z hz
      · obtain ⟨a⟩ := (inferInstance : Nonempty A)
        exact ⟨a, fun e eq => False.elim (hz ⟨e,eq⟩)⟩
    exact ⟨fun z => Classical.choose (all z),fun e => Classical.choose_spec (all (r e)) e rfl⟩

end Partners

namespace Partners
variable {E Z : Type} [DecidableEq Z]

theorem grouped_zero (xs : List E) (r : E → Z) (p : E → Bool)
    (zs : List Z) (once : zs.Nodup) (all : ∀ x, x ∈ xs) (labels : ∀ x, r x ∈ zs) :
    (zs.map (fun z => Grouped.cell xs r p z true * Grouped.cell xs r p z false)).sum = 0 ↔
      Inquiry.Identifies r p := by
  rw [Grouped.sum_eq_tally xs r p zs once (fun x _ _ => labels x)]
  exact Counts.test xs all r p

theorem grouped_with_boundary {K : Type} (xs : List E) (k : E → K)
    (r : E → Z) (p : E → Bool) (zs : List Z)
    (once : zs.Nodup) (all : ∀ x, x ∈ xs) (labels : ∀ x, r x ∈ zs) :
    (Whole.Respects k p ∧
      (zs.map (fun z => Grouped.cell xs r p z true * Grouped.cell xs r p z false)).sum = 0) ↔
    ∀ x y, Common.Chain k r x y → p x = p y := by
  rw [←Common.chain_iff, grouped_zero xs r p zs once all labels, Whole.factors r]
  rfl
end Partners

end R2D211
