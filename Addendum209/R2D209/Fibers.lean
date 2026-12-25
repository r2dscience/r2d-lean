import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Extension counts when reversal is forgotten
The finite set s can be a correlated subset of a larger type. Orbits are
actual one- or two-element sets, including when an element is fixed.
-/
namespace R2D209.Fibers
open Finset Function
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {A B : Type*} {f : A → A} {g : B → B}
def cls (f : A → A) (y : A) : Finset A := {y,f y}
def classes (f : A → A) (s : Finset A) := s.image (cls f)
def fixed (f : A → A) (s : Finset A) := s.filter (fun a => f a = a)

def Closed (f : A → A) (s : Finset A) := ∀ a ∈ s, f a ∈ s

theorem swap (hf : Involutive f) (y : A) : cls f (f y) = cls f y := by
  ext z
  simp only [cls,mem_insert,mem_singleton,hf y,or_comm]

theorem class_eq (hf : Involutive f) (y z : A) :
    cls f y = cls f z ↔ y = z ∨ y = f z := by
  constructor
  · intro h
    have hy : y ∈ cls f z := h ▸ (show y ∈ cls f y by simp [cls])
    simpa [cls] using hy
  · rintro (rfl|rfl)
    · rfl
    · exact swap hf _

variable {s : Finset A}

theorem correction (hf : Involutive f) (hs : Closed f s) :
    2*(classes f s).card = s.card + (fixed f s).card := by
  let w : A → ℕ := fun y => 1 + if f y = y then 1 else 0
  have hc : ∀ y ∈ s, cls f y ∈ classes f s := fun y hy => mem_image_of_mem _ hy
  have ht (z : Finset A) (hz : z ∈ classes f s) :
      ∑ y ∈ s.filter (fun y => cls f y = z), w y = 2 := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    have he : s.filter (fun x => cls f x = cls f y) = {y,f y} := by
      ext x
      simp only [mem_filter,class_eq hf,mem_insert,mem_singleton]
      exact and_iff_right_of_imp (fun h => by
        rcases h with rfl|rfl
        · exact hy
        · exact hs _ hy)
    rw [he]
    by_cases e : f y = y
    · simp [e,w]
    · have d : y ≠ f y := Ne.symm e
      simp [w,d,e,hf y]
  calc
    _ = ∑ _ ∈ classes f s, 2 := by simp [mul_comm]
    _ = ∑ z ∈ classes f s, ∑ y ∈ s.filter (fun y => cls f y = z), w y :=
      sum_congr rfl (fun z hz => (ht z hz).symm)
    _ = ∑ y ∈ s, w y := sum_fiberwise_of_maps_to hc w
    _ = s.card + (fixed f s).card := by
      unfold w fixed
      rw [sum_add_distrib,← sum_filter]
      simp

theorem free_count (hf : Involutive f) (hs : Closed f s) (h : ∀ a ∈ s, f a ≠ a) :
    2*(classes f s).card = s.card := by
  have hz : fixed f s = ∅ := by
    ext x
    simp [fixed]
    exact h x
  simpa only [hz,card_empty,add_zero] using correction hf hs

variable {r : A → B}
def fiber (r : A → B) (s : Finset A) (x : B) := s.filter (fun y => r y = x)
def after (f : A → A) (g : B → B) (r : A → B) (s : Finset A) (x : B) :=
  classes f (s.filter (fun y => cls g (r y) = cls g x))

theorem quotient_fiber (hf : Involutive f) (hg : Involutive g) (hs : Closed f s)
    (he : ∀ a, r (f a) = g (r a)) (x : B) :
    after f g r s x = classes f (fiber r s x) := by
  ext z
  simp only [after,classes,fiber,mem_image,mem_filter,class_eq hg]
  constructor
  · rintro ⟨y,⟨hy,hyx|hyx⟩,rfl⟩
    · exact ⟨y,⟨hy,hyx⟩,rfl⟩
    · exact ⟨f y,⟨hs _ hy, by rw [he,hyx,hg x]⟩,swap hf y⟩
  · rintro ⟨y,⟨hy,hyx⟩,rfl⟩
    exact ⟨y,⟨hy,Or.inl hyx⟩,rfl⟩

theorem unique_rep (hf : Involutive f) (hg : Involutive g) (hs : Closed f s)
    (he : ∀ a, r (f a) = g (r a)) {x : B} (hx : g x ≠ x) :
    Set.BijOn (cls f) (↑(fiber r s x)) (↑(after f g r s x)) := by
  rw [quotient_fiber hf hg hs he]
  refine ⟨fun _ hy => mem_image_of_mem _ hy,?_,?_⟩
  · intro y hy z hz eq
    have a := (mem_filter.mp hy).2
    have b := (mem_filter.mp hz).2
    rcases (class_eq hf y z).mp eq with k|k
    · exact k
    · rw [k,he,b] at a
      exact (hx a).elim
  · intro z hz
    obtain ⟨y,hy,eq⟩ := mem_image.mp hz
    exact ⟨y,hy,eq⟩

theorem unchanged (hf : Involutive f) (hg : Involutive g) (hs : Closed f s)
    (he : ∀ a, r (f a) = g (r a)) {x : B} (hx : g x ≠ x) :
    (after f g r s x).card = (fiber r s x).card := by
  have h := unique_rep hf hg hs he hx
  rw [quotient_fiber hf hg hs he]
  exact card_image_of_injOn h.injOn

theorem fixed_case (hf : Involutive f) (hg : Involutive g) (hs : Closed f s)
    (he : ∀ a, r (f a) = g (r a)) {x : B} (hx : g x = x) :
    2*(after f g r s x).card = (fiber r s x).card + (fixed f (fiber r s x)).card := by
  rw [quotient_fiber hf hg hs he]
  apply correction hf
  intro y hy
  obtain ⟨h1,h2⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hs _ h1, by rw [he,h2,hx]⟩

theorem free_above (he : ∀ a, r (f a) = g (r a)) (h : ∀ y ∈ s, g (r y) ≠ r y) :
    ∀ y ∈ s, f y ≠ y := by
  intro y hy eq
  exact h _ hy ((he y).symm.trans (congrArg r eq))

theorem mean {t : Finset B} (hf : Involutive f) (hg : Involutive g)
    (hs : Closed f s) (ht : Closed g t) (he : ∀ a, r (f a) = g (r a))
    (hr : ∀ y ∈ s, r y ∈ t) (h : ∀ x ∈ t, g x ≠ x) :
    ((classes f s).card:ℝ) / (classes g t).card = (s.card:ℝ) / t.card := by
  rw [← free_count hf hs (free_above he (fun y hy => h _ (hr y hy))),
      ← free_count hg ht h, Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact (mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)).symm

end
end R2D209.Fibers
