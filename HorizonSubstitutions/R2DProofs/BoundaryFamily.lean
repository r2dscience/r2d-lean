import R2DProofs.Uniform
import R2DProofs.History
import R2DProofs.Exhaustion

/-!
# A family of finite receiving boundaries

One fixed boundary is a special case of a family with a common upper bound.
The counts under comparison may come from distinct source domains.
The comparison model lets each axis use the receiver separately.
-/
set_option autoImplicit false
noncomputable section
namespace R2D.Proofs.BoundaryFamily
open R2D.PartI R2D.Proofs FixedRead Filter
variable {X M : ℕ → Type} [∀ n, Fintype (X n)] (B : (n : ℕ) → Boundary (X n) (M n))

def AlwaysSeparates :=
  ∀ D R : ℕ → ℕ, (∀ n, 0 < D n) → (∀ n, 0 < R n) →
    Tendsto (Relative.contrast D R) atTop atTop →
    ∀ᶠ n in atTop, Receiver.Can (B n) (max (D n) (R n)) (D n) ∧
     ¬ Receiver.Can (B n) (max (D n) (R n)) (R n)

/-- Holds for any prescribed family and its original order. -/
theorem exact_criterion (h : ∀ n, 2 ≤ capacity (B n)) :
    AlwaysSeparates B ↔ ∃ K, ∀ n, capacity (B n) ≤ K := by
  let b := fun n => capacity (B n) - 1
  have hb (n : ℕ) : 0 < b n := Nat.sub_pos_of_lt (h n)
  have eq : AlwaysSeparates B ↔ Uniform.Universal b := by
    have stage (n d r : ℕ) (hd : 0 < d) (hr : 0 < r) :
        (Receiver.Can (B n) (max d r) d ∧ ¬ Receiver.Can (B n) (max d r) r) ↔
        MetricRead.OnlyFirst (b n) d r :=
      (Receiver.only_iff (B n) (h n) hd hr).trans (MetricRead.first_iff hd hr (hb n)).symm
    exact ⟨fun a D R hd hr t => (a D R hd hr t).mono
      fun n e => (stage n _ _ (hd n) (hr n)).mp e,
      fun a D R hd hr t => (a D R hd hr t).mono
      fun n e => (stage n _ _ (hd n) (hr n)).mpr e⟩
  rw [eq,Uniform.universal_iff b hb]
  constructor
  · rintro ⟨K,k⟩
    exact ⟨K+1,fun n => by have z := k n; unfold b at z; omega⟩
  · rintro ⟨K,k⟩
    exact ⟨K,fun n => (Nat.sub_le _ _).trans (k n)⟩

/-- A fixed finite list of finite allowances also supplies a ceiling.
The same allowance may be selected any number of times. -/
theorem finite_menu {J : Type} [Fintype J] (size : J → ℕ) (which : ℕ → J)
    (h : ∀ n, 2 ≤ capacity (B n)) (u : ∀ n, capacity (B n) ≤ size (which n)) :
    AlwaysSeparates B := by
  apply (exact_criterion B h).mpr
  exact ⟨Finset.univ.sup size,fun n =>
    (u n).trans (Finset.le_sup (f := size) (Finset.mem_univ (which n)))⟩

/-- Each class has two interchangeable realizations, for every size. -/
def paired (k : ℕ) : Boundary (Fin k × Bool) (Fin k) := Boundary.unrestricted Prod.fst

theorem paired_capacity (k : ℕ) : capacity (paired k) = k := by
  have h : Function.Surjective (paired k).classify := fun i => ⟨⟨(i,false),trivial⟩,rfl⟩
  have e : Set.range (paired k).classify ≃ Fin k :=
    ⟨Subtype.val,fun i => ⟨i,h i⟩,fun _ => rfl,fun _ => rfl⟩
  unfold capacity count
  apply Eq.trans _ (Fintype.card_fin k)
  refine @Fintype.card_congr _ _ ?_ ?_ e

theorem paired_multiplicity (k : ℕ) (i : Fin k) : (paired k).W i = 2 := by
  rw [paired,Boundary.unrestricted_W]
  let e : {x : Fin k × Bool // x.1 = i} ≃ Bool :=
    ⟨fun t => t.val.2,fun j => ⟨(i,j),rfl⟩,
      fun t => Subtype.ext (Prod.ext t.property.symm rfl),fun _ => rfl⟩
  unfold fiberCount
  apply Eq.trans _ Fintype.card_bool
  refine @Fintype.card_congr _ _ ?_ ?_ e

theorem changing : ¬ AlwaysSeparates (fun n => paired (n+2)) := by
  rw [exact_criterion _ (by intro n; rw [paired_capacity]; omega)]
  rintro ⟨K,h⟩
  have v := h K
  rw [paired_capacity] at v
  omega

/-- One position short of the required count makes a difference at
every stage, even for the same fixed finite boundary of the history example. -/
theorem three :
    capacity History.B = 3 ∧ Receiver.Fits History.B 2 ∧ ¬ Receiver.Fits History.B 3 ∧
    (Receiver.Can History.B 3 3 ∧ ¬ Receiver.Can History.B 3 1) := by
  have k : capacity History.B = 3 := paired_capacity 3
  have u : 0 < capacity History.B := by omega
  rw [Receiver.fits_iff,Receiver.fits_iff,Receiver.span_iff _ u _ (by decide),
    Receiver.span_iff _ u _ (by decide),k]
  decide

/-- This one three-state boundary loses a comparison at a constant
ratio. That observation does not imply divergence. -/
theorem constant_ratio :
    (∀ᶠ _n : ℕ in atTop, Receiver.Can History.B 3 3 ∧ ¬ Receiver.Can History.B 3 1) ∧
    ¬ Tendsto (Relative.contrast (fun _ => 3) (fun _ => 1)) atTop atTop := by
  refine ⟨Eventually.of_forall (fun _ => three.2.2.2),?_⟩
  exact (Receiver.finite_source _ _ (fun _ => ()) (fun _ => 3) (fun _ => 1)
    (fun _ => rfl) (fun _ => rfl)).1

end R2D.Proofs.BoundaryFamily
