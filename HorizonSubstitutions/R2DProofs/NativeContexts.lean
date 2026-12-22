import R2DProofs.ConservedSplits
import R2DPartI.Carry

/-!
# Native replacement with complete comparison domains

At level n the occurrence classes are the admitted patterns of n binary
relations. Each class has two native realizations. An enclosing comparison
specifies both adjacent native reads and the additional context. All
adjacent domains are projections of explicitly admitted finite wholes.
No map transporting individual identities is required.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace R2D.Proofs.NativeContexts
open R2D.PartI R2D.PartI.Carry R2D.Proofs.ConservedSplits

abbrev Native (n : ℕ) := Word n × Bool
def owner (n : ℕ) : Boundary (Native n) (Word n) := Boundary.unrestricted Prod.fst

abbrev Domain (n : ℕ) := Word (n+1) × Bool × Bool
variable {n N : ℕ}

def old (d : Domain n) : Native n := (drop n d.1,d.2.1)
def newRead (d : Domain n) : Native (n+1) := (d.1,d.2.2)
def context (d : Domain n) := d.1 (Fin.last n)
def before (d : Domain n) := (old d).1
def after (d : Domain n) := (newRead d).1

theorem two (n : ℕ) (z : Word n) : fiberCount (Prod.fst : Native n → Word n) z = 2 := by
  let e : {x : Native n // x.1 = z} ≃ Bool :=
    ⟨fun x => x.val.2,fun i => ⟨(z,i),rfl⟩,
      fun x => Subtype.ext (Prod.ext x.property.symm rfl),fun _ => rfl⟩
  unfold fiberCount
  apply Eq.trans _ Fintype.card_bool
  refine @Fintype.card_congr _ _ ?_ ?_ e

theorem native_count (n : ℕ) (z : Word n) : (owner n).W z = 2 := by
  rw [owner,Boundary.unrestricted_W,two]

theorem total (n : ℕ) : (owner n).theta = 2^n * 2 := by
  rw [Boundary.theta_all _ (fun _ => trivial),Fintype.card_prod,word_count,Fintype.card_bool]

/-- Counts of native realizations double under every old regrouping.
The new and old native units are counted separately. -/
theorem ratio {V : Type} (f : Word n → V) (v : V) :
    fiberCount ((f ∘ drop n) ∘ (Prod.fst : Native (n+1) → Word (n+1))) v =
      2 * fiberCount (f ∘ (Prod.fst : Native n → Word n)) v := by
  rw [Inherited.common_count _ _ (two _),Inherited.common_count _ f (two _),
    (relative n f).2]

theorem before_onto (n : ℕ) : Function.Surjective (@old n) := by
  rintro ⟨z,a⟩
  exact ⟨((extensions z false).val,a,false),Prod.ext (extensions z false).property rfl⟩

theorem after_onto (n : ℕ) : Function.Surjective (@newRead n) :=
  fun x => ⟨(x.1,false,x.2),rfl⟩

/-- The old class is readable from the new class. -/
theorem survives (n : ℕ) : Determines (@after n) before :=
  (determines_iff _ _).mpr fun _ _ e => congrArg (drop n) e

/-- Equality of the new class is exactly agreement on the old
class and on the new enclosing context. -/
theorem exact (x y : Domain n) :
    after x = after y ↔ before x = before y ∧ context x = context y := by
  constructor
  · intro e
    exact ⟨congrArg (drop n) e,congrFun e (Fin.last n)⟩
  · rintro ⟨e,h⟩
    funext i
    cases i using Fin.lastCases with
    | last => exact h
    | cast i => exact congrFun e i

/-- For each old native realization, both enclosing answers occur. -/
theorem split (x : Native n) :
    ∃ d e : Domain n, old d = x ∧ old e = x ∧ after d ≠ after e := by
  let k := extensions x.1
  refine ⟨((k false).val,x.2,false),((k true).val,x.2,false),
    Prod.ext (k false).property rfl,Prod.ext (k true).property rfl,?_⟩
  exact fun h => Bool.false_ne_true (k.injective (Subtype.ext h))

theorem strict (n : ℕ) : ¬ Determines (@before n) after := by
  obtain ⟨d,e,a,b,c⟩ := split (n := n) (fun _ => false,false)
  exact fun h => c ((determines_iff _ _).mp h d e (congrArg Prod.fst (a.trans b.symm)))

/-- Even the full new native realization and context do not recover
the individual old source. -/
theorem lost (n : ℕ) : ¬ Determines (fun d : Domain n => (newRead d,context d)) old := by
  intro h
  let w : Word (n+1) := fun _ => false
  have k := (determines_iff _ _).mp h (w,false,false) (w,true,false) rfl
  exact Bool.false_ne_true (congrArg Prod.snd k)

/-- A complete comparison through N, including an independently
allowed realization of every native occurrence. -/
abbrev Whole (N : ℕ) := Word N × (Fin (N+1) → Bool)

def entry (h : n ≤ N) (x : Whole N) : Native n :=
  (fun i => x.1 ⟨i.val,by omega⟩,x.2 ⟨n,by omega⟩)

def link (h : n < N) (x : Whole N) : Domain n :=
  (fun i => x.1 ⟨i.val,by omega⟩,x.2 ⟨n,by omega⟩,x.2 ⟨n+1,by omega⟩)

theorem adjacent (h : n < N) (x : Whole N) :
    old (link h x) = entry h.le x ∧ newRead (link h x) = entry h x := ⟨rfl,rfl⟩

theorem covered (h : n < N) : Function.Surjective (link h) := by
  rintro ⟨w,a,b⟩
  let z : Word N := fun i => if k : i.val < n+1 then w ⟨i.val,k⟩ else false
  let s : Fin (N+1) → Bool := fun i => if i.val = n then a else b
  refine ⟨(z,s),Prod.ext ?_ ?_⟩
  · funext i
    simp [link,z,i.isLt]
  · simp [link,s]

/-- Even when a whole chain is supplied, the full list of readable
patterns leaves every native source choice open. -/
theorem chain_loss (h : n ≤ N) (x : Whole N) :
    ∃ y : Whole N, (∀ j : ℕ, ∀ hj : j ≤ N, (entry hj x).1 = (entry hj y).1) ∧
      (entry h x).2 ≠ (entry h y).2 := by
  refine ⟨(x.1,fun i => if i.val = n then !(x.2 i) else x.2 i),fun _ _ => rfl,?_⟩
  simp [entry]

end R2D.Proofs.NativeContexts
