import R2DProofs.IndividualCycles
import R2DProofs.AllPatterns

/-!
# A distinction missing after every comparison

All admitted records and the question to be answered are fixed throughout.
Non-recovery from a whole family of readings requires one pair that survives
every comparison. A succession of different pairs need not suffice.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace R2D.Proofs.PersistentLoss
open R2D.PartI.Carry JointCapacity CountedContext RefinementLimit

variable {X Z I : Type} {Y : I → Type} (q : (i : I) → X → Y i) (u : X → Z)

/-- The hidden distinction is fixed while the tests range over the family. -/
theorem fixed_pair :
    ¬ Determines (fun x i => q i x) u ↔
    ∃ x y, (∀ i, q i x = q i y) ∧ u x ≠ u y := by
  rw [determines_iff]
  push_neg
  exact ⟨fun ⟨x,y,a,d⟩ => ⟨x,y,congrFun a,d⟩,
    fun ⟨x,y,a,d⟩ => ⟨x,y,funext a,d⟩⟩

/-- If every finite panel fits a common capacity K, ambiguity on each
panel of at most K - 1 chosen tests implies one pair on all tests.
This is a bound on selections, not on an arbitrary observation order. -/
theorem small_panels {K : ℕ} (h : FinitePanels q K) :
    ¬ Determines (fun x i => q i x) u ↔
    ∀ s : Finset I, s.card ≤ K - 1 → ∃ x y, Agree q s x y ∧ u x ≠ u y := by
  rw [fixed_pair]
  constructor
  · rintro ⟨x,y,a,d⟩ _ _
    exact ⟨x,y,fun i _ => a i,d⟩
  · intro amb
    obtain ⟨s,b,c⟩ := finite_basis q h
    obtain ⟨x,y,a,d⟩ := amb s b
    exact ⟨x,y,c x y a,d⟩

theorem finite_owner [Fintype X] :
    ¬ Determines (fun x i => q i x) u ↔
    ∀ s : Finset I, s.card ≤ Fintype.card X - 1 →
      ∃ x y, Agree q s x y ∧ u x ≠ u y :=
  small_panels q u (owner q)

def parity (n : ℕ) := decide (n % 2 = 0)

theorem adjacent (n : ℕ) : parity n ≠ parity (n+1) := by
  unfold parity
  by_cases h : n % 2 = 0
  · simp [h,show (n+1) % 2 ≠ 0 by omega]
  · simp [h,show (n+1) % 2 = 0 by omega]

/-- For a binary question about K = n+1 possible counts, all n threshold
tests are necessary. The complete family determines parity and the exact
count. Even a binary target therefore attains the small-panel bound. -/
theorem sharp_binary (n : ℕ) :
    let Q := fun i (x : Fin (n+1)) => threshold i x.val
    let U := fun x : Fin (n+1) => parity x.val
    FinitePanels Q (n+1) ∧ Determines (fun x i => Q i x) U ∧
    ∀ s : Finset ℕ, s.card < n → ∃ x y, Agree Q s x y ∧ U x ≠ U y := by
  dsimp only
  refine ⟨by simpa using owner (fun i (x : Fin (n+1)) => threshold i x.val),
    (determines_iff _ _).mpr ?_,?_⟩
  · intro x y a
    have b : threshold x.val x.val = threshold x.val y.val := congrFun a x.val
    have c : threshold y.val x.val = threshold y.val y.val := congrFun a y.val
    simp [threshold] at b c
    exact congrArg parity (by omega)
  · intro s hs
    have miss : ¬ Finset.range n ⊆ s := by
      intro h
      have k := Finset.card_le_card h
      rw [Finset.card_range] at k
      omega
    obtain ⟨i,hi,no⟩ := Finset.not_subset.mp miss
    have lt := Finset.mem_range.mp hi
    refine ⟨⟨i,by omega⟩,⟨i+1,by omega⟩,?_,adjacent i⟩
    intro j hj
    have ne : j ≠ i := fun h => no (h ▸ hj)
    simp [threshold]
    omega

variable {M A : Type} (r : X → M) (E : Counter A X)

/-- Local counted comparisons allow a certificate of persistent loss
whenever a suitable stable relation is supplied. In the reverse direction
the full relation itself always certifies a persistent pair. -/
theorem stable_pair (h : LocalComparisons.Local E) :
    ¬ Determines (fun x n => answer r E n x) u ↔
    ∃ R, Stable r E R ∧ ∃ x y, R x y ∧ u x ≠ u y := by
  rw [LocalComparisons.survives]
  push_neg
  constructor
  · intro a
    exact ⟨Full r E,LocalComparisons.full_stable r E h,a⟩
  · rintro ⟨R,t,x,y,e,d⟩
    exact ⟨x,y,fun n => required r E t n x y e,d⟩

/-- For complete rounds a common ceiling gives an explicit deadline
for testing one proposed loss, without testing all further depths. -/
theorem deadline_test [∀ n, Fintype (Level r E n)] (K : ℕ)
    (b : ∀ n, Fintype.card (Level r E n) ≤ K) :
    ¬ Determines (fun x n => answer r E n x) u ↔
    ∃ x y, same r E (K - Fintype.card (Level r E 0)) x y ∧ u x ≠ u y := by
  rw [LocalComparisons.survives, (complete_iff r E _).mp (deadline r E K b)]
  push_neg
  rfl

section Limits

/-- For a specified value of the distinction, a nested chain of classes
which admit that value has a common admitted representative with that
same value. This condition on compatibility does not require an observation
of the missing distinction. -/
def RealizesEach :=
  ∀ z : Z, ∀ w : ℕ → X, CompatibleLimits.Chain r E w →
    (∀ n, ∃ x, same r E n (w n) x ∧ u x = z) →
    ∃ x, (∀ n, same r E n (w n) x) ∧ u x = z

/-- Finitely many alternatives and an indefinitely repeatable choice. -/
private theorem recurring {B : Type} [Finite B] (P : B → ℕ → Prop)
    (mono : ∀ b i j, i ≤ j → P b j → P b i) (h : ∀ j, ∃ b, P b j) :
    ∃ b, ∀ j, P b j := by
  letI : Fintype B := Fintype.ofFinite B
  by_contra! e
  choose k no using e
  obtain ⟨b,p⟩ := h (Finset.univ.sup k)
  exact no b (mono b _ _ (Finset.le_sup (f := k) (Finset.mem_univ b)) p)

private def Pairs (s : Z × Z) (n : ℕ) (w : X) :=
  ∀ k, ∃ x y, same r E n w x ∧ same r E (n+k) x y ∧
    (u x,u y) = s ∧ s.1 ≠ s.2

variable (fin : ∀ n, Finite (Level r E n))
include fin

private theorem advance {s : Z × Z} {n : ℕ} {w : X} (h : Pairs u r E s n w) :
    ∃ v, same r E n w v ∧ Pairs u r E s (n+1) v := by
  letI := fin (n+1)
  let P := fun (b : Level r E (n+1)) (k : ℕ) =>
    ∃ x y, mark r E (n+1) x = b ∧ same r E n w x ∧ same r E (n+1+k) x y ∧
      (u x,u y) = s ∧ s.1 ≠ s.2
  have mono : ∀ b i j, i ≤ j → P b j → P b i := by
    rintro b i j le ⟨x,y,a,t,e,c⟩
    exact ⟨x,y,a,t,earlier r E (by omega) e,c⟩
  have many (k : ℕ) : ∃ b, P b k := by
    obtain ⟨x,y,t,e,c⟩ := h (k+1)
    exact ⟨_,x,y,rfl,t,earlier r E (by omega) e,c⟩
  obtain ⟨b,p⟩ := recurring P mono many
  obtain ⟨v,_,a,t,_⟩ := p 0
  refine ⟨v,t,fun k => ?_⟩
  obtain ⟨x,y,d,_,e,c⟩ := p k
  exact ⟨x,y,(mark_eq _ _ _ _ _).mp (a.trans d.symm),e,c⟩

/-- Finite levels and realization of chains separately for each target
value suffice. No common bound on the number of classes is needed. -/
theorem compatible_limit [Finite Z] (h : RealizesEach u r E) :
    ¬ Determines (fun x n => answer r E n x) u ↔
    ∀ n, ¬ Determines (answer r E n) u := by
  rw [LocalComparisons.survives]
  constructor
  · intro k n d
    apply k
    exact fun x y e => (determines_iff _ _).mp d x y ((answer_eq _ _ _ _ _).mpr (e n))
  · intro atEach recover
    letI : Fintype (Level r E 0) := @Fintype.ofFinite _ (fin 0)
    letI : Fintype Z := Fintype.ofFinite Z
    let P := fun (b : Level r E 0 × Z × Z) (k : ℕ) =>
      ∃ x y, mark r E 0 x = b.1 ∧ same r E k x y ∧ (u x,u y) = b.2 ∧ b.2.1 ≠ b.2.2
    have mono : ∀ b i j, i ≤ j → P b j → P b i := by
      rintro b i j le ⟨x,y,a,e,c⟩
      exact ⟨x,y,a,earlier r E le e,c⟩
    have many (k : ℕ) : ∃ b, P b k := by
      have t := atEach k
      rw [determines_iff] at t
      push_neg at t
      obtain ⟨x,y,e,d⟩ := t
      exact ⟨(mark r E 0 x,u x,u y),x,y,rfl,(answer_eq _ _ _ _ _).mp e,rfl,d⟩
    obtain ⟨b,p⟩ := recurring P mono many
    obtain ⟨z,_,a,_,_,ne⟩ := p 0
    have first : Pairs u r E b.2 0 z := by
      intro k
      obtain ⟨x,y,d,e,c⟩ := p k
      exact ⟨x,y,(mark_eq _ _ _ _ _).mp (a.trans d.symm),by simpa using e,c⟩
    let C := fun n => {w : X // Pairs u r E b.2 n w}
    have step (n : ℕ) (x : C n) : ∃ y : C (n+1), same r E n x.val y.val := by
      obtain ⟨v,i,j⟩ := advance u r E fin x.property
      exact ⟨⟨v,j⟩,i⟩
    choose next ok using step
    let w : (n : ℕ) → C n := Nat.rec (motive := C) ⟨z,first⟩ next
    have chain : CompatibleLimits.Chain r E (fun n => (w n).val) := fun n => ok n (w n)
    obtain ⟨x,hx,cx⟩ := h b.2.1 _ chain (fun n => by
      obtain ⟨x,y,e,_,c,_⟩ := (w n).property 0
      exact ⟨x,e,congrArg Prod.fst c⟩)
    obtain ⟨y,hy,cy⟩ := h b.2.2 _ chain (fun n => by
      obtain ⟨x,y,e,t,c,_⟩ := (w n).property 0
      exact ⟨y,(equiv r E n).trans e t,congrArg Prod.snd c⟩)
    exact ne (cx.symm.trans ((recover x y (fun n =>
      (equiv r E n).trans ((equiv r E n).symm (hx n)) (hy n))).trans cy))

end Limits

/-- The extra hypothesis concerns each answer separately. It follows
from realization of the visible chains when every individual record
admits some finite depth that already settles the specified answer. -/
theorem each_of_pointwise (real : CompatibleLimits.Realizes r E)
    (pointwise : ∀ x, ∃ n, ∀ y, same r E n x y → u x = u y) :
    RealizesEach u r E := by
  intro z w c hz
  obtain ⟨x,hx⟩ := real w c
  obtain ⟨k,t⟩ := pointwise x
  obtain ⟨y,e,d⟩ := hz k
  exact ⟨x,hx,(t y ((equiv r E k).trans ((equiv r E k).symm (hx k)) e)).trans d⟩

/-- On a domain realizing every visible chain, individual finite access
to a finite answer already gives a common finite depth. -/
theorem uniform_target [Finite Z] (fin : ∀ n, Finite (Level r E n))
    (real : CompatibleLimits.Realizes r E) :
    (∀ x, ∃ n, ∀ y, same r E n x y → u x = u y) ↔
      ∃ n, Determines (answer r E n) u := by
  constructor
  · intro individual
    by_contra! no
    have h := (compatible_limit u r E fin (each_of_pointwise u r E real individual)).mpr no
    apply h
    apply (LocalComparisons.survives _ _ _).mpr
    intro x y e
    obtain ⟨n,k⟩ := individual x
    exact k y (e n)
  · rintro ⟨n,k⟩ x
    exact ⟨n,fun y h => (determines_iff _ _).mp k _ _ ((answer_eq _ _ _ _ _).mpr h)⟩

section BinarySequences
open RepeatedMark AllPatterns

def hasMark (x : Cut Pattern) := decide (∃ i, x.1 i = true)

/-- The fully blank sequence exists. Each of its finite prefixes
also admits a sequence having a mark, but no marked sequence agrees
with every one of its prefixes. Visible chain realization alone fails
to preserve the answer-conditioned ambiguity. -/
theorem visible_alone :
    CompatibleLimits.Realizes read AllPatterns.E ∧
    (∀ n, ¬ Determines (answer read AllPatterns.E n) hasMark) ∧
    Determines (fun x n => answer read AllPatterns.E n x) hasMark ∧
    ¬ RealizesEach hasMark read AllPatterns.E := by
  have no (n : ℕ) : ¬ Determines (answer read AllPatterns.E n) hasMark := by
    let x : Cut Pattern := (fun _ => false,false)
    let y : Cut Pattern := (fun i => decide (i = n+1),false)
    have h : same read AllPatterns.E n x y := by
      apply (agree _ _ _).mpr
      intro i hi
      simp [x,y,show i ≠ n+1 by omega]
    intro k
    have e := (determines_iff _ _).mp k x y ((answer_eq _ _ _ _ _).mpr h)
    simp [hasMark,x,y] at e
  have yes : Determines (fun x n => answer read AllPatterns.E n x) hasMark := by
    apply (LocalComparisons.survives _ _ _).mpr
    intro x y e
    have t : x.1 = y.1 := funext fun i => (agree _ _ _).mp (e i) i le_rfl
    simp [hasMark,t]
  exact ⟨AllPatterns.complete,no,yes,fun h =>
    (compatible_limit _ _ _ AllPatterns.finite h).mpr no yes⟩
end BinarySequences

section Wheels
open RepeatedMark FiniteCycles

def evenDistance (x : Cut Slot) := parity x.1.rem

/-- At any finite depth n take two starts on the same wheel of period n+3.
Both are blank through n and the remaining distances have opposite parity. -/
theorem different_starts (n : ℕ) :
    ∃ x y, x.1.width = n+2 ∧ y.1.width = n+2 ∧
      atDepth n x y ∧ evenDistance x ≠ evenDistance y := by
  let x : Slot := ⟨n+2,n+1,by omega⟩
  let y : Slot := ⟨n+2,n+2,le_rfl⟩
  refine ⟨(x,false),(y,false),rfl,rfl,(window _ _ _ _ _).mpr ?_,adjacent (n+1)⟩
  intro j hj
  have a := marked x (j := j) (by show j ≤ n+1; omega)
  have b := marked y (j := j) (by show j ≤ n+2; omega)
  simp only [show x.rem = n+1 from rfl,show y.rem = n+2 from rfl,
    show j ≠ n+1 by omega,show j ≠ n+2 by omega] at a b
  exact (Bool.eq_false_iff.mpr a.mp).trans (Bool.eq_false_iff.mpr b.mp).symm

/-- Finite cycles have two interchangeable realizations per advance.
No finite depth settles parity uniformly. The complete family settles
it, while the identity of the local choice remains unrecoverable. -/
theorem moving_pairs :
    (∀ n, ¬ Determines (answer read FiniteCycles.E n) evenDistance) ∧
    Determines (fun x n => answer read FiniteCycles.E n x) evenDistance ∧
    ¬ Determines (fun x n => answer read FiniteCycles.E n x) (fun x => x.2) := by
  refine ⟨?_,(LocalComparisons.survives _ _ _).mpr ?_,FiniteCycles.source_lost⟩
  · intro n recover
    obtain ⟨x,y,_,_,h,d⟩ := different_starts n
    exact d ((determines_iff _ _).mp recover x y ((answer_eq _ _ _ _ _).mpr h))
  · intro x y agree
    exact congrArg (fun p : Slot => parity p.rem) ((full_eq _ _).mp agree)

/-- On the finite wheels each position individually settles parity. -/
theorem individual_parity : ∀ x, ∃ n, ∀ y, atDepth n x y → evenDistance x = evenDistance y := by
  intro x
  obtain ⟨n,k⟩ := IndividualCycles.individually x
  exact ⟨n,fun y e => congrArg (fun p : Slot => parity p.rem) ((full_eq _ _).mp (k y e))⟩

end Wheels
end R2D.Proofs.PersistentLoss
