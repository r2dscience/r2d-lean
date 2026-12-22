import R2DProofs.Exhaustion
import R2DProofs.CarryCapacity

/-!
# One fixed carry relation applied at the positions of finite records

Every comparison has finitely many answers. All records in the common
domain have finite length. There is no common bound on their lengths.
The new split can always be witnessed by two records of the same length
with identical earlier peer choices. It coexists with interchangeability
of every pair in every earlier carry fiber.
-/
set_option autoImplicit false
namespace R2D.Proofs.PeerTests
open R2D.PartI.Carry R2D.Proofs CarryCapacity

variable {n : ℕ}

/-- Two peers in a single position of a finite candidate tuple. -/
def pair (x : Joint n) (i : Fin n) (a : Bool) : Bool :=
  if a then x.2 i else x.1 i

theorem compatible (x : Joint n) (i : Fin n) :
    Example.parity (merge n x i) (pair x i) := rfl

/-- Any choice of representative carries the enclosing agreement class. -/
def readAt (x : Joint n) (i : Fin n) (a : Bool) : Reading Example.parity :=
  ⟨merge n x i, ⟨a,pair x i a⟩, representative (compatible x i) a⟩

theorem carries (x : Joint n) (i : Fin n) (a : Bool) :
    kappa (readAt x i a) = merge n x i := representative_carry (compatible x i) a

/-- The complete comparison domain is a disjoint union of finite domains. -/
abbrev Record := Σ k : ℕ, Joint k

/-- None means this position lies outside the specified finite record. -/
def test (j : ℕ) (r : Record) : Option Bool :=
  if h : j < r.1 then some (kappa (readAt r.2 ⟨j,h⟩ false)) else none

theorem test_at (x : Joint n) (j : ℕ) (h : j < n) :
    test j ⟨n,x⟩ = some (merge n x ⟨j,h⟩) := by
  simp [test,h,carries]

theorem all_equal (x y : Joint n) :
    (∀ j, test j ⟨n,x⟩ = test j ⟨n,y⟩) ↔ merge n x = merge n y := by
  constructor
  · intro h
    funext j
    have v := h j.val
    rw [test_at x _ j.isLt,test_at y _ j.isLt] at v
    exact Option.some.inj v
  · intro h j
    by_cases k : j < n
    · rw [test_at x j k,test_at y j k,h]
    · simp [test,k]

/-- Both possibilities for either local peer occur in every complete
outcome class. All pairs outside the selected position can be fixed. -/
theorem interchangeable (x : Joint n) (i : Fin n) :
    ∃ y : Joint n, (∀ j, test j ⟨n,x⟩ = test j ⟨n,y⟩) ∧
      (∀ a, pair y i a ≠ pair x i a) ∧
      ∀ t, t ≠ i → pair y t = pair x t := by
  let y : Joint n := (fun t => if t = i then !(x.1 t) else x.1 t,
                       fun t => if t = i then !(x.2 t) else x.2 t)
  refine ⟨y,(all_equal _ _).mpr ?_,?_,?_⟩
  · funext t
    by_cases h : t = i
    · subst t
      simp only [merge,y,if_pos rfl]
      cases x.1 i <;> cases x.2 i <;> rfl
    · simp [merge,y,h]
  · intro a
    cases a <;> simp [pair,y]
  · intro t h
    funext a
    simp [pair,y,h]

/-- Even supplying the record length and every comparison cannot recover
a peer value. -/
theorem peer_lost (i : Fin n) (a : Bool) :
    ¬ Determines (fun x : Joint n => fun j => test j ⟨n,x⟩) (fun x => pair x i a) := by
  intro h
  let x : Joint n := (fun _ => false,fun _ => false)
  obtain ⟨y,s,d,_⟩ := interchangeable x i
  exact d a ((determines_iff _ _).mp h x y (funext s)).symm

/-- Every existing prefix of a fixed length can split at the next position
without changing the other peer pairs anywhere in that record. -/
theorem split_at (x : Joint n) (i : Fin n) :
    ∃ y : Joint n, (∀ t, t ≠ i → pair x t = pair y t) ∧
      (∀ j < i.val, test j ⟨n,x⟩ = test j ⟨n,y⟩) ∧
      test i.val ⟨n,x⟩ ≠ test i.val ⟨n,y⟩ := by
  let y : Joint n := (x.1,fun t => if t = i then !(x.2 t) else x.2 t)
  refine ⟨y,?_,?_,?_⟩
  · intro t h
    funext a
    simp [pair,y,h]
  · intro j hj
    have l := hj.trans i.isLt
    have d : (⟨j,l⟩ : Fin n) ≠ i := fun h => hj.ne (congrArg Fin.val h)
    rw [test_at x j l,test_at y j l]
    simp [merge,y,d]
  · rw [test_at x _ i.isLt,test_at y _ i.isLt]
    simp only [merge,y,Fin.eta,if_pos rfl]
    cases x.1 i <;> cases x.2 i <;> decide

/-- The same finite comparison domain admits exactly n consecutive
strict splits in this order when the record length is n. -/
theorem horizon (n k : ℕ) :
    Exhaustion.Fresh (fun j (x : Joint n) => test j ⟨n,x⟩) id k ↔ k < n := by
  constructor
  · rintro ⟨x,y,_,d⟩
    by_contra h
    exact d (by simp [test,h])
  · intro h
    let x : Joint n := (fun _ => false,fun _ => false)
    obtain ⟨y,_,old,new⟩ := split_at x ⟨k,h⟩
    exact ⟨x,y,old,new⟩

theorem fresh (k : ℕ) : Exhaustion.Fresh test id k := by
  obtain ⟨x,y,old,new⟩ := (horizon (k+1) k).mpr (Nat.lt_succ_self _)
  exact ⟨⟨k+1,x⟩,⟨k+1,y⟩,old,new⟩

theorem unending : ¬ Exhaustion.Exhausts test := fun h => h ⟨id,fresh⟩

/-- Keep all answers up to, but excluding, the indicated position. -/
def panel (k : ℕ) (r : Record) : Fin k → Option Bool :=
  fun i => test i.val r

theorem retains (k m : ℕ) (h : k ≤ m) : Determines (panel m) (panel k) := by
  apply (determines_iff _ _).mpr
  intro r s e
  funext i
  exact congrFun e ⟨i.val,i.isLt.trans_le h⟩

theorem strictly_refines (k : ℕ) : ¬ Determines (panel k) (panel (k+1)) := by
  obtain ⟨x,y,old,new⟩ := fresh k
  intro h
  have e : panel k x = panel k y := funext fun i => old i.val i.isLt
  exact new (congrFun ((determines_iff _ _).mp h x y e) ⟨k,Nat.lt_succ_self _⟩)

/-- The panels are themselves finite, nested readings. -/
theorem nested :
    (∀ k, Finite (Set.range (panel (k+1)))) ∧
    ∀ k, Exhaustion.Fresh (fun i => panel (i+1)) id k := by
  refine ⟨fun _ => by infer_instance,fun k => ?_⟩
  obtain ⟨x,y,old,new⟩ := fresh k
  refine ⟨x,y,?_,?_⟩
  · intro j hj
    funext i
    exact old i.val (i.isLt.trans_le hj)
  · intro e
    exact new (congrFun e ⟨k,Nat.lt_succ_self _⟩)

/-- Retain an additional finite block of comparisons. -/
def append {m : ℕ} (x : Joint n) (u : Joint m) : Joint (n+m) :=
  (Fin.append x.1 u.1, Fin.append x.2 u.2)

/-- The full class of an extension agrees exactly when both the old
and new blocks agree in their respective enclosing classes. -/
theorem append_iff {m : ℕ} (x y : Joint n) (u v : Joint m) :
    merge (n+m) (append x u) = merge (n+m) (append y v) ↔
    merge n x = merge n y ∧ merge m u = merge m v := by
  constructor
  · intro e
    constructor
    · funext i
      simpa [merge,append] using congrFun e (Fin.castAdd m i)
    · funext i
      simpa [merge,append] using congrFun e (Fin.natAdd n i)
  · rintro ⟨a,b⟩
    funext i
    cases i using Fin.addCases with
    | left t => simpa [merge,append] using congrFun a t
    | right t => simpa [merge,append] using congrFun b t

/-- Every equal-length equivalent pair remains equivalent under *every*
common finite continuation. With different continuations any split is
accounted for entirely by the difference between their new classes. -/
theorem extension_iff {m : ℕ} {x y : Joint n}
    (old : ∀ j, test j ⟨n,x⟩ = test j ⟨n,y⟩) (u v : Joint m) :
    (∀ j, test j ⟨n+m,append x u⟩ = test j ⟨n+m,append y v⟩) ↔
    merge m u = merge m v := by
  rw [all_equal,append_iff,and_iff_right ((all_equal x y).mp old)]

end R2D.Proofs.PeerTests
