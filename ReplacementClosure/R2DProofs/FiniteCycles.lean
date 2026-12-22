import R2DProofs.RepeatedMark

/-!
# Every pattern closes, but their lengths have no common bound

A cut records the number of unmarked positions per cycle and its
distance to the next marked position (zero at the mark). The domain
indexes comparisons across individually finite patterns. Each pattern
is specified as a whole. A continuation follows that pattern, always
with two interchangeable local choices.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace R2D.Proofs.FiniteCycles
open CountedContext RepeatedMark

structure Slot where
  width : ℕ
  rem : ℕ
  ok : rem ≤ width

instance : Nonempty Slot := ⟨⟨0,0,le_rfl⟩⟩

def flag (x : Slot) := decide (x.rem = 0)
def step (x : Slot) : Slot :=
  ⟨x.width, if x.rem = 0 then x.width else x.rem - 1, by have := x.ok; split <;> omega⟩

abbrev read := view flag
abbrev E := count step
abbrev atDepth := same read E

theorem slot_eq {x y : Slot} (p : x.width = y.width) (q : x.rem = y.rem) : x = y := by
  cases x
  cases y
  simp_all

theorem width (x : Slot) (j : ℕ) : (walk step j x).width = x.width := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact ih (step x)

theorem down (x : Slot) {j : ℕ} (h : j ≤ x.rem) :
    (walk step j x).rem = x.rem-j := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    have k : (step x).rem = x.rem-1 := if_neg (by omega)
    rw [walk,ih (step x) (by omega),k]
    omega

theorem marked (x : Slot) {j : ℕ} (h : j ≤ x.rem) :
    flag (walk step j x) = true ↔ j = x.rem := by
  simp [flag,down x h]
  omega

theorem add (x : Slot) (i j : ℕ) :
    walk step (i+j) x = walk step j (walk step i x) := by
  induction i generalizing x with
  | zero => simp [walk]
  | succ i ih =>
    rw [Nat.succ_add,walk,walk,ih]

/-- Each specified pattern returns after precisely one traversal. -/
theorem returns (x : Slot) : walk step (x.width+1) x = x := by
  apply slot_eq (width x _)
  have p := x.ok
  let y := walk step x.rem x
  have z : y.rem = 0 := by simp [y,down x le_rfl]
  have m : (step y).rem = x.width := by simp [step,z,y,width,down x le_rfl]
  rw [show x.width+1 = x.rem+((x.width-x.rem)+1) by omega,add,walk]
  change (walk step (x.width-x.rem) (step y)).rem = _
  rw [down _ (by omega),m]
  omega

theorem first_mark {x y : Slot} {n : ℕ}
    (e : ∀ j ≤ n, flag (walk step j x) = flag (walk step j y))
    (h : x.rem ≤ n ∨ y.rem ≤ n) : x.rem = y.rem := by
  by_contra ne
  let j := min x.rem y.rem
  have k := e j (by unfold j; omega)
  have f := marked x (min_le_left x.rem y.rem)
  have g := marked y (min_le_right x.rem y.rem)
  change flag (walk step j x) = true ↔ j = x.rem at f
  change flag (walk step j y) = true ↔ j = y.rem at g
  rw [k] at f
  have t := f.symm.trans g
  unfold j at t
  omega

/-- The entire family of readings recovers the period and position,
and still leaves both local realizations interchangeable. -/
theorem full_eq (x y : Cut Slot) : Full read E x y ↔ x.1 = y.1 := by
  rw [full_iff]
  constructor
  · intro h
    have k := first_mark (x := x.1) (y := y.1) (n := x.1.rem) (fun j _ => h j) (Or.inl le_rfl)
    let a := step (walk step x.1.rem x.1)
    let b := step (walk step x.1.rem y.1)
    have v (j : ℕ) : flag (walk step j a) = flag (walk step j b) := by
      have u := h (x.1.rem+(j+1))
      rw [add x.1 x.1.rem (j+1), add y.1 x.1.rem (j+1)] at u
      exact u
    have t := first_mark (x := a) (y := b) (n := a.rem) (fun j _ => v j) (Or.inl le_rfl)
    apply slot_eq _ k
    have q : (walk step x.1.rem y.1).rem = 0 := by rw [down _ k.le,k,Nat.sub_self]
    simp [a,b,step,q,down x.1 le_rfl,width] at t
    exact t
  · intro e i
    rw [e]

theorem source_lost :
    ¬ R2D.PartI.Carry.Determines (fun x n => answer read E n x) (fun x => x.2) :=
  no_source flag step

/-- The two witnesses belong to the very same finite pattern.
Both miss the mark through n. Just one reaches it at n+1. -/
theorem new_pair (n w : ℕ) (h : n+2 ≤ w) :
    ∃ x y : Cut Slot, x.1.width = w ∧ y.1.width = w ∧
      atDepth n x y ∧ ¬ atDepth (n+1) x y := by
  let x : Slot := ⟨w,n+1,by omega⟩
  let y : Slot := ⟨w,n+2,h⟩
  have a : x.rem = n+1 := rfl
  have b : y.rem = n+2 := rfl
  refine ⟨(x,false),(y,false),rfl,rfl,(window _ _ _ _ _).mpr ?_,?_⟩
  · intro j hj
    have tx := marked x (j := j) (by omega)
    have ty := marked y (j := j) (by omega)
    simp only [a,show j ≠ n+1 by omega] at tx
    simp only [b,show j ≠ n+2 by omega] at ty
    exact (Bool.eq_false_iff.mpr tx.mp).trans (Bool.eq_false_iff.mpr ty.mp).symm
  · intro k
    have p := (window _ _ _ _ _).mp k
    have t := first_mark (x := x) (y := y) p (Or.inl (by omega))
    omega

/-- With period w+1 at least two, the exact first sufficient depth
is w-1. A single-mark cycle needs depth zero. -/
theorem fixed_period (n w : ℕ) :
    (∀ x y : Cut Slot, x.1.width = w → y.1.width = w →
      atDepth n x y → Full read E x y) ↔ w ≤ n+1 := by
  constructor
  · intro all
    by_contra! k
    obtain ⟨x,y,p,q,e,d⟩ := new_pair n w k
    exact d (all x y p q e (n+1))
  · intro k x y p q e
    apply (full_eq x y).mpr
    apply slot_eq (p.trans q.symm)
    by_cases h : x.1.rem ≤ n ∨ y.1.rem ≤ n
    · exact first_mark ((window _ _ _ _ _).mp e) h
    · have := x.1.ok
      have := y.1.ok
      omega

theorem never (n : ℕ) : ¬ Settled read E n := by
  obtain ⟨x,y,_,_,e,d⟩ := new_pair n (n+2) le_rfl
  exact fun h => d (((complete_iff _ _ _).mp h ▸ e : Full read E x y) (n+1))

theorem unending : ¬ Exhaustion.Exhausts (answer read E) := by
  rw [exhaustion_iff]
  exact fun ⟨n,k⟩ => never n k

theorem no_finite_reading : ¬ ∃ K, JointCapacity.CommonDomain (answer read E) K :=
  fun ⟨_,h⟩ => unending (Exhaustion.stops _ h)

theorem finite_at_every_depth (n : ℕ) :
    Finite (RefinementLimit.Level read E n) := finite_level flag step n

theorem no_common_count :
    letI : ∀ n, Fintype (RefinementLimit.Level read E n) :=
      fun n => @Fintype.ofFinite _ (finite_at_every_depth n)
    ¬ ConservedSplits.Conserved (RefinementLimit.forget read E) := by
  letI : ∀ n, Fintype (RefinementLimit.Level read E n) :=
    fun n => @Fintype.ofFinite _ (finite_at_every_depth n)
  exact fun h => unending ((RefinementLimit.conservation read E).mp h)

end R2D.Proofs.FiniteCycles
