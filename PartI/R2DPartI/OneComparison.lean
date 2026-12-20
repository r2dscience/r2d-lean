import R2DPartI.Alternating
import R2DPartI.StableReading

/-!
# One exhaustive comparison, two lifts to occurrences

The only cut read between consecutive exchanges is the macrostate.
Inside a directed exchange context the local source can be registered
more than once without a further change of structural macrostate. This
is an extra realization choice. The same projected closed comparison
and the same total number of occurrence positions can admit both lifts.
-/

set_option autoImplicit false
noncomputable section
namespace R2D.PartI.OneComparison
open Alternating StableReading ReplacementBalance Realization

def tagEquiv : Tag ≃ Bool × Fin 2 × Fin 4 :=
  ⟨fun e => (e.fromH,e.high,e.low),fun z => ⟨z.1,z.2.1,z.2.2⟩,fun _ => rfl,fun _ => rfl⟩

instance : Fintype Tag := Fintype.ofEquiv _ tagEquiv.symm

/-- A requested continuation from class b. The first tag has to end
at b and the following exchange must start there. -/
def ways (b : Bool) (e f : Tag) : ℕ :=
  if (!e.fromH) = b ∧ f.fromH = b then 1 else 0

def blank (_ : Tag) : Unit := ()

/-- Every admissible query has eight choices, the other query has none. -/
theorem branching (b : Bool) (e : Tag) :
    extend ways b (fun _ => 1) e = if (!e.fromH) = b then 8 else 0 := by
  unfold extend
  rw [← Equiv.sum_comp tagEquiv.symm]
  simp [Fintype.sum_prod_type, tagEquiv, ways, Fintype.sum_bool]
  cases b <;> cases e.fromH <;> decide

theorem stable_source : Stable blank ways (fun x y => x.fromH = y.fromH) := by
  refine ⟨⟨fun _ => rfl, fun h => Eq.symm h, fun h k => Eq.trans h k⟩,
    fun _ _ _ => rfl, ?_⟩
  intro a f _ x y h
  simp [extend, ways, h]

/-- Equality of source labels is derived from the two possible extension
queries even if the initial label carries no distinction. -/
theorem forced (e f : Tag) : final blank ways e f ↔ e.fromH = f.fromH := by
  refine ⟨?_, coarsest blank ways stable_source e f⟩
  intro h
  have t := (stable_final blank ways).2.2 true (fun _ => 1) (fun _ _ _ => rfl) e f h
  rw [branching,branching] at t
  cases he : e.fromH <;> cases hf : f.fromH <;> simp_all

/-- Same possible directions and tags when the comparison asks only
for their total. The two choices are disjoint. -/
def pooled (_ : Unit) (e f : Tag) : ℕ := ways true e f + ways false e f

theorem pooled_count (e : Tag) : extend pooled () (fun _ => 1) e = 8 := by
  have split : extend pooled () (fun _ => 1) e =
      extend ways true (fun _ => 1) e + extend ways false (fun _ => 1) e := by
    simp [extend, pooled, Finset.sum_add_distrib]
  rw [split,branching,branching]
  cases e.fromH <;> decide

/-- When only the sum is queried, even all depths together need one label. -/
theorem undistinguished (e f : Tag) : final blank pooled e f := by
  have s : Stable blank pooled (fun _ _ => True) := by
    refine ⟨⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩,fun _ _ _ => rfl,?_⟩
    intro a g hg x y _
    have eval (z : Tag) : extend pooled a g z = 8 * g x := by
      rw [← pooled_count z, extend, extend, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => by rw [hg u x trivial, mul_one]
    rw [eval x, eval y]
  exact coarsest blank pooled s e f trivial

/-- Each registered occurrence has an actual native witness with the
correct class. This never assigns the witness a path across contexts. -/
def source (e : Tag) : owner.Micro :=
  ⟨if e.fromH then Sum.inl e.high else Sum.inr e.low, trivial⟩

theorem classifies (e : Tag) : owner.classify (source e) = e.fromH := by
  rcases e with ⟨b,x,y⟩
  cases b <;> rfl

def ticks (h l : ℕ) (e : Tag) := if e.fromH then h else l

def register (h l : ℕ) (e : Tag) : List owner.Micro :=
  List.replicate (ticks h l e) (source e)

def instances (h l : ℕ) (xs : List Tag) := xs.flatMap (register h l)

def visits (b : Bool) (h l : ℕ) (xs : List Tag) :=
  ((instances h l xs).map owner.classify).count b

theorem counts (h l : ℕ) (xs : List Tag) :
    visits true h l xs = total visitH xs * h ∧
    visits false h l xs = total visitL xs * l := by
  induction xs with
  | nil => simp [visits,instances,total]
  | cons e xs ih =>
    unfold visits instances total at *
    cases he : e.fromH <;>
      simp [List.flatMap_cons,register,ticks,he,visitH,visitL,List.count_append,
        List.count_replicate,classifies,add_mul,ih.1,ih.2]

theorem size (h l : ℕ) (xs : List Tag) :
    (instances h l xs).length = total visitH xs * h + total visitL xs * l := by
  induction xs with
  | nil => simp [instances,total]
  | cons e xs ih =>
    unfold instances total at *
    cases he : e.fromH <;>
      simp [register,ticks,he,visitH,visitL,add_mul,ih] <;> omega

/-- The two lifts have equal total size, all incidences covered equally
often, the same macrostate cuts, and identical admissible futures. The
calibrated lift repeats H twice and L four times at each such tag. -/
theorem same_total (n : ℕ) :
    let xs := (List.replicate n tour).flatten
    Admitted Step true xs true ∧ (∀ e : Tag, xs.count e = n) ∧
    (instances 3 3 xs).length = n*48 ∧ (instances 2 4 xs).length = n*48 ∧
    visits true 3 3 xs = n*24 ∧ visits false 3 3 xs = n*24 ∧
    visits true 2 4 xs = n*16 ∧ visits false 2 4 xs = n*32 := by
  dsimp only
  obtain ⟨p,a,b,c⟩ := replication n
  refine ⟨p,c,?_⟩
  simp only [size, (counts _ _ _).1, (counts _ _ _).2, a,b]
  omega

def error (h l : ℕ) (xs : List Tag) :=
  |Real.log ((visits false h l xs : ℝ) / visits true h l xs) -
   Real.log ((owner.W false : ℝ) / owner.W true)|

theorem opposed_errors {n : ℕ} (hn : 0 < n) :
    let xs := (List.replicate n tour).flatten
    error 3 3 xs = Real.log 2 ∧ error 2 4 xs = 0 := by
  obtain ⟨_,_,_,_,a,b,c,d⟩ := same_total n
  refine ⟨log_error (by omega) (a.trans b.symm), ?_⟩
  dsimp only [error]
  rw [c,d,native_counts.1,native_counts.2,Nat.cast_mul,Nat.cast_mul,
    mul_div_mul_left _ _ (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne']
  norm_num

/-- Even the full ordered list of directed tags and the exact aggregate
occurrence count cannot decide proportionality over these possible lifts.
Any further comparison computed from those same inputs is covered too. -/
theorem not_determined (N : ℕ) :
    ¬ ∃ decideP : List Tag → ℕ → Prop, ∀ (n h l : ℕ), N < n → 0 < h → 0 < l →
      let xs := (List.replicate n tour).flatten
      (decideP xs (instances h l xs).length ↔ error h l xs = 0) := by
  rintro ⟨D,works⟩
  let n := N+1
  have many : N < n := Nat.lt_succ_self _
  have good := works n 2 4 many (by decide) (by decide)
  have bad := works n 3 3 many (by decide) (by decide)
  obtain ⟨_,_,a,b,_⟩ := same_total n
  obtain ⟨e,f⟩ := opposed_errors (show 0 < n by omega)
  dsimp only at good bad
  rw [a, e] at bad
  rw [b] at good
  exact (Real.log_pos (show (1:ℝ) < 2 by norm_num)).ne' (bad.mp (good.mpr f))

end R2D.PartI.OneComparison
