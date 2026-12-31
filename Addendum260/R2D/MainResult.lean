import R2D.Selection
import R2D.Weights

/-!
A node supplies a local replacement relation, a certified split and two
compatible realization maps. The types of the two children can differ.
Only *afterwards* do we construct a list of complete terminal records.
-/
namespace R2D.Addendum260.MainResult
open Replacement Counts Reset Tree Tree.Plan

inductive Realization : Type → Plan → Type 1
  | stop {X : Type} (x : X) : Realization X Plan.stop
  | ask {X Y Z : Type} {l r : Plan} {E : X → X → Prop}
      (s : Split E) (p : Y → X) (q : Z → X)
      (left : Within s.code p false) (right : Within s.code q true)
      (u : Realization Y l) (v : Realization Z r) : Realization X (branch l r)

variable {X Y Z : Type} {l r t : Plan} {E : X → X → Prop}

def extend (p : Y → X) (bit : Bool) (a : Y × List Bool) :=
  (p a.1,bit :: a.2)

def records : {X : Type} → {t : Plan} → Realization X t → List (X × List Bool)
  | _,_,.stop x => [(x,[])]
  | _,_,.ask _ p q _ _ u v =>
      (records u).map (extend p false) ++ (records v).map (extend q true)

theorem record_words (a : Realization X t) : (records a).map Prod.snd = words t := by
  induction a with
  | stop => rfl
  | ask s p q h k u v ihu ihv =>
    rw [records,List.map_append,words,← ihu,← ihv]
    simp only [List.map_map]
    rfl

theorem record_count (a : Realization X t) : (records a).length = leaves t := by
  rw [← word_count,← record_words a,List.length_map]

theorem every_word_realized (a : Realization X t) (w : List Bool) (hw : w ∈ words t) :
    ∃ x : X, (x,w) ∈ records a := by
  rw [← record_words a] at hw
  obtain ⟨⟨x,z⟩,hx,e⟩ := List.mem_map.mp hw
  exact ⟨x, e ▸ hx⟩

/-- The parent reading can be recovered from the first symbol of each
completed record. No assumption that the new domain is a subset was used. -/
theorem projects (s : Split E) (p : Y → X) (q : Z → X)
    (h : Within s.code p false) (k : Within s.code q true)
    (u : Realization Y l) (v : Realization Z r) {x : X} {w : List Bool}
    (hw : (x,w) ∈ records (.ask s p q h k u v)) :
    w.head? = some (s.code x) := by
  rw [records,List.mem_append] at hw
  rcases hw with left | right
  · obtain ⟨⟨y,rest⟩,_,e⟩ := List.mem_map.mp left
    simp only [extend,Prod.mk.injEq] at e
    rw [← e.1,← e.2,h.preserves]
    rfl
  · obtain ⟨⟨z,rest⟩,_,e⟩ := List.mem_map.mp right
    simp only [extend,Prod.mk.injEq] at e
    rw [← e.1,← e.2,k.preserves]
    rfl

/-- Count the answer slots from the local relation, then count records.
Each branch has at least one record, irrespective of deeper multiplicity. -/
theorem local_global (s : Split E) (p : Y → X) (q : Z → X)
    (h : Within s.code p false) (k : Within s.code q true)
    (u : Realization Y l) (v : Realization Z r) :
    HasCount E (localCount (branch l r)) ∧
    (records (.ask s p q h k u v)).length = (records u).length + (records v).length := by
  exact ⟨(count_iff_two s _).2 rfl,by rw [record_count,record_count,record_count,leaf_sum]⟩

/-- Establishing a local two does not recover the next distinction.
Every numerical evaluation L, including a logarithm, resets locally. -/
theorem recursive_reset {F : Y → Y → Prop} {V : Type} (L : Nat → V)
    (s : Split E) (t' : Split F) (p : Y → X) (b : Bool)
    (h : Within s.code p b) {m n : Nat} (hm : HasCount E m) (hn : HasCount F n) :
    m = 2 ∧ n = 2 ∧ L m = L 2 ∧ L n = L 2 ∧
    Nat.log2 m = 1 ∧ Nat.log2 n = 1 ∧
    Factors t'.code (s.code ∘ p) ∧ ¬ Factors (s.code ∘ p) t'.code :=
  ⟨(count_iff_two s _).1 hm,(count_iff_two t' _).1 hn,
    same_scale L s hm,same_scale L t' hn,one_bit s hm,one_bit t' hn,
    child_projects h _,no_recovery h t'.onto_code⟩


/-- A local identity can have a single record at one boundary and acquire
a fresh two-way question inside it. No hidden multiple copies are required. -/
def bitSplit : Split (fun a b : Bool => a = b) where
  a := false
  b := true
  apart := by
    intro e
    have ne : false = true := stable_closure (f := id) (E := fun a b : Bool => a = b)
      (fun _ _ h => h) e
    contradiction
  covers := by
    rintro (_|_)
    · exact .inl (.refl _)
    · exact .inr (.refl _)

noncomputable def model : (t : Plan) → Realization Bool t
  | .stop => .stop false
  | .branch l r =>
    .ask bitSplit (fun _ => false) (fun _ => true)
      ⟨fun _ => bitSplit.code_a⟩ ⟨fun _ => bitSplit.code_b⟩ (model l) (model r)

theorem every_plan (t : Plan) : Nonempty (Realization Bool t) := ⟨model t⟩

theorem initial_record_insufficient (b : Bool) :
    ∃ p : Bool → Bool, Within bitSplit.code p b ∧
      ¬ Factors p bitSplit.code ∧ (∀ x y, p x = p y) := by
  obtain ⟨a,ha⟩ := bitSplit.onto_code b
  refine ⟨fun _ => a, ⟨fun _ => ha⟩,?_,fun _ _ => rfl⟩
  intro fac
  have eq := constant_on_fibers fac bitSplit.a bitSplit.b rfl
  rw [bitSplit.code_a,bitSplit.code_b] at eq
  contradiction

theorem figure_as_projection :
    ((records (model figure)).map Prod.snd =
       [[false,false],[false,true,false],[false,true,true],[true]]) ∧
    (records (model figure)).length = 4 := by
  rw [record_words,record_count]
  exact ⟨figure_words,figure_counts.2.2.1⟩

end R2D.Addendum260.MainResult
