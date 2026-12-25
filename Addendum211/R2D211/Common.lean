import Std
import R2D211.Whole

namespace R2D211

/-! A chain joins admitted cases through equality of the boundary comparison
or through equality of the observer's record. Component labels must be exact. -/
namespace Common
variable {E K Z : Type}

inductive Chain (k : E → K) (h : E → Z) : E → E → Prop
  | key {x y} : k x = k y → Chain k h x y
  | read {x y} : h x = h y → Chain k h x y
  | trans {x y z} : Chain k h x y → Chain k h y z → Chain k h x z

theorem reverse {k : E → K} {h : E → Z} {x y : E}
    (c : Chain k h x y) : Chain k h y x := by
  induction c with
  | key e => exact .key e.symm
  | read e => exact .read e.symm
  | trans _ _ a b => exact .trans b a

theorem chain_iff (k : E → K) (h : E → Z) (p : E → Bool) :
    (Whole.Respects k p ∧ Whole.Respects h p) ↔
    ∀ x y, Chain k h x y → p x = p y := by
  constructor
  · rintro ⟨a,b⟩ x y c
    induction c with
    | key e => exact a _ _ e
    | read e => exact b _ _ e
    | trans _ _ u v => exact u.trans v
  · intro w
    exact ⟨fun x y e => w x y (.key e), fun x y e => w x y (.read e)⟩

def put {n : Nat} (b : Bool) (f : Fin n → Bool) : Fin (n+1) → Bool :=
  Fin.cases b f

def words : (n : Nat) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n+1 => (words n).map (put false) ++ (words n).map (put true)

theorem word_count (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words,ih,Nat.pow_succ,Nat.mul_two]

theorem word_cover (n : Nat) (f : Fin n → Bool) : f ∈ words n := by
  induction n with
  | zero =>
    have hf : f = Fin.elim0 := funext fun i => Fin.elim0 i
    exact List.mem_singleton.mpr hf
  | succ n ih =>
    let g : Fin n → Bool := fun i => f i.succ
    have rep : put (f 0) g = f := by
      funext i
      cases i using Fin.cases <;> simp [put, g]
    rw [words,List.mem_append]
    cases eq : f 0
    · left; exact List.mem_map.mpr ⟨g,ih g,eq ▸ rep⟩
    · right; exact List.mem_map.mpr ⟨g,ih g,eq ▸ rep⟩

theorem map_once {X Y : Type} {l : List X} (f : X → Y)
    (inj : ∀ a b, f a = f b → a = b) (nd : l.Nodup) :
    (l.map f).Nodup :=
  List.Pairwise.map f (fun a b ne eq => ne (inj a b eq)) nd

theorem word_once (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    have inj (b : Bool) (a a' : Fin n → Bool) (eq : put b a = put b a') : a = a' := by
      funext i
      simpa [put] using congrFun eq i.succ
    rw [words]
    apply List.pairwise_append.mpr
    refine ⟨map_once _ (inj false) ih, map_once _ (inj true) ih, ?_⟩
    intro a ha b hb eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    simpa [put] using congrFun eq 0

def questions {c : Nat} (label : E → Fin c) :=
  (words c).map (fun b x => b (label x))

theorem question_count {c : Nat} (label : E → Fin c)
    (onto : ∀ i, ∃ x, label x = i) :
    (questions label).Nodup ∧ (questions label).length = 2^c := by
  constructor
  · apply map_once _ _ (word_once c)
    intro a b eq
    funext i
    obtain ⟨x,rfl⟩ := onto i
    exact congrFun eq x
  · simp [questions,word_count]

theorem questions_iff {c : Nat} (k : E → K) (h : E → Z)
    (label : E → Fin c) (exactly : ∀ x y, label x = label y ↔ Chain k h x y)
    (p : E → Bool) :
    p ∈ questions label ↔ Whole.Respects k p ∧ Whole.Respects h p := by
  rw [chain_iff, questions, List.mem_map]
  constructor
  · rintro ⟨b,_,rfl⟩ x y conn
    exact congrArg b ((exactly x y).mpr conn)
  · intro stable
    have hlabel : Whole.Respects label p := fun x y e => stable x y ((exactly x y).mp e)
    obtain ⟨b,hb⟩ := (Whole.factors label p).mp hlabel
    exact ⟨b, word_cover c b, funext hb⟩

inductive Case | one | two | three deriving DecidableEq
open Case

def key : Case → Bool | one => false | _ => true
def read : Case → Bool | three => true | _ => false

theorem bridge (p : Case → Bool) (k : Whole.Respects key p) (h : Whole.Respects read p) :
    p one = p two ∧ p two = p three :=
  ⟨h one two rfl,k two three rfl⟩

theorem local_answer (x : Case) (hit : read x = true) : key x = true := by
  cases x <;> simp_all [read,key]

theorem no_global_answer : ¬ Whole.Respects read key := by
  intro h
  exact Bool.noConfusion (h one two rfl)

end Common

end R2D211
