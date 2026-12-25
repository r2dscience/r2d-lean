import Std
import R2D211.Inquiry

namespace R2D211

/-! Opposite pairs still compatible with the same record.
 Enumerating each candidate once counts each positive/negative pair once.
 The zero criterion needs coverage, even if the enumeration has repetitions. -/
namespace Counts
variable {E R U : Type}

def unresolved (r : E → R) (p : E → Bool) (a b : E) : Prop :=
   p a = true ∧ p b = false ∧ r a = r b

def pairs (es : List E) := es.flatMap (fun a => es.map (fun b => (a,b)))

theorem pairs_cover (es : List E) (covers : ∀ e, e ∈ es) (a b : E) :
    (a,b) ∈ pairs es := by
  exact List.mem_flatMap.mpr ⟨a,covers _,List.mem_map.mpr ⟨b,covers _,rfl⟩⟩

def tally {X : Type} (f : X → Bool) (xs : List X) := (xs.filter f).length

theorem zero_iff {X : Type} (f : X → Bool) (xs : List X) :
    tally f xs = 0 ↔ ∀ x ∈ xs, f x = false := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    cases h : f x <;> simp [tally, h] at *

def flag [DecidableEq R] (r : E → R) (p : E → Bool) (ab : E × E) :=
  p ab.1 && !(p ab.2) && decide (r ab.1 = r ab.2)
theorem flag_iff [DecidableEq R] (r : E → R) (p : E → Bool) (a b : E) :
    flag r p (a,b) = true ↔ unresolved r p a b := by
  simp [flag,unresolved,and_assoc]

def remaining [DecidableEq R] (es : List E) (r : E → R) (p : E → Bool) :=
  tally (flag r p) (pairs es)

theorem test [DecidableEq R] (es : List E) (covers : ∀ e, e ∈ es) (r : E → R) (p : E → Bool) :
    remaining es r p = 0 ↔ Inquiry.Identifies r p := by
  rw [remaining, zero_iff]
  constructor
  · intro h
    have agree (a b : E) (pa : p a = true) (pb : p b = false) (same : r a = r b) : False := by
      have yes := (flag_iff r p a b).mpr ⟨pa,pb,same⟩
      rw [h _ (pairs_cover es covers a b)] at yes
      contradiction
    apply (Inquiry.identifies_iff r p).mpr
    rintro a ⟨b,same,ne⟩
    cases ha : p a <;> cases hb : p b
    · exact ne (ha.trans hb.symm)
    · exact agree b a hb ha same.symm
    · exact agree a b ha hb same
    · exact ne (ha.trans hb.symm)
  · rintro ⟨d,hd⟩ ⟨a,b⟩ _
    cases he : flag r p (a,b) with
    | false => rfl
    | true =>
      obtain ⟨ha,hb,same⟩ := (flag_iff r p a b).mp he
      rw [← hd a,same,hd b,hb] at ha
      contradiction

theorem split {X : Type} (f g : X → Bool) (xs : List X) :
    tally f xs = tally (fun x => f x && g x) xs + tally (fun x => f x && !(g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hf : f x <;> cases hg : g x <;> simp [tally,hf,hg] at * <;> omega

theorem refinement [DecidableEq R] [DecidableEq U] (es : List E)
    (r : E → R) (p : E → Bool) (u : E → U) :
    remaining es r p = remaining es (fun e => (r e,u e)) p +
    tally (fun ab => flag r p ab && !(decide (u ab.1 = u ab.2))) (pairs es) := by
  have eq : (fun ab : E × E => flag r p ab && decide (u ab.1 = u ab.2)) =
      flag (fun e => (r e,u e)) p := by
    funext ab
    simp [flag,Bool.and_assoc]
  have s := split (flag r p) (fun ab => decide (u ab.1 = u ab.2)) (pairs es)
  rw [eq] at s
  exact s
end Counts

end R2D211
