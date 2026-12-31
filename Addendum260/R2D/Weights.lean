import R2D.Tree

/-! Exact integer numerators for a fair split at every live question.
At budget d each terminal record w receives 2^(d - |w|) units of mass. -/
namespace R2D.Addendum260.Weights
open Tree Tree.Plan

def units (d : Nat) (w : List Bool) := 2 ^ (d - w.length)
def mass (d : Nat) (t : Plan) := ((words t).map (units d)).sum
def cost (d : Nat) (t : Plan) :=
  ((words t).map (fun w => units d w * w.length)).sum

theorem prefixed (d : Nat) (b : Bool) (w : List Bool) :
    units (d+1) (b :: w) = units d w := by simp [units]

theorem sum_join (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons a t ih => simp [ih,Nat.add_assoc]

theorem mass_branch (d : Nat) (l r : Plan) :
    mass (d+1) (branch l r) = mass d l + mass d r := by
  simp [mass,words,List.map_map,Function.comp_def,prefixed,sum_join]

theorem fair_mass (t : Plan) (d : Nat) (h : height t ≤ d) : mass d t = 2 ^ d := by
  induction t generalizing d with
  | stop => simp [mass,words,units]
  | branch l r hl hr =>
    cases d with
    | zero => simp [height] at h
    | succ d =>
      have p := Nat.max_le.mp (Nat.succ_le_succ_iff.mp h)
      rw [mass_branch,hl d p.1,hr d p.2,Nat.pow_succ,Nat.mul_two]

theorem unit_word (d : Nat) (w : List Bool) (h : w.length ≤ d) :
    units d w * 2 ^ w.length = 2 ^ d := by
  rw [units,← Nat.pow_add,Nat.sub_add_cancel h]

theorem fair_numerators :
    (words figure).map (units 3) = [2,1,1,4] ∧ mass 3 figure = 8 ∧
    cost 3 figure = 14 := by decide

theorem fair_mean : 4 * cost 3 figure = 7 * mass 3 figure := by decide

theorem full_uniform_cost (t : Plan) (d : Nat) (h : height t ≤ d)
    (k : leaves t = 2 ^ d) : cost d t = 2 ^ d * d := by
  have hall := (maximal_iff_all_words_length t d h).mp k
  have eq : ∀ ws : List (List Bool), (∀ w ∈ ws, w.length = d) →
      (ws.map (fun w => units d w * w.length)).sum = ws.length * d := by
    intro ws
    induction ws with
    | nil => simp
    | cons a t ih =>
      intro hh
      have ha := hh a (by simp)
      have ht := ih (fun w hw => hh w (by simp [hw]))
      rw [List.map_cons,List.sum_cons,ht,List.length_cons,Nat.succ_mul,Nat.add_comm]
      simp [units,ha]
  rw [cost,eq _ hall,word_count,k]


/-- Self-information in bits for a dyadic mass k/2^d, with power-of-two k. -/
def bitsAt (d k : Nat) := d - k.log2

theorem path_information (d : Nat) (w : List Bool) (h : w.length ≤ d) :
    bitsAt d (units d w) = w.length := by
  rw [bitsAt,units,Nat.log2_two_pow]
  omega

theorem figure_information :
    (words figure).map (fun w => bitsAt 3 (units 3 w)) = [2,3,3,1] := by
  rw [figure_words]
  simp only [List.map_cons,List.map_nil]
  rw [path_information _ _ (by decide),path_information _ _ (by decide),
      path_information _ _ (by decide),path_information _ _ (by decide)]
  rfl

theorem uniform_records :
    ((words figure).map List.length).sum = 9 ∧
      ((words figure).filter (fun w => w.head? == some true)).length = 1 ∧
      (words figure).length = 4 := by decide

end R2D.Addendum260.Weights
