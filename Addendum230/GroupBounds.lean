/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import CommonAnswers

/-!
Uniform margins and common answers. All bounds on ratios are stated with
their denominators cleared. The sharpness statement concerns integral
group sizes with unrestricted regrouping, not any fixed incidence pattern.
-/
namespace R2D230

variable {A R C : Type} {u v h l : Nat}

def total (xs : List A) (f : A → Nat) := (xs.map f).sum

theorem total_add (xs : List A) (f g : A → Nat) :
    total xs (fun a => f a + g a) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem total_const (xs : List A) (k : Nat) :
    total xs (fun _ => k) = k * xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at ih ⊢
    omega

theorem total_swap (xs : List R) (ys : List C) (M : R → C → Nat) :
    total xs (fun i => total ys (M i)) =
    total ys (fun j => total xs (fun i => M i j)) := by
  induction xs with
  | nil =>
    change 0 = total ys (fun _ => 0)
    rw [total_const,Nat.zero_mul]
  | cons a xs ih =>
    change total ys (M a) + total xs (fun i => total ys (M i)) =
      total ys (fun j => M a j + total xs (fun i => M i j))
    rw [total_add,ih]

theorem total_congr {xs : List A} {f g : A → Nat}
    (eq : ∀ a ∈ xs, f a = g a) : total xs f = total xs g := by
  unfold total
  rw [List.map_congr_left eq]

/-- Number of labels in the indicated answer class. -/
def groupSize [DecidableEq A] (xs : List R) (f : R → A) (a : A) :=
  ((xs.map f).count a)

theorem selected_total [DecidableEq A] (xs : List R) (ys : List C)
    (M : R → C → Nat) (f : R → A) (a : A)
    (rows : ∀ i ∈ xs, total ys (M i) = u) :
    total xs (fun i => total ys (fun j => if f i = a then M i j else 0)) =
    u * groupSize xs f a := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have t := ih (fun x h => rows x (List.mem_cons_of_mem _ h))
    have e := rows i (List.mem_cons_self ..)
    by_cases eq : f i = a
    · simp only [total,groupSize,List.map_cons,List.sum_cons,List.count_cons,
        beq_iff_eq,eq,if_true,Nat.mul_add,Nat.mul_one] at t e ⊢
      simpa only [e,Nat.add_comm] using congrArg (fun n => u + n) t
    · have z : total ys (fun _ => 0) = 0 := by rw [total_const,Nat.zero_mul]
      simp only [total,groupSize,List.map_cons,List.sum_cons,List.count_cons,
        beq_iff_eq,eq,if_false,Nat.add_zero] at t z ⊢
      omega

/-- Double-count the realized cases with one specified answer. -/
theorem balance_by_answer [DecidableEq A] (xs : List R) (ys : List C)
    {M : R → C → Nat} {f : R → A} {g : C → A} (a : A)
    (rows : ∀ i ∈ xs, total ys (M i) = u)
    (cols : ∀ j ∈ ys, total xs (fun i => M i j) = v)
    (agree : Agrees M f g) :
    u * groupSize xs f a = v * groupSize ys g a := by
  rw [← selected_total xs ys M f a rows,
    ← selected_total ys xs (fun j i => M i j) g a cols,
    total_swap xs ys (fun i j => if f i = a then M i j else 0)]
  apply total_congr
  intro j _
  apply total_congr
  intro i _
  by_cases pos : 0 < M i j
  · rw [agree i j pos]
  · simp [Nat.eq_zero_of_not_pos pos]

/-- Every group is an integer multiple of the same reduced pair. -/
theorem reduced_groups (hv : 0 < v) (e : u*h = v*l) :
    h = v / Nat.gcd v u * Nat.gcd h l ∧
    l = u / Nat.gcd v u * Nat.gcd h l := by
  have pos := Nat.gcd_pos_of_pos_left u hv
  constructor
  · apply Nat.mul_left_cancel pos
    rw [← Nat.mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left v u),
        ← Nat.gcd_mul_right,← Nat.gcd_mul_left v,e]
  · apply Nat.mul_left_cancel pos
    rw [← Nat.mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right v u),
        ← Nat.gcd_mul_right,← Nat.gcd_mul_left u,e]

/-- The common units of balanced groups add without a remainder. -/
theorem group_units (xs : List A) (f g : A → Nat) (hv : 0 < v)
    (bal : ∀ a ∈ xs, u * f a = v * g a) :
    Nat.gcd (total xs f) (total xs g) = total xs (fun a => Nat.gcd (f a) (g a)) ∧
    u * total xs f = v * total xs g := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    obtain ⟨k,w⟩ := ih (fun b hb => bal b (List.mem_cons_of_mem _ hb))
    have z := bal a (List.mem_cons_self ..)
    change Nat.gcd (f a + total xs f) (g a + total xs g) =
        Nat.gcd (f a) (g a) + total xs (fun b => Nat.gcd (f b) (g b)) ∧
        u * (f a + total xs f) = v * (g a + total xs g)
    have e : u * (f a + total xs f) = v * (g a + total xs g) := by
      rw [Nat.mul_add,Nat.mul_add,z,w]
    refine ⟨?_,e⟩
    apply Nat.mul_left_cancel hv
    rw [← k, Nat.mul_add, ← Nat.gcd_mul_left, ← Nat.gcd_mul_left,
        ← Nat.gcd_mul_left,← e,← z,← w,Nat.gcd_mul_right,Nat.gcd_mul_right,
        Nat.gcd_mul_right,Nat.mul_add]

def groupGcd (f : A → Nat) : List A → Nat
  | [] => 0
  | a :: xs => Nat.gcd (f a) (groupGcd f xs)

theorem common_divisor (xs : List A) (f : A → Nat) (k : Nat) :
    k ∣ groupGcd f xs ↔ ∀ a ∈ xs, k ∣ f a := by
  induction xs with
  | nil => simp [groupGcd]
  | cons a xs ih =>
    rw [groupGcd,List.forall_mem_cons,← ih]
    exact ⟨fun h => ⟨Nat.dvd_trans h (Nat.gcd_dvd_left ..),
                      Nat.dvd_trans h (Nat.gcd_dvd_right ..)⟩,
           fun h => Nat.dvd_gcd h.1 h.2⟩

theorem gcd_scale (xs : List A) (f : A → Nat) (k : Nat) :
    groupGcd (fun a => k * f a) xs = k * groupGcd f xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [groupGcd,groupGcd,ih,Nat.gcd_mul_left]

/-- Exact unrestricted regrouping criterion for the column size v.
    In particular the upper bound u times the group gcd is attainable. -/
theorem regrouping_iff (xs : List A) (f : A → Nat) (u v : Nat) :
    (∃ g : A → Nat, ∀ a ∈ xs, u * f a = v * g a) ↔
      v ∣ u * groupGcd f xs := by
  rw [← gcd_scale,common_divisor]
  constructor
  · rintro ⟨g,h⟩ a ha
    exact ⟨g a,h a ha⟩
  · intro h
    exact ⟨fun a => (u * f a) / v,fun a ha => (Nat.mul_div_cancel' (h a ha)).symm⟩

theorem attain_group_bound (xs : List A) (f : A → Nat) (u : Nat) :
    ∃ g : A → Nat, ∀ a ∈ xs, u * f a = (u * groupGcd f xs) * g a :=
  (regrouping_iff xs f _ _).mpr (Nat.dvd_refl _)

theorem total_lower (xs : List A) (f : A → Nat) (k : Nat)
    (lower : ∀ a ∈ xs, k ≤ f a) : k * xs.length ≤ total xs f := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    have tail := ih (fun b hb => lower b (List.mem_cons_of_mem _ hb))
    have head := lower a (List.mem_cons_self ..)
    change k * (xs.length + 1) ≤ f a + total xs f
    rw [Nat.mul_succ]
    omega

theorem answer_bounds {xs : List A} {f g : A → Nat} (hu : 0 < u) (hv : 0 < v)
    (nonempty : ∃ a, a ∈ xs) (pos : ∀ a ∈ xs, 0 < f a)
    (bal : ∀ a ∈ xs, u * f a = v * g a) :
    xs.length ≤ Nat.gcd (total xs f) (total xs g) ∧
    v ≤ u * groupGcd f xs ∧ groupGcd f xs * xs.length ≤ total xs f := by
  have dvd := (common_divisor xs f _).mp (Nat.dvd_refl _)
  refine ⟨?_,?_,total_lower xs f _ (fun a ha => Nat.le_of_dvd (pos a ha) (dvd a ha))⟩
  · rw [(group_units xs f g hv bal).1]
    simpa using total_lower xs (fun a => Nat.gcd (f a) (g a)) 1
      (fun a ha => Nat.gcd_pos_of_pos_left _ (pos a ha))
  · obtain ⟨a,ha⟩ := nonempty
    have gp : 0 < groupGcd f xs := by
      apply Nat.pos_of_ne_zero
      intro z
      have h := dvd a ha
      rw [z,Nat.zero_dvd] at h
      exact Nat.ne_of_gt (pos a ha) h
    exact Nat.le_of_dvd (Nat.mul_pos hu gp) ((regrouping_iff xs f u v).mp ⟨g,bal⟩)

theorem indicator_once [DecidableEq A] {xs : List A} (nd : xs.Nodup)
    {a : A} (ha : a ∈ xs) :
    total xs (fun x => if a = x then 1 else 0) = 1 := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    change (if a = x then 1 else 0) + total xs (fun y => if a = y then 1 else 0) = 1
    rcases List.mem_cons.mp ha with e | h
    · subst a
      have z : total xs (fun y => if x = y then 1 else 0) = total xs (fun _ => 0) := by
        apply total_congr
        intro y hy
        exact if_neg (by rintro rfl; exact fresh hy)
      rw [z,total_const]
      simp
    · have ne : a ≠ x := by rintro rfl; exact fresh h
      rw [if_neg ne,ih tail h,Nat.zero_add]

theorem total_group_sizes [DecidableEq A] (rs : List R) (f : R → A)
    {xs : List A} (nd : xs.Nodup) (covers : ∀ i ∈ rs, f i ∈ xs) :
    total xs (groupSize rs f) = rs.length := by
  induction rs with
  | nil =>
    change total xs (fun _ => 0) = 0
    rw [total_const,Nat.zero_mul]
  | cons i rs ih =>
    have z : groupSize (i :: rs) f =
        fun a => groupSize rs f a + (if f i = a then 1 else 0) := by
      funext a
      simp only [groupSize,List.map_cons,List.count_cons,beq_iff_eq]
    rw [z,total_add,indicator_once nd (covers i (List.mem_cons_self ..)),
        ih (fun j hj => covers j (List.mem_cons_of_mem _ hj)),List.length_cons]

/-- Bounds for a nonempty list of distinct, realized, exhaustive answers.
    Rows and columns are enumerated by the two supplied lists. -/
theorem uniform_table_bounds [DecidableEq A] {rs : List R} {cs : List C}
    {M : R → C → Nat} {f : R → A} {g : C → A} {xs : List A}
    (hu : 0 < u) (hv : 0 < v)
    (rows : ∀ i ∈ rs, total cs (M i) = u)
    (cols : ∀ j ∈ cs, total rs (fun i => M i j) = v)
    (agree : Agrees M f g) (nd : xs.Nodup) (nonempty : ∃ a, a ∈ xs)
    (used : ∀ a ∈ xs, ∃ i ∈ rs, f i = a)
    (coverRows : ∀ i ∈ rs, f i ∈ xs) (coverCols : ∀ j ∈ cs, g j ∈ xs) :
    xs.length ≤ Nat.gcd rs.length cs.length ∧
    v ≤ u * groupGcd (groupSize rs f) xs ∧
    groupGcd (groupSize rs f) xs * xs.length ≤ rs.length := by
  have pos : ∀ a ∈ xs, 0 < groupSize rs f a :=
    fun a ha => List.count_pos_iff.mpr (List.mem_map.mpr (used a ha))
  have h := answer_bounds hu hv nonempty pos
    (fun a _ => balance_by_answer rs cs a rows cols agree)
  rw [total_group_sizes rs f nd coverRows,total_group_sizes cs g nd coverCols] at h
  exact h

theorem fixed_total_limit {H D g : Nat} (hd : 0 < D)
    (first : v ≤ u*g) (second : g*D ≤ H) :
    v*D ≤ u*H ∧ (D = H → v ≤ u) := by
  have b : v*D ≤ u*H := by
    apply Nat.le_trans (Nat.mul_le_mul_right D first)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ second
  refine ⟨b,?_⟩
  intro e
  rw [← e] at b
  exact Nat.le_of_mul_le_mul_right b hd

theorem every_index {n : Nat} (a : Fin n) : a ∈ List.finRange n :=
  List.mem_ofFn.mpr ⟨a,rfl⟩

theorem indices_distinct (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.finRange_succ,List.nodup_cons]
    constructor
    · intro h
      obtain ⟨i,_,e⟩ := List.mem_map.mp h
      exact Fin.succ_ne_zero i e
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun h e => h (Fin.succ_inj.mp e)) ih

/-- In particular, any recoverable answer on a positive uniform table
    has at most gcd(H,L) values. -/
theorem finite_answer_bound {H L d : Nat} {M : Fin H → Fin L → Nat}
    (hh : 0 < H) (hu : 0 < u) (hv : 0 < v)
    (rows : ∀ i, total (List.finRange L) (M i) = u)
    (cols : ∀ j, total (List.finRange H) (fun i => M i j) = v)
    (answers : Answers M d) :
    0 < d ∧ d ≤ Nat.gcd H L := by
  obtain ⟨f,onto,g,agree⟩ := answers
  let a := f ⟨0,hh⟩
  have b := uniform_table_bounds hu hv (fun i _ => rows i) (fun j _ => cols j)
    agree (indices_distinct d) ⟨a,every_index a⟩
    (fun x _ => by
      obtain ⟨i,hi⟩ := onto x
      exact ⟨i,every_index i,hi⟩)
    (fun i _ => every_index (f i)) (fun j _ => every_index (g j))
  exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt, by simpa using b.1⟩

end R2D230
