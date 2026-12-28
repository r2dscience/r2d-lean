/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Recurrence
import PrimeWeight

/-!
# All proper folds, signed differences and compatible extensions

A single potential works for all retained comparisons at once. Its constant
offset is forced by the position sum divided by the full length. Conversely,
an explicit carry realizes each allowed displacement. These maps number the
quotient by differences of hidden tables without assuming any classification.
-/

namespace R2D.A235.Bridge

open R2D.A235.Weight

/-- At each proper divisor d, every d-spaced block of length n/d vanishes. -/
def HiddenAll (n : Nat) (x : Vec) : Prop :=
  ∀ d k : Nat, d < n → n = k*d → Hidden d k x

variable {n d k : Nat} {x y : Vec}

theorem HiddenAll.sub_closed (hx : HiddenAll n x) (hy : HiddenAll n y) :
    HiddenAll n (sub x y) := fun d k hd he => (hx d k hd he).sub_closed (hy d k hd he)

theorem HiddenAll.unit (hn : 1 < n) (hx : HiddenAll n x) : Hidden 1 n x :=
  hx 1 n hn (Nat.mul_one n).symm

theorem unit_moment (hn : 1 < n) (hx : HiddenAll n x) :
    moment x n = mass 1 n x := by
  simpa only [Nat.mul_one, Int.ofNat_one, Int.one_mul] using (hx.unit hn).moment_eq

/-- One simultaneous hidden primitive exists exactly when the full length
divides the position sum. -/
theorem delta_iff (hn : 1 < n) (hx : HiddenAll n x) :
    (∃ w, HiddenAll n w ∧ x = delta w) ↔ (n : Int) ∣ moment x n := by
  constructor
  · rintro ⟨w,hw,hwe⟩
    rw [unit_moment hn hx, Int.dvd_iff_emod_eq_zero, ← first_iff (hx.unit hn)]
    exact ⟨w, hw.unit hn, hwe⟩
  · rintro ⟨q,hq⟩
    refine ⟨sub (potential x) (fun _ => q), ?_, ?_⟩
    · intro d k hd he i
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos (show d ∣ n from ⟨k, he.trans (Nat.mul_comm _ _)⟩)
        (by omega)
      have h := hx d k hd he
      have hm := h.moment_eq
      rw [← he, hq, he, Int.ofNat_mul, Int.mul_comm (k : Int), Int.mul_assoc] at hm
      have hmass := Int.eq_of_mul_eq_mul_left (show (d : Int) ≠ 0 by omega) hm
      rw [block_sub, h.mass_at, block_constant, hmass, Int.sub_self]
    · rw [delta_sub, delta_potential]
      funext i
      simp [sub, delta, shift]

theorem moment_sub (x y : Vec) (n : Nat) :
    moment (sub x y) n = moment x n - moment y n := by
  unfold moment total
  rw [← block_sub]
  simp only [sub, Int.mul_sub]
  rfl

theorem class_iff_moment (hn : 1 < n) (hx : HiddenAll n x) (hy : HiddenAll n y) :
    (∃ w, HiddenAll n w ∧ sub x y = delta w) ↔
      moment x n % (n : Int) = moment y n % (n : Int) := by
  rw [delta_iff hn (hx.sub_closed hy), moment_sub, Int.dvd_iff_emod_eq_zero,
    Int.emod_eq_emod_iff_emod_sub_eq_zero]

/-- The modular position sum really is an allowed displacement. -/
def displacement (hn : 1 < n) (hx : HiddenAll n x) : Advance n := by
  have h0 := Int.emod_nonneg (moment x n) (show (n : Int) ≠ 0 by omega)
  have hlt := Int.emod_lt_of_pos (moment x n) (show 0 < (n : Int) by omega)
  refine ⟨⟨(moment x n % (n : Int)).toNat, (Int.toNat_lt h0).mpr hlt⟩, ?_⟩
  intro d hd ht
  have he : n = n/d*d := (Nat.div_mul_cancel hd).symm
  have hm := (hx d (n/d) ht he).moment_eq
  rw [← he] at hm
  change d ∣ (moment x n % (n : Int)).toNat
  rw [← Int.ofNat_dvd, Int.toNat_of_nonneg h0, Int.dvd_iff_emod_eq_zero,
    Int.emod_emod_of_dvd _ (Int.ofNat_dvd.mpr hd)]
  exact Int.emod_eq_zero_of_dvd ⟨_,hm⟩

theorem displacement_eq (hn : 1 < n) (hx : HiddenAll n x) :
    ((displacement hn hx).val.val : Int) = moment x n % (n : Int) :=
  Int.toNat_of_nonneg (Int.emod_nonneg (moment x n) (by omega))

theorem displacement_complete (hn : 1 < n) (hx : HiddenAll n x) (hy : HiddenAll n y) :
    displacement hn hx = displacement hn hy ↔
      ∃ w, HiddenAll n w ∧ sub x y = delta w := by
  rw [class_iff_moment hn hx hy, ← displacement_eq hn hx, ← displacement_eq hn hy,
    Int.ofNat_inj]
  exact ⟨fun h => congrArg (fun a : Advance n => a.val.val) h,
    fun h => Subtype.ext (Fin.ext h)⟩

theorem block_sum (d k i : Nat) (x y : Vec) :
    block d (add x y) i k = block d x i k + block d y i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [block, block, block, ih]
    unfold add
    omega

theorem block_translate (d k i s : Nat) (x : Vec) :
    block d (fun j => x (j+s)) i k = block d x (i+s) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [block, block, ih, show i+k*d+s = i+s+k*d by omega]

/-- A potential for the displacement r. -/
def jump (n r : Nat) : Vec := fun i =>
  (((i+r)/n : Nat) : Int) - ((i/n : Nat) : Int)

theorem jump_blocks (hd : 0 < d) (hk : 0 < k) (q i : Nat) :
    block d (jump (k*d) (q*d)) i k = (q : Int) := by
  induction q with
  | zero =>
    have he : jump (k*d) (0*d) = fun _ => 0 := by funext j; simp [jump]
    rw [he, block_constant, Int.mul_zero]
    rfl
  | succ q ih =>
    have he : jump (k*d) ((q+1)*d) =
        add (jump (k*d) (q*d)) (fun j => carry d k (j+q*d)) := by
      funext j
      simp only [add, jump, carry, Nat.succ_mul, ← Nat.add_assoc]
      omega
    rw [he, block_sum, ih, block_translate, carry_one hd hk, Int.ofNat_succ]

/-- Each allowed displacement gives a hidden difference on every proper fold. -/
theorem jump_hidden {r : Nat} (hn : 1 < n) (hr : Preserves n r) :
    HiddenAll n (delta (jump n r)) := by
  intro d k ht he i
  have hd : d ∣ n := ⟨k,he.trans (Nat.mul_comm _ _)⟩
  have hk : k ∣ n := ⟨d,he⟩
  have hd0 := Nat.pos_of_dvd_of_pos hd (show 0 < n by omega)
  have hk0 := Nat.pos_of_dvd_of_pos hk (show 0 < n by omega)
  have hr' := Nat.div_mul_cancel (hr d hd ht)
  rw [block_delta, he, ← hr', jump_blocks hd0 hk0, jump_blocks hd0 hk0, Int.sub_self]

theorem jump_moment {r : Nat} (hn : 1 < n) (hr : Preserves n r) (hrn : r < n) :
    moment (delta (jump n r)) n = (r : Int) := by
  have h0 : jump n r 0 = 0 := by simp [jump, Nat.div_eq_of_lt hrn]
  have hj := jump_blocks (d := 1) Nat.zero_lt_one (show 0 < n by omega) r 0
  rw [Nat.mul_one, Nat.mul_one] at hj
  rw [unit_moment hn (jump_hidden hn hr), mass, potential_delta, block_sub,
    block_constant, h0, Int.mul_zero, Int.sub_zero]
  exact hj

theorem displacement_onto (hn : 1 < n) (r : Advance n) :
    displacement hn (jump_hidden hn r.property) = r := by
  apply Subtype.ext
  apply Fin.ext
  rw [← Int.ofNat_inj, displacement_eq, jump_moment hn r.property r.val.isLt,
    Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr r.val.isLt)]

/-- A hidden signed table. -/
def Table (n : Nat) := {x : Vec // HiddenAll n x}

/-- The equivalence relation is defined by the existence of one common
hidden primitive, independently of the position-sum calculation. -/
def Equivalent (x y : Table n) : Prop :=
  ∃ w, HiddenAll n w ∧ sub x.val y.val = delta w

theorem equivalent_iff (hn : 1 < n) (x y : Table n) :
    Equivalent x y ↔ displacement hn x.property = displacement hn y.property :=
  (displacement_complete hn x.property y.property).symm

def tableSetoid (hn : 1 < n) : Setoid (Table n) where
  r := Equivalent
  iseqv := {
    refl := fun x => (equivalent_iff hn x x).mpr rfl
    symm := fun {x y} h =>
      (equivalent_iff hn y x).mpr ((equivalent_iff hn x y).mp h).symm
    trans := fun {x y z} h k =>
      (equivalent_iff hn x z).mpr
        (((equivalent_iff hn x y).mp h).trans ((equivalent_iff hn y z).mp k))
  }

/-- The quotient of all hidden tables by the differences of hidden tables. -/
def Classes (hn : 1 < n) := Quotient (tableSetoid hn)

def classify (hn : 1 < n) : Classes hn → Advance n :=
  Quotient.lift (s := tableSetoid hn) (fun x => displacement hn x.property)
    (fun x y h => (equivalent_iff hn x y).mp h)

def realize (hn : 1 < n) (r : Advance n) : Classes hn :=
  Quotient.mk (tableSetoid hn) ⟨_, jump_hidden hn r.property⟩

theorem classify_realize (hn : 1 < n) (r : Advance n) : classify hn (realize hn r) = r :=
  displacement_onto hn r

theorem realize_classify (hn : 1 < n) (c : Classes hn) : realize hn (classify hn c) = c := by
  refine Quotient.inductionOn (s := tableSetoid hn) c ?_
  intro x
  apply Quotient.sound
  exact (equivalent_iff hn _ x).mpr (displacement_onto hn (displacement hn x.property))

/-- The number of actual quotient classes agrees with the count of
simultaneous extensions from Addendum 203. -/
def classNumbering (hn : 1 < n) : Numbering (Classes hn) (h n) where
  rank c := (advanceNumbering hn).rank (classify hn c)
  unrank i := realize hn ((advanceNumbering hn).unrank i)
  unrank_rank c := by rw [(advanceNumbering hn).unrank_rank, realize_classify]
  rank_unrank i := by rw [classify_realize, (advanceNumbering hn).rank_unrank]

def jointClassNumbering (hn : 1 < n) :
    Numbering (Classes hn) (joint n / joint (n-1)) := by
  rw [← h_is_joint_ratio (show 0 < n by omega)]
  exact classNumbering hn

def primeClassNumbering {p : Nat} (hp : Prime p) (k : Nat) :
    Numbering (Classes (power_gt_one hp k)) p := by
  simpa only [h_prime hp k] using classNumbering (power_gt_one hp k)

def mixedClassNumbering (hn : 1 < n) (hm : Mixed n) :
    Numbering (Classes hn) 1 := by
  simpa only [h_mixed (Nat.lt_trans Nat.zero_lt_one hn) hm] using classNumbering hn

/-- On mixed lengths every hidden table is itself a difference of a hidden table. -/
theorem mixed_surjective (hn : 1 < n) (hm : Mixed n) (hx : HiddenAll n x) :
    ∃ w, HiddenAll n w ∧ x = delta w := by
  rw [delta_iff hn hx, Int.dvd_iff_emod_eq_zero, ← displacement_eq hn hx]
  have hfull := mixed_forces_full (Nat.lt_trans Nat.zero_lt_one hn) hm
    (displacement hn hx).property
  have hz : (displacement hn hx).val.val = 0 := by
    apply Classical.byContradiction
    intro hp
    exact Nat.not_le_of_gt (displacement hn hx).val.isLt (Nat.le_of_dvd (Nat.pos_of_ne_zero hp) hfull)
  rw [hz]
  rfl

/-- Joint quotient labels for a independent coarse rows. -/
def rowClassNumbering (hn : 1 < n) (a : Nat) :
    Numbering (Fin a → Classes hn) ((h n)^a) :=
  (classNumbering hn).rows (h_positive (Nat.lt_trans Nat.zero_lt_one hn)) a

/-- Exactly one class realizes each extension displacement, and no other
displacements occur. The right side describes only readings on the counters. -/
theorem class_iff_extension (hn : 1 < n) (r : Fin n) :
    (∃ c : Classes hn, (classify hn c).val = r ∧
      ∀ c' : Classes hn, (classify hn c').val = r → c' = c) ↔
      ∀ x : Nat, ∃ y : Nat, (∀ d, 0 < d → d < n → y % d = x % d) ∧
        y % n = (x + r.val) % n := by
  rw [← preserves_iff_extensions_at_every_mark hn]
  constructor
  · rintro ⟨c,hc,_⟩
    rw [← hc]
    exact (classify hn c).property
  · intro hr
    let a : Advance n := ⟨r,hr⟩
    refine ⟨realize hn a, ?_, ?_⟩
    · rw [classify_realize]
    · intro c' hc'
      have he : classify hn c' = a := Subtype.ext hc'
      exact (realize_classify hn c').symm.trans (congrArg (realize hn) he)

/-- The mixed case loses no further classes at any finite difference depth. -/
theorem mixed_all_depths (hn : 1 < n) (hm : Mixed n) (r : Nat) (hx : HiddenAll n x) :
    ∃ w, HiddenAll n w ∧ x = iter r w := by
  induction r generalizing x with
  | zero => exact ⟨x,hx,rfl⟩
  | succ r ih =>
    obtain ⟨u,hu,he⟩ := mixed_surjective hn hm hx
    obtain ⟨w,hw,hw'⟩ := ih hu
    exact ⟨w,hw,by rw [he, hw']; rfl⟩

/-! ## Reduction of all prime-power folds to the largest proper fold -/

theorem block_append (d : Nat) (x : Vec) (i u v : Nat) :
    block d x i (u+v) = block d x i u + block d x (i+u*d) v := by
  induction v with
  | zero => exact (Int.add_zero _).symm
  | succ v ih =>
    rw [Nat.add_succ, block, ih, block,
      Nat.add_mul, ← Nat.add_assoc, Int.add_assoc]

theorem block_regroup (d p q : Nat) (x : Vec) (i : Nat) :
    block d (fun j => block (q*d) x j p) i q = block d x i (p*q) := by
  induction p with
  | zero =>
    change block d (fun _ => 0) i q = _
    rw [block_constant, Int.mul_zero, Nat.zero_mul]
    rfl
  | succ p ih =>
    change block d (add (fun j => block (q*d) x j p) (fun j => x (j+p*(q*d)))) i q = _
    rw [block_sum, ih, block_translate, Nat.succ_mul, block_append, Nat.mul_assoc]

theorem coarser_fold {p q : Nat} (hx : Hidden (q*d) p x) : Hidden d (p*q) x := by
  intro i
  rw [← block_regroup, funext hx, block_constant, Int.mul_zero]

theorem prime_all_iff {p : Nat} (hp : Prime p) (k : Nat) :
    HiddenAll (p^(k+1)) x ↔ Hidden (p^k) p x := by
  constructor
  · intro hx
    exact hx _ _ ((Nat.pow_lt_pow_iff_right hp.1).mpr (Nat.lt_succ_self k))
      Nat.pow_succ'
  · intro hx d t hd he
    have hdvd : d ∣ p^(k+1) := ⟨t, he.trans (Nat.mul_comm _ _)⟩
    have hd0 := Nat.pos_of_dvd_of_pos hdvd (Nat.lt_trans Nat.zero_lt_one (power_gt_one hp k))
    obtain ⟨q,hq⟩ := proper_divisor_of_power hp hdvd hd
    rw [Nat.mul_comm d q] at hq
    have ht : t = p*q := by
      apply Nat.eq_of_mul_eq_mul_right hd0
      rw [← he, Nat.pow_succ', hq, Nat.mul_assoc]
    rw [ht]
    rw [hq] at hx
    exact coarser_fold hx

/-- The depth-r labels survive every proper fold. Existence and uniqueness
hold for the label and the hidden primitive together. -/
theorem prime_all_normal_form {p : Nat} (hp : Prime p) (k r : Nat)
    (hx : HiddenAll (p^(k+1)) x) :
    ∃ i : Fin (p^r), ∃ w : Vec, HiddenAll (p^(k+1)) w ∧
      x = add (rep (p^k) p r i.val) (iter r w) ∧
      ∀ j : Fin (p^r), ∀ v : Vec, HiddenAll (p^(k+1)) v →
        x = add (rep (p^k) p r j.val) (iter r v) → i = j ∧ w = v := by
  have hp0 := Nat.lt_trans Nat.zero_lt_one hp.1
  have hm : 0 < p^k := Nat.pow_pos hp0
  obtain ⟨i,hi,w,hw,he⟩ := normal_form hm hp0 r ((prime_all_iff hp k).mp hx)
  refine ⟨⟨i,hi⟩,w,(prime_all_iff hp k).mpr hw,he,?_⟩
  intro j v hv he'
  obtain ⟨heq,hwv⟩ := unique_normal_form hm hp0 hi j.isLt hw ((prime_all_iff hp k).mp hv)
    (he.symm.trans he')
  exact ⟨Fin.ext heq,hwv⟩

end R2D.A235.Bridge
