/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
# Prime Recurrence and the Elementary Multiplicity of Replacement

Unroll an oriented n-place cycle as a sequence on the natural numbers, with
n = p*m. We retain every sum within a residue class modulo m. The difference
of two such tables is hidden when every m-spaced block of p terms sums to zero.
This alone forces periodicity. We take S x i = x (i+1), and Δ = I − S.

The proof constructs representatives explicitly and only uses p > 0, m > 0.
For n a power of a prime p, m is the largest proper divisor and this one fold
contains every proper fold. The proofs do not assume a bound on the number of
changes or the availability of a physical device implementing the chosen test.
-/

namespace R2D.A235

abbrev Vec := Nat → Int

def add (x y : Vec) : Vec := fun i => x i + y i
def sub (x y : Vec) : Vec := fun i => x i - y i
def scale (d : Int) (x : Vec) : Vec := fun i => d * x i
def shift (x : Vec) : Vec := fun i => x (i+1)
def delta (x : Vec) : Vec := sub x (shift x)

def block (m : Nat) (x : Vec) (i : Nat) : Nat → Int
  | 0 => 0
  | p+1 => block m x i p + x (i + p*m)

def Hidden (m p : Nat) (x : Vec) : Prop :=
  ∀ i, block m x i p = 0

variable {m p : Nat} {x y z : Vec}

theorem block_sub (m p : Nat) (x y : Vec) (i : Nat) :
    block m (sub x y) i p = block m x i p - block m y i p := by
  induction p with
  | zero => simp [block]
  | succ p ih =>
    rw [block, block, block, ih]
    unfold sub
    omega

theorem block_scale (m p : Nat) (x : Vec) (i : Nat) (c : Int) :
    block m (scale c x) i p = c * block m x i p := by
  induction p with
  | zero => simp [block]
  | succ p ih =>
    rw [block, block, ih]
    exact (Int.mul_add _ _ _).symm

theorem block_constant (m p : Nat) (i : Nat) (c : Int) :
    block m (fun _ => c) i p = (p : Int) * c := by
  induction p with
  | zero => simp [block]
  | succ p ih => simp only [block, ih, Int.ofNat_succ, Int.add_mul, Int.one_mul]

theorem block_shift (m p : Nat) (x : Vec) (i : Nat) :
    block m (shift x) i p = block m x (i+1) p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [block, block, ih]
    unfold shift
    rw [show i + p*m + 1 = i + 1 + p*m by omega]

theorem block_delta (m p : Nat) (x : Vec) (i : Nat) :
    block m (delta x) i p = block m x i p - block m x (i+1) p := by
  rw [delta, block_sub, block_shift]

theorem hidden_zero (m p : Nat) : Hidden m p (fun _ => 0) := by
  intro i
  rw [block_constant, Int.mul_zero]

theorem Hidden.sub_closed (hx : Hidden m p x) (hy : Hidden m p y) :
    Hidden m p (sub x y) := by
  intro i
  rw [block_sub, hx i, hy i]
  rfl

theorem Hidden.shift_closed (hx : Hidden m p x) : Hidden m p (shift x) := by
  intro i
  rw [block_shift, hx (i+1)]

theorem Hidden.delta_closed (hx : Hidden m p x) : Hidden m p (delta x) :=
  hx.sub_closed hx.shift_closed

theorem block_slide (m p : Nat) (x : Vec) (i : Nat) :
    block m x (i+m) p + x i = block m x i p + x (i+p*m) := by
  induction p with
  | zero => simp [block]
  | succ p ih =>
    rw [block, block, Nat.succ_mul, show i + m + p*m = i + (p*m+m) by omega]
    omega

theorem Hidden.period (hx : Hidden m p x) (i : Nat) : x (i+p*m) = x i := by
  have e := block_slide m p x i
  rw [hx (i+m), hx i] at e
  omega

theorem constant_of_delta_zero (h : delta x = fun _ => 0) (i : Nat) : x i = x 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e : x i - x (i+1) = 0 := congrFun h i
    omega

theorem delta_sub (x y : Vec) : delta (sub x y) = sub (delta x) (delta y) := by
  funext i
  simp only [delta, sub, shift]
  omega

theorem delta_injective (hp : 0 < p) (hx : Hidden m p x) (hy : Hidden m p y)
    (h : delta x = delta y) : x = y := by
  have hd : delta (sub x y) = fun _ => 0 := by
    rw [delta_sub, h]
    funext i
    simp [sub]
  have hc : sub x y = fun _ => sub x y 0 := funext (constant_of_delta_zero hd)
  have hs := hx.sub_closed hy 0
  rw [hc, block_constant] at hs
  have eq := (Int.mul_eq_zero.mp hs).resolve_left (by omega)
  funext i
  have e := constant_of_delta_zero hd i
  unfold sub at *
  omega

/-- Negative running sum, so its forward difference in our convention is x. -/
def potential (x : Vec) : Vec
  | 0 => 0
  | i+1 => potential x i - x i

theorem delta_potential (x : Vec) : delta (potential x) = x := by
  funext i
  change potential x i - potential x (i+1) = x i
  rw [potential]
  omega

def mass (m p : Nat) (x : Vec) : Int := block m (potential x) 0 p

theorem Hidden.mass_at (hx : Hidden m p x) (i : Nat) :
    block m (potential x) i p = mass m p x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have eq := block_delta m p (potential x) i
    rw [delta_potential, hx i] at eq
    omega

/-- An integral potential with block sum one. -/
def carry (m p : Nat) : Vec := fun i =>
  (((i+m)/(p*m) : Nat) : Int) - ((i/(p*m) : Nat) : Int)

theorem carry_block (m p q i : Nat) :
    block m (carry m p) i q =
      (((i+q*m)/(p*m) : Nat) : Int) - ((i/(p*m) : Nat) : Int) := by
  induction q with
  | zero => simp [block]
  | succ q ih =>
    rw [block, ih, Nat.succ_mul, ← Nat.add_assoc]
    unfold carry
    omega

theorem carry_one (hm : 0 < m) (hp : 0 < p) (i : Nat) :
    block m (carry m p) i p = 1 := by
  rw [carry_block, Nat.add_div_right i (Nat.mul_pos hp hm)]
  omega

def digit (m p d : Nat) : Vec := delta (scale (d : Int) (carry m p))

theorem digit_hidden (hm : 0 < m) (hp : 0 < p) (d : Nat) :
    Hidden m p (digit m p d) := by
  intro i
  simp only [digit, block_delta, block_scale, carry_one hm hp, Int.sub_self]

theorem split_digit (hm : 0 < m) (hp : 0 < p) (hx : Hidden m p x) :
    ∃ d : Nat, d < p ∧ ∃ w : Vec, Hidden m p w ∧ x = add (digit m p d) (delta w) := by
  let a := mass m p x
  let d := (a % (p : Int)).toNat
  let q := a / (p : Int)
  have hn := Int.emod_nonneg a (show (p : Int) ≠ 0 by omega)
  have hl := Int.emod_lt_of_pos a (show 0 < (p : Int) by omega)
  have eq : (d : Int) + (p : Int) * q = a := by
    dsimp only [d, q]
    rw [Int.toNat_of_nonneg hn, Int.emod_add_ediv]
  let w := sub (sub (potential x) (scale d (carry m p))) (fun _ => q)
  refine ⟨d, by unfold d; omega, w, ?_, ?_⟩
  · intro i
    rw [show w = sub (sub (potential x) (scale d (carry m p))) (fun _ => q) from rfl,
      block_sub, block_sub, hx.mass_at, block_scale, carry_one hm hp, block_constant, Int.mul_one]
    change a - d - (p : Int) * q = 0
    omega
  · unfold w digit
    rw [delta_sub, delta_sub, delta_potential]
    funext i
    simp only [add, sub, delta, shift]
    omega

theorem digit_unique (hm : 0 < m) (hp : 0 < p) {d e : Nat} (hd : d < p) (he : e < p)
    (hx : Hidden m p x) (hy : Hidden m p y)
    (h : add (digit m p d) (delta x) = add (digit m p e) (delta y)) :
    d = e ∧ x = y := by
  let w := sub (sub (scale d (carry m p)) (scale e (carry m p))) (sub y x)
  have hw : delta w = fun _ => 0 := by
    unfold w
    rw [delta_sub, delta_sub, delta_sub]
    funext i
    have hi := congrFun h i
    unfold digit add at hi
    simp only [sub]
    omega
  have hc := funext (constant_of_delta_zero hw)
  have hb := congrArg (fun v => block m v 0 p) hc
  change block m w 0 p = block m (fun _ => w 0) 0 p at hb
  rw [block_constant] at hb
  have hde : (d : Int) - e = (p : Int)*w 0 := by
    conv at hb =>
      lhs
      unfold w
      rw [block_sub, block_sub, block_sub, block_scale, block_scale,
        carry_one hm hp, hx 0, hy 0]
    simpa using hb
  have hmod := congrArg (fun t : Int => t % (p : Int))
    (show (e : Int) + (p : Int)*w 0 = d by omega)
  simp only [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (show 0 ≤ (d : Int) by omega)
    (show (d : Int) < p by omega), Int.emod_eq_of_lt (show 0 ≤ (e : Int) by omega)
    (show (e : Int) < p by omega)] at hmod
  have de : d = e := by omega
  refine ⟨de, delta_injective hp hx hy ?_⟩
  subst e
  funext i
  have hi := congrFun h i
  unfold add at hi
  omega

/-- r successive differences. -/
def iter : Nat → Vec → Vec
  | 0, x => x
  | r+1, x => delta (iter r x)

theorem iter_hidden (hx : Hidden m p x) (r : Nat) : Hidden m p (iter r x) := by
  induction r with
  | zero => exact hx
  | succ r ih => exact ih.delta_closed

theorem iter_sub (x y : Vec) (r : Nat) :
    iter r (sub x y) = sub (iter r x) (iter r y) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [iter, ih, delta_sub, iter, iter]

theorem iter_zero (r : Nat) : iter r (fun _ => 0) = fun _ => 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [iter, ih]
    funext i
    rfl

theorem iter_injective (hp : 0 < p) (hx : Hidden m p x) (hy : Hidden m p y)
    (r : Nat) (h : iter r x = iter r y) : x = y := by
  induction r with
  | zero => exact h
  | succ r ih =>
    exact ih (delta_injective hp (iter_hidden hx r) (iter_hidden hy r) h)

theorem Hidden.add_closed (hx : Hidden m p x) (hy : Hidden m p y) :
    Hidden m p (add x y) := by
  have he : add x y = sub x (sub (fun _ => 0) y) := by
    funext i
    simp [add, sub]
  rw [he]
  exact hx.sub_closed ((hidden_zero m p).sub_closed hy)

theorem iter_add (x y : Vec) (r : Nat) :
    iter r (add x y) = add (iter r x) (iter r y) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [iter, ih, iter, iter]
    funext i
    simp only [add, delta, sub, shift]
    omega

/-- The digit at depth zero is the least significant digit. -/
def rep (m p : Nat) : Nat → Nat → Vec
  | 0, _ => fun _ => 0
  | r+1, i => add (digit m p (i % p)) (delta (rep m p r (i / p)))

theorem rep_hidden (hm : 0 < m) (hp : 0 < p) (r i : Nat) :
    Hidden m p (rep m p r i) := by
  induction r generalizing i with
  | zero => exact hidden_zero m p
  | succ r ih => exact (digit_hidden hm hp _).add_closed (ih _).delta_closed

theorem split_rep (m p r i : Nat) (x : Vec) :
    add (rep m p (r+1) i) (iter (r+1) x) =
      add (digit m p (i % p)) (delta (add (rep m p r (i / p)) (iter r x))) := by
  rw [rep, iter]
  funext k
  simp only [add, delta, sub, shift]
  omega

/-- Every hidden change admits a decomposition indexed by a word in 0,...,p^r−1. -/
theorem normal_form (hm : 0 < m) (hp : 0 < p) (r : Nat) (hx : Hidden m p x) :
    ∃ i : Nat, i < p^r ∧ ∃ w : Vec, Hidden m p w ∧
      x = add (rep m p r i) (iter r w) := by
  induction r generalizing x with
  | zero =>
    refine ⟨0, by simp, x, hx, ?_⟩
    funext j
    simp [rep, iter, add]
  | succ r ih =>
    obtain ⟨d, hd, v, hv, h⟩ := split_digit hm hp hx
    obtain ⟨k, hk, w, hw, e⟩ := ih hv
    refine ⟨d + k*p, ?_, w, hw, ?_⟩
    · rw [Nat.pow_succ]
      calc
        d + k*p < p + k*p := Nat.add_lt_add_right hd _
        _ = (k+1)*p := by rw [Nat.succ_mul, Nat.add_comm]
        _ ≤ p^r * p := Nat.mul_le_mul_right p hk
    · rw [split_rep, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd,
        Nat.add_mul_div_right d k hp, Nat.div_eq_of_lt hd, Nat.zero_add, ← e, ← h]

theorem unique_normal_form (hm : 0 < m) (hp : 0 < p) {r i j : Nat}
    (hi : i < p^r) (hj : j < p^r) (hx : Hidden m p x) (hy : Hidden m p y)
    (h : add (rep m p r i) (iter r x) = add (rep m p r j) (iter r y)) :
    i = j ∧ x = y := by
  induction r generalizing i j with
  | zero =>
    simp only [Nat.pow_zero] at hi hj
    refine ⟨by omega, ?_⟩
    funext k
    have he := congrFun h k
    simpa [add, iter, rep] using he
  | succ r ih =>
    rw [split_rep, split_rep] at h
    have ha := (rep_hidden hm hp r (i/p)).add_closed (iter_hidden hx r)
    have hb := (rep_hidden hm hp r (j/p)).add_closed (iter_hidden hy r)
    obtain ⟨hmod, htail⟩ := digit_unique hm hp (Nat.mod_lt i hp) (Nat.mod_lt j hp) ha hb h
    rw [Nat.pow_succ] at hi hj
    obtain ⟨hq,hxy⟩ := ih ((Nat.div_lt_iff_lt_mul hp).mpr hi)
      ((Nat.div_lt_iff_lt_mul hp).mpr hj) htail
    refine ⟨?_,hxy⟩
    calc
      i = i%p + p*(i/p) := (Nat.mod_add_div i p).symm
      _ = j%p + p*(j/p) := by rw [hmod, hq]
      _ = j := Nat.mod_add_div j p

def depth (m p r : Nat) (x : Vec) : Prop :=
  ∃ w, Hidden m p w ∧ x = iter r w

def sameRow (m p r : Nat) (x y : Vec) : Prop :=
  ∀ t, Hidden m p t → (depth m p r (add x t) ↔ depth m p r (add y t))

theorem depth_sub (r : Nat) (hx : depth m p r x) (hy : depth m p r y) :
    depth m p r (sub x y) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  exact ⟨sub u v, hu.sub_closed hv, (iter_sub u v r).symm⟩

theorem depth_add (r : Nat) (hx : depth m p r x) (hy : depth m p r y) :
    depth m p r (add x y) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  exact ⟨add u v, hu.add_closed hv, (iter_add u v r).symm⟩

/-- Equal answers for every ending exactly characterize the difference subgroup. -/
theorem sameRow_iff (hy : Hidden m p y) (r : Nat) :
    sameRow m p r x y ↔ depth m p r (sub x y) := by
  constructor
  · intro he
    let t := sub (fun _ => 0) y
    have ht : Hidden m p t := (hidden_zero m p).sub_closed hy
    have hz : depth m p r (add y t) := by
      refine ⟨fun _ => 0, hidden_zero m p, ?_⟩
      rw [iter_zero]
      funext i
      simp only [add, t, sub]
      omega
    rw [show sub x y = add x t by funext i; simp only [t, sub, add]; omega]
    exact (he t ht).mpr hz
  · intro hd t _
    constructor
    · intro ha
      rw [show add y t = sub (add x t) (sub x y) by
        funext i; simp only [add, sub]; omega]
      exact depth_sub r ha hd
    · intro ha
      rw [show add x t = add (add y t) (sub x y) by
        funext i; simp only [add, sub]; omega]
      exact depth_add r ha hd

/-- Exact, all-depth catalogue: the p^r representatives attain all continuation rows. -/
theorem rows_covered (hm : 0 < m) (hp : 0 < p) (r : Nat) (hx : Hidden m p x) :
    ∃ i : Fin (p^r), sameRow m p r x (rep m p r i.val) := by
  obtain ⟨i, hi, w, hw, hxw⟩ := normal_form hm hp r hx
  refine ⟨⟨i,hi⟩, (sameRow_iff (rep_hidden hm hp r i) r).mpr ⟨w,hw,?_⟩⟩
  rw [hxw]
  funext j
  simp only [sub, add]; omega

theorem rows_separated (hm : 0 < m) (hp : 0 < p) (r : Nat) (i j : Fin (p^r))
    (he : sameRow m p r (rep m p r i.val) (rep m p r j.val)) : i = j := by
  obtain ⟨w,hw,hwj⟩ := (sameRow_iff (rep_hidden hm hp r j.val) r).mp he
  have eq :
      add (rep m p r i.val) (iter r (fun _ => 0)) = add (rep m p r j.val) (iter r w) := by
    rw [iter_zero, ← hwj]
    funext k
    simp only [add, sub]
    omega
  exact Fin.ext (unique_normal_form hm hp i.isLt j.isLt (hidden_zero m p) hw eq).1

-- A counting lemma adapted from Addendum 232, Profiles.code_list_bound.
/-- Distinct codes in a list require at least as many entries as inputs. -/
theorem code_list_bound {D : Nat} (xs : List Nat) (code : Fin D → Nat)
    (mem : ∀ i, code i ∈ xs) (sep : ∀ i j, code i = code j → i = j) :
    D ≤ xs.length := by
  induction D generalizing xs with
  | zero => exact Nat.zero_le _
  | succ D ih =>
    let last : Fin (D+1) := ⟨D, by omega⟩
    let lift : Fin D → Fin (D+1) := fun i => ⟨i.val, by omega⟩
    have avail : ∀ i, code (lift i) ∈ xs.erase (code last) := by
      intro i
      have ne : code (lift i) ≠ code last := by
        intro eq
        have e : i.val = D := congrArg Fin.val (sep _ _ eq)
        omega
      exact (List.mem_erase_of_ne ne).mpr (mem _)
    have bound := ih _ (fun i => code (lift i)) avail
      (fun _ _ e => Fin.ext (congrArg (fun i : Fin (D+1) => i.val) (sep _ _ e)))
    rw [List.length_erase_of_mem (mem last)] at bound
    have := List.length_pos_of_mem (mem last)
    omega

/-- A record must decide all translated depth tests. It may have extra distinctions.
This result measures freely assignable labels, with no constraint on computation. -/
theorem capacity_iff (hm : 0 < m) (hp : 0 < p) (r N : Nat) :
    (∃ record : Vec → Fin N, ∀ x y, Hidden m p x → Hidden m p y →
      record x = record y → sameRow m p r x y) ↔ p^r ≤ N := by
  constructor
  · rintro ⟨record, sufficient⟩
    let code := fun i : Fin (p^r) => (record (rep m p r i.val)).val
    have mem : ∀ i, code i ∈ List.range N := fun i =>
      List.mem_range.mpr (record (rep m p r i.val)).isLt
    have sep : ∀ i j, code i = code j → i = j := by
      intro i j he
      exact rows_separated hm hp r i j (sufficient _ _ (rep_hidden hm hp r i.val)
        (rep_hidden hm hp r j.val) (Fin.ext he))
    simpa only [List.length_range] using code_list_bound _ code mem sep
  · intro hN
    classical
    have h : ∀ x : Vec, ∃ i : Fin (p^r), Hidden m p x → sameRow m p r x (rep m p r i.val) := by
      intro x
      by_cases hx : Hidden m p x
      · obtain ⟨i,hi⟩ := rows_covered hm hp r hx
        exact ⟨i, fun _ => hi⟩
      · exact ⟨⟨0, Nat.pow_pos hp⟩, fun hx' => False.elim (hx hx')⟩
    let idx := fun x => Classical.choose (h x)
    refine ⟨fun x => ⟨(idx x).val, Nat.lt_of_lt_of_le (idx x).isLt hN⟩, ?_⟩
    intro x y hx hy he t ht
    have eq : (idx x).val = (idx y).val := congrArg (fun e : Fin N => e.val) he
    have heq : depth m p r (add x t) ↔ depth m p r (add (rep m p r (idx x).val) t) :=
      Classical.choose_spec (h x) hx t ht
    rw [eq] at heq
    exact heq.trans (Classical.choose_spec (h y) hy t ht).symm

/-! ## The first digit as the ordinary displacement moment -/

def total (x : Vec) (n : Nat) : Int := block 1 x 0 n

theorem total_succ (x : Vec) (n : Nat) : total x (n+1) = total x n + x n := by
  simp only [total, block, Nat.mul_one, Nat.zero_add]

theorem total_add (x y : Vec) (n : Nat) : total (add x y) n = total x n + total y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total_succ, total_succ, total_succ, ih]
    unfold add
    omega

theorem total_append (x : Vec) (u v : Nat) :
    total x (u+v) = total x u + total (fun i => x (i+u)) v := by
  induction v with
  | zero => exact (Int.add_zero _).symm
  | succ v ih =>
    rw [← Nat.add_assoc, total_succ, ih, total_succ _ v, Nat.add_comm v u, Int.add_assoc]

theorem total_blocks (m p : Nat) (x : Vec) :
    total (fun i => block m x i p) m = total x (p*m) := by
  induction p with
  | zero =>
    rw [Nat.zero_mul]
    change block 1 (fun _ => 0) 0 m = 0
    rw [block_constant, Int.mul_zero]
  | succ p ih =>
    change total (add (fun i => block m x i p) (fun i => x (i+p*m))) m = _
    rw [total_add, ih, Nat.succ_mul, total_append]

theorem Hidden.total_zero (hx : Hidden m p x) : total x (p*m) = 0 := by
  rw [← total_blocks, funext hx, total, block_constant, Int.mul_zero]

theorem potential_total (x : Vec) (n : Nat) : potential x n = -total x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [potential, total_succ, ih]
    omega

def moment (x : Vec) (n : Nat) := total (fun i => (i : Int) * x i) n

theorem moment_partial (x : Vec) (n : Nat) :
    moment x n = total (potential x) n - (n : Int) * potential x n + potential x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold moment at *
    rw [total_succ, ih, total_succ, potential, Int.ofNat_succ, Int.add_mul, Int.one_mul,
      Int.mul_sub]
    omega

theorem Hidden.moment_eq (hx : Hidden m p x) :
    moment x (p*m) = (m : Int) * mass m p x := by
  rw [moment_partial, potential_total, hx.total_zero, Int.neg_zero, Int.mul_zero, Int.sub_zero, Int.add_zero,
    ← total_blocks, funext hx.mass_at, total, block_constant]

theorem potential_sub (x y : Vec) : potential (sub x y) = sub (potential x) (potential y) := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [potential, sub] at *
    omega

theorem potential_delta (x : Vec) : potential (delta x) = sub x (fun _ => x 0) := by
  funext i
  induction i with
  | zero => exact (Int.sub_self _).symm
  | succ i ih =>
    rw [potential, ih]
    simp only [sub, delta, shift]
    omega

theorem first_iff (hx : Hidden m p x) :
    depth m p 1 x ↔ mass m p x % (p : Int) = 0 := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    change block m (potential (delta w)) 0 p % (p : Int) = 0
    rw [potential_delta, block_sub, hw 0, block_constant]
    exact Int.emod_eq_zero_of_dvd ⟨-w 0, by rw [Int.mul_neg, Int.zero_sub]⟩
  · intro h
    let q := mass m p x / (p : Int)
    have eq : (p : Int) * q = mass m p x := by
      simpa only [h,Int.zero_add] using Int.emod_add_ediv (mass m p x) (p : Int)
    refine ⟨sub (potential x) (fun _ => q), ?_, ?_⟩
    · intro i
      rw [block_sub, hx.mass_at, block_constant, eq, Int.sub_self]
    · change x = delta (sub (potential x) (fun _ => q))
      rw [delta_sub, delta_potential]
      funext i
      simp only [sub, delta, shift]
      omega

/-- A single integer-valued statistic recovers and separates all first-level rows. -/
theorem sameRow_moment (hm : 0 < m) (hx : Hidden m p x) (hy : Hidden m p y) :
    sameRow m p 1 x y ↔
      (moment x (p*m) / (m : Int)) % (p : Int) =
      (moment y (p*m) / (m : Int)) % (p : Int) := by
  have hn : (m : Int) ≠ 0 := by omega
  rw [hx.moment_eq, hy.moment_eq, Int.mul_ediv_cancel_left _ hn, Int.mul_ediv_cancel_left _ hn,
    Int.emod_eq_emod_iff_emod_sub_eq_zero, sameRow_iff hy, first_iff (hx.sub_closed hy)]
  unfold mass
  rw [potential_sub, block_sub]

/-! ## Joining passages, moving the origin and distinguishing children -/

theorem sameRow_join {r : Nat} {u v : Vec} (hy : Hidden m p y) (hv : Hidden m p v)
    (h : sameRow m p r x y) (h' : sameRow m p r u v) :
    sameRow m p r (add x u) (add y v) := by
  rw [sameRow_iff (hy.add_closed hv), show sub (add x u) (add y v) = add (sub x y) (sub u v) by
    funext i; simp only [add, sub]; omega]
  exact depth_add r ((sameRow_iff hy r).mp h) ((sameRow_iff hv r).mp h')

theorem iter_shift (x : Vec) (r : Nat) : iter r (shift x) = shift (iter r x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [iter, iter, ih]
    rfl

/-- A common change of origin preserves continuation equivalence. -/
theorem sameRow_shift {r : Nat} (hy : Hidden m p y) (h : sameRow m p r x y) :
    sameRow m p r (shift x) (shift y) := by
  obtain ⟨w, hw, e⟩ := (sameRow_iff hy r).mp h
  refine (sameRow_iff hy.shift_closed r).mpr ⟨shift w, hw.shift_closed, ?_⟩
  rw [iter_shift, ← e]
  rfl

theorem iter_succ_right (r : Nat) (x : Vec) : iter (r+1) x = iter r (delta x) := by
  induction r with
  | zero => rfl
  | succ r ih => exact congrArg delta ih

theorem sameRow_layer (hp : 0 < p) (r : Nat) (hx : Hidden m p x) (hy : Hidden m p y) :
    sameRow m p (r+1) (iter r x) (iter r y) ↔ sameRow m p 1 x y := by
  rw [sameRow_iff (iter_hidden hy r), sameRow_iff hy, ← iter_sub]
  constructor
  · rintro ⟨w,hw,h⟩
    rw [iter_succ_right] at h
    exact ⟨w,hw,iter_injective hp (hx.sub_closed hy) hw.delta_closed r h⟩
  · rintro ⟨w,hw,h⟩
    exact ⟨w,hw,by rw [iter_succ_right, h]; rfl⟩

def child (m p r : Nat) (x : Vec) (d : Fin p) : Vec :=
  add x (iter r (digit m p d.val))

theorem child_hidden (hm : 0 < m) (hp : 0 < p) (hx : Hidden m p x) (r : Nat) (d : Fin p) :
    Hidden m p (child m p r x d) :=
  hx.add_closed (iter_hidden (digit_hidden hm hp d.val) r)

theorem child_parent (hm : 0 < m) (hp : 0 < p) (hx : Hidden m p x) (r : Nat) (d : Fin p) :
    sameRow m p r (child m p r x d) x := by
  refine (sameRow_iff hx r).mpr ⟨digit m p d.val, digit_hidden hm hp _, ?_⟩
  funext i
  simp only [child, add, sub]
  omega

/-- Every row at the next depth above x is represented by one of the p children. -/
theorem child_cover (hm : 0 < m) (hp : 0 < p) (hx : Hidden m p x) (r : Nat)
    (h : sameRow m p r y x) :
    ∃ d : Fin p, sameRow m p (r+1) y (child m p r x d) := by
  obtain ⟨w, hw, e⟩ := (sameRow_iff hx r).mp h
  obtain ⟨d,hd,v,hv,hv'⟩ := split_digit hm hp hw
  refine ⟨⟨d,hd⟩, (sameRow_iff (child_hidden hm hp hx r _) _).mpr ⟨v,hv,?_⟩⟩
  rw [hv', iter_add] at e
  rw [iter_succ_right]
  funext i
  have h0 := congrFun e i
  simp only [child, add, sub] at *
  omega

/-- Distinct children have different continuation rows at the next depth. -/
theorem child_separated (hm : 0 < m) (hp : 0 < p) (hx : Hidden m p x) (r : Nat)
    (d e : Fin p) (h : sameRow m p (r+1) (child m p r x d) (child m p r x e)) : d = e := by
  have he := (sameRow_iff (child_hidden hm hp hx r e) _).mp h
  have eq : sub (child m p r x d) (child m p r x e) =
      sub (iter r (digit m p d.val)) (iter r (digit m p e.val)) := by
    funext i
    simp only [child, add, sub]
    omega
  rw [eq, ← sameRow_iff (iter_hidden (digit_hidden hm hp e.val) r),
    sameRow_layer hp r (digit_hidden hm hp d.val) (digit_hidden hm hp e.val),
    sameRow_iff (digit_hidden hm hp e.val)] at he
  obtain ⟨w,hw,hw'⟩ := he
  have heq : add (digit m p d.val) (delta (fun _ => 0)) = add (digit m p e.val) (delta w) := by
    change sub (digit m p d.val) (digit m p e.val) = delta w at hw'
    rw [← hw']
    funext i
    simp only [add, sub, delta, shift]
    omega
  exact Fin.ext (digit_unique hm hp d.isLt e.isLt (hidden_zero m p) hw heq).1

/-- At n=3, one full second difference is a rotated multiple of three. -/
theorem three_place_identity (hx : Hidden 1 3 x) : iter 2 x = scale (-3) (shift x) := by
  funext i
  have h := hx i
  simp [block] at h
  simp only [iter, delta, shift, sub, scale, show i + 1 + 1 = i + 2 by rfl]
  omega

theorem three_place_depth (hx : Hidden 1 3 x) :
    depth 1 3 2 x ↔ ∀ i, (3 : Int) ∣ x i := by
  constructor
  · rintro ⟨w,hw,rfl⟩ i
    rw [three_place_identity hw]
    exact ⟨-w (i+1), by simp only [scale, shift]; omega⟩
  · intro h
    let v : Vec := fun i => x i / (-3)
    have hv : scale (-3) v = x := funext fun i =>
      Int.mul_ediv_cancel_of_dvd (Int.neg_dvd.mpr (h i))
    have hvh : Hidden 1 3 v := by
      intro i
      have eq := hx i
      rw [← hv, block_scale] at eq
      omega
    refine ⟨shift (shift v), hvh.shift_closed.shift_closed, ?_⟩
    rw [three_place_identity hvh.shift_closed.shift_closed]
    have per : shift (shift (shift v)) = v := funext fun i => hvh.period i
    rw [per, hv]

theorem two_place_identity (hx : Hidden 1 2 x) (r : Nat) : iter r x = scale (2^r) x := by
  induction r with
  | zero =>
    funext i
    simp [iter, scale]
  | succ r ih =>
    funext i
    have h := hx i
    simp [block] at h
    have eq : x (i+1) = -x i := by omega
    rw [iter, ih]
    simp only [delta, shift, sub, scale, eq, Int.mul_neg, Int.pow_succ, Int.mul_assoc,
      show (2 : Int) * x i = x i + x i by omega, Int.mul_add]
    omega

end R2D.A235
