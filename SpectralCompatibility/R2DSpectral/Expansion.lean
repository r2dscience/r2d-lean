import R2DSpectral.Grammar

/-!
# From homogeneous certificates to reference products and tagged sums

A term is a full-site index of positive size times a list of reference
labels. A list of terms represents a tagged sum in which repeated terms
retain separate tags. The expansion is simultaneous for all assignments
in any commutative semiring, including classes under mutual restriction
when products and tagged sums give that semiring.
-/

namespace R2DSpectral.Grammar

open R2DSpectral.Joint

variable {T L : Type*} {R : Type*} [CommSemiring R]

/-- Interpret the expression on objects. Neither a price nor an order is needed. -/
def interpret {I : Type*} [Fintype I] (e : Expr I) (z : I → R) : R :=
  match e with
  | .lit k => k
  | .var i => z i
  | .mul p q => interpret p z * interpret q z
  | .pow p k => interpret p z ^ k
  | .add p q => interpret p z + interpret q z
  | .total f => ∑ i, interpret (f i) z

/-- The numerical evaluator is the special case over the reals. -/
theorem interpret_real {I : Type*} [Fintype I] (e : Expr I) (z : I → ℝ) :
    interpret e z = e.eval z := by
  induction e with
  | lit k => rfl
  | var i => rfl
  | mul _ _ ih jh => rw [interpret, Expr.eval, ih, jh]
  | pow _ k ih => rw [interpret, Expr.eval, ih]
  | add _ _ ih jh => rw [interpret, Expr.eval, ih, jh]
  | total _ ih =>
    rw [interpret, Expr.eval]
    exact Finset.sum_congr rfl fun i _ => ih i

/-- One product of references, including a full-site index of the given size. -/
structure Word (L : Type*) where
  size : ℕ
  pos : 0 < size
  labels : List L

/-- A product may repeat any reference label. The empty list gives the unit. -/
def Word.read (w : Word L) (r : L → R) : R :=
  w.size * (w.labels.map r).prod

/-- Retain a separate tag for each entry of the list, including duplicates. -/
def tagged (ws : List (Word L)) (r : L → R) : R :=
  (ws.map (fun w => w.read r)).sum

private def join (a b : Word L) : Word L :=
  ⟨a.size * b.size, Nat.mul_pos a.pos b.pos, a.labels ++ b.labels⟩

private def cross (as bs : List (Word L)) : List (Word L) :=
  as.flatMap fun a => bs.map (join a)

private def repeatWords (ws : List (Word L)) : ℕ → List (Word L)
  | 0 => [⟨1, by decide, []⟩]
  | k+1 => cross (repeatWords ws k) ws

private theorem join_read (a b : Word L) (r : L → R) :
    (join a b).read r = a.read r * b.read r := by
  simp only [Word.read, join, Nat.cast_mul, List.map_append, List.prod_append]
  exact mul_mul_mul_comm _ _ _ _

private theorem tagged_append (as bs : List (Word L)) (r : L → R) :
    tagged (as ++ bs) r = tagged as r + tagged bs r := by
  simp only [tagged, List.map_append, List.sum_append]

private theorem tagged_join (a : Word L) (bs : List (Word L)) (r : L → R) :
    tagged (bs.map (join a)) r = a.read r * tagged bs r := by
  induction bs with
  | nil => simp [tagged]
  | cons b bs ih =>
    simp only [tagged, List.map_cons, List.sum_cons, join_read, mul_add] at ih ⊢
    rw [ih]

private theorem tagged_cross (as bs : List (Word L)) (r : L → R) :
    tagged (cross as bs) r = tagged as r * tagged bs r := by
  induction as with
  | nil => simp [cross, tagged]
  | cons a as ih =>
    change tagged (bs.map (join a) ++ cross as bs) r =
      (a.read r + tagged as r) * tagged bs r
    rw [tagged_append, tagged_join, ih, add_mul]

private theorem tagged_power (ws : List (Word L)) (k : ℕ) (r : L → R) :
    tagged (repeatWords ws k) r = tagged ws r ^ k := by
  induction k with
  | zero => simp [repeatWords, tagged, Word.read]
  | succ k ih => rw [repeatWords, tagged_cross, ih, pow_succ]

private theorem cross_length (as bs : List (Word L)) :
    (cross as bs).length = as.length * bs.length := by
  induction as with
  | nil => simp [cross]
  | cons a as ih =>
    change (bs.map (join a) ++ cross as bs).length = (as.length + 1) * bs.length
    rw [List.length_append, List.length_map, ih, add_mul, one_mul, Nat.add_comm]

private theorem power_length (ws : List (Word L)) (k : ℕ) :
    (repeatWords ws k).length = ws.length ^ k := by
  induction k with
  | zero => simp [repeatWords]
  | succ k ih => rw [repeatWords, cross_length, ih, pow_succ]

universe w
variable [Fintype T] [Fintype L]
variable {t : T} {b : Bool} {n : ℕ} {e : Expr (T ⊕ L)}

/-- A single list of references works in every commutative semiring.
The product-only flag guarantees that the expansion has exactly one term. -/
theorem Form.expand (he : Form t b n e) :
    ∃ ws : List (Word L), 0 < ws.length ∧ (b = false → ws.length = 1) ∧
      ∀ {S : Type w} [CommSemiring S] (z : T ⊕ L → S),
        interpret e z = z (.inl t) ^ n * tagged ws (fun l => z (.inr l)) := by
  induction he with
  | @lit allow k hk =>
    refine ⟨[⟨k,hk,[]⟩], by simp, fun _ => rfl, ?_⟩
    intro S _ z
    simp [interpret, tagged, Word.read]
  | lab l =>
    refine ⟨[⟨1,by decide,[l]⟩], by simp, fun _ => rfl, ?_⟩
    intro S _ z
    simp [interpret, tagged, Word.read]
  | target =>
    refine ⟨[⟨1,by decide,[]⟩], by simp, fun _ => rfl, ?_⟩
    intro S _ z
    simp [interpret, tagged, Word.read]
  | mul _ _ ih jh =>
    obtain ⟨as,ha,ha',ea⟩ := ih
    obtain ⟨bs,hb,hb',eb⟩ := jh
    refine ⟨cross as bs, ?_, ?_, ?_⟩
    · rw [cross_length]
      exact Nat.mul_pos ha hb
    · intro h
      rw [cross_length, ha' h, hb' h, one_mul]
    · intro S _ z
      rw [interpret, ea z, eb z, tagged_cross, pow_add, mul_mul_mul_comm]
  | pow _ k ih =>
    obtain ⟨ws,h,h',ev⟩ := ih
    refine ⟨repeatWords ws k, ?_, ?_, ?_⟩
    · rw [power_length]
      exact pow_pos h k
    · intro hh
      rw [power_length, h' hh, one_pow]
    · intro S _ z
      rw [interpret, ev z, tagged_power, mul_pow, pow_mul]
  | add _ _ ih jh =>
    obtain ⟨as,ha,_,ea⟩ := ih
    obtain ⟨bs,hb,_,eb⟩ := jh
    have hlen : 0 < (as ++ bs).length := by
      rw [List.length_append]
      exact Nat.add_pos_left ha _
    refine ⟨as ++ bs, hlen, by simp, ?_⟩
    intro S _ z
    rw [interpret, ea z, eb z, tagged_append, mul_add]

/-- The output side is a power of the target times one reference product. -/
theorem Form.product (he : Form t false n e) (z : T ⊕ L → R) :
    ∃ w : Word L, interpret e z = z (.inl t) ^ n * w.read (fun l => z (.inr l)) := by
  obtain ⟨ws,_,hs,ev⟩ := he.expand
  obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp (hs rfl)
  refine ⟨w, ?_⟩
  simpa only [hw, tagged, List.map_singleton, List.sum_singleton] using ev z

/-- The input side factors out one common target power across all alternatives. -/
theorem Form.tagged_sum (he : Form t true n e) (z : T ⊕ L → R) :
    ∃ ws : List (Word L), ws ≠ [] ∧
      interpret e z = z (.inl t) ^ n * tagged ws (fun l => z (.inr l)) := by
  obtain ⟨ws,hs,_,ev⟩ := he.expand
  exact ⟨ws, List.ne_nil_of_length_pos hs, ev z⟩

end R2DSpectral.Grammar
