import Std

/-!
R²D Addendum 247 · Josh E. Baker

Two readings of a common domain. Only attained outputs enter the comparison.
The fourth-root model below works with exponents modulo four. The identification
of an arithmetic Frobenius with a power action is a separate arithmetic input.
-/

namespace R2D247.TwoReadings

variable {Ω α β : Type}

/-- The values actually realized by a reading. -/
abbrev Attained (A : Ω → α) := {a : α // ∃ x, A x = a}

def report (A : Ω → α) (x : Ω) : Attained A := ⟨A x, x, rfl⟩

theorem report_eq_iff {A : Ω → α} {x y : Ω} :
    report A x = report A y ↔ A x = A y :=
  ⟨fun h => congrArg Subtype.val h, fun e => Subtype.ext e⟩

theorem report_onto {A : Ω → α} (a : Attained A) : ∃ x, report A x = a := by
  obtain ⟨x, hx⟩ := a.property
  exact ⟨x, Subtype.ext hx⟩

def SameFibres (A : Ω → α) (B : Ω → β) : Prop :=
  ∀ x y, A x = A y ↔ B x = B y

theorem sameFibres_symm {A : Ω → α} {B : Ω → β} (h : SameFibres A B) :
    SameFibres B A :=
  fun x y => (h x y).symm

/-- Choose one realization. Equality of fibres removes any dependence on this choice. -/
noncomputable def translate {A : Ω → α} {B : Ω → β}
    (_h : SameFibres A B) (a : Attained A) : Attained B :=
  report B (Classical.choose a.property)

theorem translate_report {A : Ω → α} {B : Ω → β} (h : SameFibres A B) (x : Ω) :
    translate h (report A x) = report B x := by
  apply report_eq_iff.mpr
  exact (h _ x).mp (Classical.choose_spec (report A x).property)

theorem translate_unique {A : Ω → α} {B : Ω → β} (h : SameFibres A B)
    (f : Attained A → Attained B) (hf : ∀ x, f (report A x) = report B x) :
    f = translate h := by
  funext a
  obtain ⟨x, rfl⟩ := report_onto a
  rw [hf, translate_report]

theorem translate_back {A : Ω → α} {B : Ω → β} (h : SameFibres A B)
    (a : Attained A) : translate (sameFibres_symm h) (translate h a) = a := by
  obtain ⟨x, rfl⟩ := report_onto a
  rw [translate_report, translate_report]

/-- Both matching maps commute with reporting. The matching is invertible. -/
theorem sameFibres_iff {A : Ω → α} {B : Ω → β} :
    SameFibres A B ↔
      ∃ (f : Attained A → Attained B) (g : Attained B → Attained A),
        (∀ x, f (report A x) = report B x) ∧
        (∀ a, g (f a) = a) ∧ (∀ b, f (g b) = b) := by
  constructor
  · intro h
    exact ⟨translate h, translate (sameFibres_symm h), translate_report h,
      translate_back h, translate_back (sameFibres_symm h)⟩
  · rintro ⟨f, g, hf, hgf, _⟩ x y
    have aux : report A x = report A y ↔ report B x = report B y := by
      rw [← hf, ← hf]
      exact ⟨congrArg f, fun e => by simpa only [hgf] using congrArg g e⟩
    simpa only [report_eq_iff] using aux

/-- The replacement must respect equality of reports if it is to act on them. -/
def Compatible (A : Ω → α) (T : Ω → Ω) : Prop :=
  ∀ x y, A x = A y → A (T x) = A (T y)

theorem compatibility_transfer {A : Ω → α} {B : Ω → β} {T : Ω → Ω}
    (h : SameFibres A B) (hA : Compatible A T) : Compatible B T :=
  fun x y he => (h _ _).mp (hA x y ((h x y).mpr he))

noncomputable def descend {A : Ω → α} {T : Ω → Ω} (_h : Compatible A T)
    (a : Attained A) : Attained A :=
  report A (T (Classical.choose a.property))

theorem descend_report {A : Ω → α} {T : Ω → Ω} (h : Compatible A T) (x : Ω) :
    descend h (report A x) = report A (T x) := by
  apply report_eq_iff.mpr
  exact h _ x (Classical.choose_spec (report A x).property)

theorem intertwine {A : Ω → α} {B : Ω → β} {T : Ω → Ω}
    (h : SameFibres A B) (hA : Compatible A T) (a : Attained A) :
    translate h (descend hA a) =
      descend (compatibility_transfer h hA) (translate h a) := by
  obtain ⟨x, rfl⟩ := report_onto a
  rw [descend_report, translate_report, translate_report, descend_report]

/-! A conditional cyclotomic calculation for arbitrary positive exponents.
The source supplies a primitive root, the action law, and the exponent rule.
The number-theoretic hypotheses do not follow from equality of fibres. -/

structure Powers (Γ α : Type) [Mul Γ] (M : Nat) where
  root : Nat → α
  act : Γ → α → α
  exponent : Γ → Nat
  positive : ∀ g, 0 < exponent g
  distinguish : ∀ i j, root i = root j → i % M = j % M
  compose : ∀ g h x, act (g * h) x = act g (act h x)
  action : ∀ g i, act g (root i) = root (exponent g * i)

variable {Γ : Type} [Mul Γ] {M : Nat}

theorem Powers.generator (P : Powers Γ α M) (g : Γ) :
    P.act g (P.root 1) = P.root (P.exponent g) := by
  rw [P.action, Nat.mul_one]

theorem Powers.product (P : Powers Γ α M) (g h : Γ) :
    P.exponent (g * h) % M = (P.exponent g * P.exponent h) % M := by
  apply P.distinguish
  rw [← P.generator (g * h), P.compose, P.generator h, P.action]

/-- A character on the exponents pulls back to the action. The prime-by-prime
matching is conditional on how Frobenius acts on the chosen generator. -/
theorem cyclotomic_match [Mul β] (P : Powers Γ α M) (χ : Nat → β)
    (residue : ∀ i j, 0 < i → 0 < j → i % M = j % M → χ i = χ j)
    (multiplicative : ∀ i j, 0 < i → 0 < j → χ (i * j) = χ i * χ j) :
    ∃ ρ : Γ → β, (∀ g h, ρ (g * h) = ρ g * ρ h) ∧
      (∀ g p, 0 < p → P.act g (P.root 1) = P.root p → ρ g = χ p) := by
  refine ⟨fun g => χ (P.exponent g), ?_, ?_⟩
  · intro g h
    exact (residue _ _ (P.positive _) (Nat.mul_pos (P.positive g) (P.positive h))
      (P.product g h)).trans (multiplicative _ _ (P.positive g) (P.positive h))
  · intro g p hp hg
    rw [P.generator] at hg
    exact residue _ _ (P.positive g) hp (P.distinguish _ _ hg)

namespace Four

/-- Index the four formal powers 1, i, −1, −i by their respective exponents. -/
def power (n : Nat) : Fin 4 := ⟨n % 4, Nat.mod_lt _ (by decide)⟩

def act (n : Nat) (z : Fin 4) : Fin 4 := power (n * z.val)

def readSign (z : Fin 4) : Int :=
  if z.val = 1 then 1 else if z.val = 3 then -1 else 0

def chi (n : Nat) : Int := readSign (power n)

theorem act_generator (n : Nat) : act n (power 1) = power n := by
  change power (n * 1) = power n
  rw [Nat.mul_one]

theorem act_power (m n : Nat) : act m (power n) = power (m * n) := by
  apply Fin.ext
  change m * (n % 4) % 4 = m * n % 4
  rw [Nat.mul_mod m (n % 4), Nat.mod_mod, ← Nat.mul_mod]

theorem act_compose (m n : Nat) (z : Fin 4) : act m (act n z) = act (m * n) z := by
  change act m (power (n * z.val)) = power (m * n * z.val)
  rw [act_power, Nat.mul_assoc]

theorem chi_mul (m n : Nat) : chi (m * n) = chi m * chi n := by
  have table : ∀ i j : Fin 4,
      readSign (power (i.val * j.val)) = readSign i * readSign j := by decide
  have aux : power (m * n) = power ((power m).val * (power n).val) :=
    Fin.ext (Nat.mul_mod m n 4)
  unfold chi
  rw [aux, table]

theorem odd_sign {n : Nat} (hn : n % 2 = 1) :
    (n % 4 = 1 ∧ chi n = 1) ∨ (n % 4 = 3 ∧ chi n = -1) := by
  have alternatives : n % 4 = 1 ∨ n % 4 = 3 := by omega
  unfold chi readSign power
  rcases alternatives with h | h
  · exact Or.inl ⟨h, by simp [h]⟩
  · exact Or.inr ⟨h, by simp [h]⟩

theorem chi_zero_iff (n : Nat) : chi n = 0 ↔ Nat.gcd n 2 ≠ 1 := by
  rw [Nat.gcd_comm, Nat.gcd_rec 2 n]
  rcases show n % 2 = 0 ∨ n % 2 = 1 by omega with h | h
  · have e : n % 4 = 0 ∨ n % 4 = 2 := by omega
    rcases e with e | e <;> simp [chi, readSign, power, e, h]
  · rcases odd_sign h with ⟨_, e⟩ | ⟨_, e⟩ <;> simp [h, e]

abbrev OddIndex := {n : Nat // n % 2 = 1}

theorem odd_sameFibres :
    SameFibres (fun n : OddIndex => act n.val (power 1)) (fun n => chi n.val) := by
  rintro ⟨m, hm⟩ ⟨n, hn⟩
  change act m (power 1) = act n (power 1) ↔ chi m = chi n
  rw [act_generator, act_generator]
  constructor
  · exact congrArg readSign
  · intro he
    apply Fin.ext
    change m % 4 = n % 4
    rcases odd_sign hm with h | h <;> rcases odd_sign hn with k | k <;> omega

/-- At even inputs the scalar output is zero in two different residue classes.
The immediately following output resolves that ambiguity. -/
theorem pair_determines_residue (m n : Nat) (h : chi m = chi n)
    (h' : chi (m+1) = chi (n+1)) : m % 4 = n % 4 := by
  have table : ∀ i j : Fin 4, readSign i = readSign j →
      readSign (power (i.val + 1)) = readSign (power (j.val + 1)) → i = j := by decide
  have step (k : Nat) : power ((power k).val + 1) = power (k + 1) :=
    Fin.ext (Nat.add_mod k 1 4).symm
  have e := table (power m) (power n) h
  rw [step, step] at e
  exact congrArg Fin.val (e h')

theorem profiles_iff (m n : Nat) :
    (∀ t, chi (m + t) = chi (n + t)) ↔ m % 4 = n % 4 := by
  constructor
  · intro h
    exact pair_determines_residue m n (h 0) (h 1)
  · intro he t
    apply congrArg readSign
    apply Fin.ext
    change (m + t) % 4 = (n + t) % 4
    rw [Nat.add_mod, Nat.add_mod n, he]

end Four

end R2D247.TwoReadings
