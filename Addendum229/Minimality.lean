import Std

/- Exact exponents for the reduced ratios in the finite switch table.
   No logarithms or unique-factorization library are needed. -/
namespace R2D229.Minimality

def Exact (p a i : Nat) : Prop := ∃ k, a = p^i * k ∧ Nat.gcd p k = 1

theorem Exact.mul {p a b i j : Nat} (h : Exact p a i) (g : Exact p b j) :
    Exact p (a*b) (i+j) := by
  obtain ⟨k,rfl,hk⟩ := h
  obtain ⟨l,rfl,hl⟩ := g
  refine ⟨k*l, ?_, ?_⟩
  · rw [Nat.pow_add]; ac_rfl
  · have d := Nat.gcd_mul_dvd_mul_gcd p k l
    rw [hk, hl] at d
    exact Nat.eq_one_of_dvd_one d

theorem Exact.pow {p a i : Nat} (h : Exact p a i) (n : Nat) :
    Exact p (a^n) (i*n) := by
  induction n with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_succ]
    exact ih.mul h

theorem Exact.le {p a i j : Nat} (hp : 1 < p) (l : Exact p a i)
    (r : Exact p a j) : j ≤ i := by
  by_cases h : i+1 ≤ j
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨k,hk,g⟩ := l
    obtain ⟨b,hb,_⟩ := r
    rw [hd,Nat.pow_add,Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc] at hb
    have eq := Nat.mul_left_cancel (Nat.pow_pos (show 0 < p by omega)) (hk.symm.trans hb)
    have dv : p ∣ k := ⟨_,eq⟩
    rw [Nat.gcd_eq_left dv] at g
    omega
  · omega

theorem Exact.unique {p a b i j : Nat} (hp : 1 < p)
    (l : Exact p a i) (r : Exact p b j) (e : a=b) : i=j := by
  subst b
  exact Nat.le_antisymm (r.le hp l) (l.le hp r)

def split (n i : Nat) (p q : Nat) : Prop :=
  0 < q ∧ Nat.gcd p q = 1 ∧ (i+1)*(n-i+1)*q = i*(n-i)*p

theorem table2 : split 2 1 4 1 := by
  unfold split; decide

theorem size2 (a b : Nat)
    (eq : 4^a * 1^b =
      4^b * 1^a) :
    a = b := by
  have h2_1 : Exact 2 1 0 := ⟨1, by decide, by decide⟩
  have h2_4 : Exact 2 4 2 := ⟨1, by decide, by decide⟩
  have e2 := Exact.unique (p := 2) (by decide)
    (Exact.mul (h2_4.pow a) (h2_1.pow b))
    (Exact.mul (h2_4.pow b) (h2_1.pow a)) eq
  omega

theorem table3 : split 3 1 3 1 ∧
    split 3 2 3 1 := by
  unfold split; decide

theorem size3 (a b : Nat)
    (eq : 3^a * 1^b =
      3^b * 1^a) :
    a = b := by
  have h3_1 : Exact 3 1 0 := ⟨1, by decide, by decide⟩
  have h3_3 : Exact 3 3 1 := ⟨1, by decide, by decide⟩
  have e3 := Exact.unique (p := 3) (by decide)
    (Exact.mul (h3_3.pow a) (h3_1.pow b))
    (Exact.mul (h3_3.pow b) (h3_1.pow a)) eq
  omega

theorem table4 : split 4 1 8 3 ∧
    split 4 2 9 4 ∧
    split 4 3 8 3 := by
  unfold split; decide

theorem size4 (a b c d : Nat)
    (eq : (8^a * 9^b) * (3^c * 4^d) =
      (8^c * 9^d) * (3^a * 4^b)) :
    a = c ∧ b = d := by
  have h2_3 : Exact 2 3 0 := ⟨3, by decide, by decide⟩
  have h2_4 : Exact 2 4 2 := ⟨1, by decide, by decide⟩
  have h2_8 : Exact 2 8 3 := ⟨1, by decide, by decide⟩
  have h2_9 : Exact 2 9 0 := ⟨9, by decide, by decide⟩
  have e2 := Exact.unique (p := 2) (by decide)
    (Exact.mul (Exact.mul (h2_8.pow a) (h2_9.pow b)) (Exact.mul (h2_3.pow c) (h2_4.pow d)))
    (Exact.mul (Exact.mul (h2_8.pow c) (h2_9.pow d)) (Exact.mul (h2_3.pow a) (h2_4.pow b))) eq
  have h3_3 : Exact 3 3 1 := ⟨1, by decide, by decide⟩
  have h3_4 : Exact 3 4 0 := ⟨4, by decide, by decide⟩
  have h3_8 : Exact 3 8 0 := ⟨8, by decide, by decide⟩
  have h3_9 : Exact 3 9 2 := ⟨1, by decide, by decide⟩
  have e3 := Exact.unique (p := 3) (by decide)
    (Exact.mul (Exact.mul (h3_8.pow a) (h3_9.pow b)) (Exact.mul (h3_3.pow c) (h3_4.pow d)))
    (Exact.mul (Exact.mul (h3_8.pow c) (h3_9.pow d)) (Exact.mul (h3_3.pow a) (h3_4.pow b))) eq
  omega

theorem table5 : split 5 1 5 2 ∧
    split 5 2 2 1 ∧
    split 5 3 2 1 ∧
    split 5 4 5 2 := by
  unfold split; decide

theorem size5 (a b c d : Nat)
    (eq : (5^a * 2^b) * (2^c * 1^d) =
      (5^c * 2^d) * (2^a * 1^b)) :
    a = c ∧ b = d := by
  have h2_1 : Exact 2 1 0 := ⟨1, by decide, by decide⟩
  have h2_2 : Exact 2 2 1 := ⟨1, by decide, by decide⟩
  have h2_5 : Exact 2 5 0 := ⟨5, by decide, by decide⟩
  have e2 := Exact.unique (p := 2) (by decide)
    (Exact.mul (Exact.mul (h2_5.pow a) (h2_2.pow b)) (Exact.mul (h2_2.pow c) (h2_1.pow d)))
    (Exact.mul (Exact.mul (h2_5.pow c) (h2_2.pow d)) (Exact.mul (h2_2.pow a) (h2_1.pow b))) eq
  have h5_1 : Exact 5 1 0 := ⟨1, by decide, by decide⟩
  have h5_2 : Exact 5 2 0 := ⟨2, by decide, by decide⟩
  have h5_5 : Exact 5 5 1 := ⟨1, by decide, by decide⟩
  have e5 := Exact.unique (p := 5) (by decide)
    (Exact.mul (Exact.mul (h5_5.pow a) (h5_2.pow b)) (Exact.mul (h5_2.pow c) (h5_1.pow d)))
    (Exact.mul (Exact.mul (h5_5.pow c) (h5_2.pow d)) (Exact.mul (h5_2.pow a) (h5_1.pow b))) eq
  omega

theorem table6 : split 6 1 12 5 ∧
    split 6 2 15 8 ∧
    split 6 3 16 9 ∧
    split 6 4 15 8 ∧
    split 6 5 12 5 := by
  unfold split; decide

theorem size6 (a b c d e f : Nat)
    (eq : ((12^a * 15^b) * 16^c) * ((5^d * 8^e) * 9^f) =
      ((12^d * 15^e) * 16^f) * ((5^a * 8^b) * 9^c)) :
    a = d ∧ b = e ∧ c = f := by
  have h2_5 : Exact 2 5 0 := ⟨5, by decide, by decide⟩
  have h2_8 : Exact 2 8 3 := ⟨1, by decide, by decide⟩
  have h2_9 : Exact 2 9 0 := ⟨9, by decide, by decide⟩
  have h2_12 : Exact 2 12 2 := ⟨3, by decide, by decide⟩
  have h2_15 : Exact 2 15 0 := ⟨15, by decide, by decide⟩
  have h2_16 : Exact 2 16 4 := ⟨1, by decide, by decide⟩
  have e2 := Exact.unique (p := 2) (by decide)
    (Exact.mul (Exact.mul (Exact.mul (h2_12.pow a) (h2_15.pow b)) (h2_16.pow c)) (Exact.mul (Exact.mul (h2_5.pow d) (h2_8.pow e)) (h2_9.pow f)))
    (Exact.mul (Exact.mul (Exact.mul (h2_12.pow d) (h2_15.pow e)) (h2_16.pow f)) (Exact.mul (Exact.mul (h2_5.pow a) (h2_8.pow b)) (h2_9.pow c))) eq
  have h3_5 : Exact 3 5 0 := ⟨5, by decide, by decide⟩
  have h3_8 : Exact 3 8 0 := ⟨8, by decide, by decide⟩
  have h3_9 : Exact 3 9 2 := ⟨1, by decide, by decide⟩
  have h3_12 : Exact 3 12 1 := ⟨4, by decide, by decide⟩
  have h3_15 : Exact 3 15 1 := ⟨5, by decide, by decide⟩
  have h3_16 : Exact 3 16 0 := ⟨16, by decide, by decide⟩
  have e3 := Exact.unique (p := 3) (by decide)
    (Exact.mul (Exact.mul (Exact.mul (h3_12.pow a) (h3_15.pow b)) (h3_16.pow c)) (Exact.mul (Exact.mul (h3_5.pow d) (h3_8.pow e)) (h3_9.pow f)))
    (Exact.mul (Exact.mul (Exact.mul (h3_12.pow d) (h3_15.pow e)) (h3_16.pow f)) (Exact.mul (Exact.mul (h3_5.pow a) (h3_8.pow b)) (h3_9.pow c))) eq
  have h5_5 : Exact 5 5 1 := ⟨1, by decide, by decide⟩
  have h5_8 : Exact 5 8 0 := ⟨8, by decide, by decide⟩
  have h5_9 : Exact 5 9 0 := ⟨9, by decide, by decide⟩
  have h5_12 : Exact 5 12 0 := ⟨12, by decide, by decide⟩
  have h5_15 : Exact 5 15 1 := ⟨3, by decide, by decide⟩
  have h5_16 : Exact 5 16 0 := ⟨16, by decide, by decide⟩
  have e5 := Exact.unique (p := 5) (by decide)
    (Exact.mul (Exact.mul (Exact.mul (h5_12.pow a) (h5_15.pow b)) (h5_16.pow c)) (Exact.mul (Exact.mul (h5_5.pow d) (h5_8.pow e)) (h5_9.pow f)))
    (Exact.mul (Exact.mul (Exact.mul (h5_12.pow d) (h5_15.pow e)) (h5_16.pow f)) (Exact.mul (Exact.mul (h5_5.pow a) (h5_8.pow b)) (h5_9.pow c))) eq
  omega

theorem table7 : split 7 1 7 3 ∧
    split 7 2 9 5 ∧
    split 7 3 5 3 ∧
    split 7 4 5 3 ∧
    split 7 5 9 5 ∧
    split 7 6 7 3 := by
  unfold split; decide

theorem size7 (a b c d e f : Nat)
    (eq : ((7^a * 9^b) * 5^c) * ((3^d * 5^e) * 3^f) =
      ((7^d * 9^e) * 5^f) * ((3^a * 5^b) * 3^c)) :
    a = d ∧ b = e ∧ c = f := by
  have h3_3 : Exact 3 3 1 := ⟨1, by decide, by decide⟩
  have h3_5 : Exact 3 5 0 := ⟨5, by decide, by decide⟩
  have h3_7 : Exact 3 7 0 := ⟨7, by decide, by decide⟩
  have h3_9 : Exact 3 9 2 := ⟨1, by decide, by decide⟩
  have e3 := Exact.unique (p := 3) (by decide)
    (Exact.mul (Exact.mul (Exact.mul (h3_7.pow a) (h3_9.pow b)) (h3_5.pow c)) (Exact.mul (Exact.mul (h3_3.pow d) (h3_5.pow e)) (h3_3.pow f)))
    (Exact.mul (Exact.mul (Exact.mul (h3_7.pow d) (h3_9.pow e)) (h3_5.pow f)) (Exact.mul (Exact.mul (h3_3.pow a) (h3_5.pow b)) (h3_3.pow c))) eq
  have h5_3 : Exact 5 3 0 := ⟨3, by decide, by decide⟩
  have h5_5 : Exact 5 5 1 := ⟨1, by decide, by decide⟩
  have h5_7 : Exact 5 7 0 := ⟨7, by decide, by decide⟩
  have h5_9 : Exact 5 9 0 := ⟨9, by decide, by decide⟩
  have e5 := Exact.unique (p := 5) (by decide)
    (Exact.mul (Exact.mul (Exact.mul (h5_7.pow a) (h5_9.pow b)) (h5_5.pow c)) (Exact.mul (Exact.mul (h5_3.pow d) (h5_5.pow e)) (h5_3.pow f)))
    (Exact.mul (Exact.mul (Exact.mul (h5_7.pow d) (h5_9.pow e)) (h5_5.pow f)) (Exact.mul (Exact.mul (h5_3.pow a) (h5_5.pow b)) (h5_3.pow c))) eq
  have h7_3 : Exact 7 3 0 := ⟨3, by decide, by decide⟩
  have h7_5 : Exact 7 5 0 := ⟨5, by decide, by decide⟩
  have h7_7 : Exact 7 7 1 := ⟨1, by decide, by decide⟩
  have h7_9 : Exact 7 9 0 := ⟨9, by decide, by decide⟩
  have e7 := Exact.unique (p := 7) (by decide)
    (Exact.mul (Exact.mul (Exact.mul (h7_7.pow a) (h7_9.pow b)) (h7_5.pow c)) (Exact.mul (Exact.mul (h7_3.pow d) (h7_5.pow e)) (h7_3.pow f)))
    (Exact.mul (Exact.mul (Exact.mul (h7_7.pow d) (h7_9.pow e)) (h7_5.pow f)) (Exact.mul (Exact.mul (h7_3.pow a) (h7_5.pow b)) (h7_3.pow c))) eq
  omega

theorem table8 : split 8 1 16 7 ∧
    split 8 2 7 4 ∧
    split 8 3 8 5 ∧
    split 8 4 25 16 ∧
    split 8 5 8 5 ∧
    split 8 6 7 4 ∧
    split 8 7 16 7 := by
  unfold split; decide

theorem size8 (a b c d e f g h : Nat)
    (eq : (((16^a * 7^b) * 8^c) * 25^d) * (((7^e * 4^f) * 5^g) * 16^h) =
      (((16^e * 7^f) * 8^g) * 25^h) * (((7^a * 4^b) * 5^c) * 16^d)) :
    a + f = b + e ∧ c + 2*a = g + 2*e ∧ d + a = h + e := by
  have h2_4 : Exact 2 4 2 := ⟨1, by decide, by decide⟩
  have h2_5 : Exact 2 5 0 := ⟨5, by decide, by decide⟩
  have h2_7 : Exact 2 7 0 := ⟨7, by decide, by decide⟩
  have h2_8 : Exact 2 8 3 := ⟨1, by decide, by decide⟩
  have h2_16 : Exact 2 16 4 := ⟨1, by decide, by decide⟩
  have h2_25 : Exact 2 25 0 := ⟨25, by decide, by decide⟩
  have e2 := Exact.unique (p := 2) (by decide)
    (Exact.mul (Exact.mul (Exact.mul (Exact.mul (h2_16.pow a) (h2_7.pow b)) (h2_8.pow c)) (h2_25.pow d)) (Exact.mul (Exact.mul (Exact.mul (h2_7.pow e) (h2_4.pow f)) (h2_5.pow g)) (h2_16.pow h)))
    (Exact.mul (Exact.mul (Exact.mul (Exact.mul (h2_16.pow e) (h2_7.pow f)) (h2_8.pow g)) (h2_25.pow h)) (Exact.mul (Exact.mul (Exact.mul (h2_7.pow a) (h2_4.pow b)) (h2_5.pow c)) (h2_16.pow d))) eq
  have h5_4 : Exact 5 4 0 := ⟨4, by decide, by decide⟩
  have h5_5 : Exact 5 5 1 := ⟨1, by decide, by decide⟩
  have h5_7 : Exact 5 7 0 := ⟨7, by decide, by decide⟩
  have h5_8 : Exact 5 8 0 := ⟨8, by decide, by decide⟩
  have h5_16 : Exact 5 16 0 := ⟨16, by decide, by decide⟩
  have h5_25 : Exact 5 25 2 := ⟨1, by decide, by decide⟩
  have e5 := Exact.unique (p := 5) (by decide)
    (Exact.mul (Exact.mul (Exact.mul (Exact.mul (h5_16.pow a) (h5_7.pow b)) (h5_8.pow c)) (h5_25.pow d)) (Exact.mul (Exact.mul (Exact.mul (h5_7.pow e) (h5_4.pow f)) (h5_5.pow g)) (h5_16.pow h)))
    (Exact.mul (Exact.mul (Exact.mul (Exact.mul (h5_16.pow e) (h5_7.pow f)) (h5_8.pow g)) (h5_25.pow h)) (Exact.mul (Exact.mul (Exact.mul (h5_7.pow a) (h5_4.pow b)) (h5_5.pow c)) (h5_16.pow d))) eq
  have h7_4 : Exact 7 4 0 := ⟨4, by decide, by decide⟩
  have h7_5 : Exact 7 5 0 := ⟨5, by decide, by decide⟩
  have h7_7 : Exact 7 7 1 := ⟨1, by decide, by decide⟩
  have h7_8 : Exact 7 8 0 := ⟨8, by decide, by decide⟩
  have h7_16 : Exact 7 16 0 := ⟨16, by decide, by decide⟩
  have h7_25 : Exact 7 25 0 := ⟨25, by decide, by decide⟩
  have e7 := Exact.unique (p := 7) (by decide)
    (Exact.mul (Exact.mul (Exact.mul (Exact.mul (h7_16.pow a) (h7_7.pow b)) (h7_8.pow c)) (h7_25.pow d)) (Exact.mul (Exact.mul (Exact.mul (h7_7.pow e) (h7_4.pow f)) (h7_5.pow g)) (h7_16.pow h)))
    (Exact.mul (Exact.mul (Exact.mul (Exact.mul (h7_16.pow e) (h7_7.pow f)) (h7_8.pow g)) (h7_25.pow h)) (Exact.mul (Exact.mul (Exact.mul (h7_7.pow a) (h7_4.pow b)) (h7_5.pow c)) (h7_16.pow d))) eq
  omega

theorem lengths (a b c d m : Nat)
    (eq : (((16^a * 7^b) * 8^c) * 25^d) * (((7^m * 4^m) * 5^0) * 16^0) =
      (((16^m * 7^m) * 8^0) * 25^0) * (((7^a * 4^b) * 5^c) * 16^d)) :
    ∃ j ≤ m, a+j=m ∧ b+j=m ∧ c=2*j ∧ d=j ∧ a+b+c+d=2*m+j := by
  obtain ⟨_,_,_⟩ := size8 a b c d m m 0 0 eq
  exact ⟨d, by omega, by omega, by omega, by omega, rfl, by omega⟩

end R2D229.Minimality
