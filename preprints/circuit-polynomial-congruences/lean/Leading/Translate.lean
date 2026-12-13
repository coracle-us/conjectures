import Leading.High
/-! Polynomial computations under reversal, without inverting the variable. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Leading
open Finset
open Polynomial AlonTarsiOrders
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R] {φ : ℤ[X] →+* R} {n i : ℕ}

lemma reflect_pow {f : ℤ[X]} (hf : f.natDegree ≤ n) (i : ℕ) :
    reflect (i*n) (f^i) = (reflect n f)^i := by
  induction i with
  | zero => simp [reflect_one]
  | succ i ih =>
    rw [pow_succ,Nat.succ_mul,reflect_mul _ _ ((natDegree_pow_le).trans
      (Nat.mul_le_mul_left i hf)) hf,ih,pow_succ]

lemma shift_bound (f : ℤ[X]) (c : ℕ) :
    (f.comp (X+(c:ℤ[X]))).natDegree ≤ f.natDegree :=
  natDegree_comp_le.trans (by rw [← C_eq_natCast,natDegree_X_add_C,mul_one])

lemma reflect_shift (c : ℕ) (hi : i ≤ n) :
    reflect n ((X+(c:ℤ[X]))^i) = X^(n-i)*(1+(c:ℤ[X])*X)^i := by
  have hl : (X+(c:ℤ[X])).natDegree ≤ 1 := by rw [← C_eq_natCast,natDegree_X_add_C]
  have he : reflect 1 (X+(c:ℤ[X])) = 1+(c:ℤ[X])*X := by
    rw [reflect_add,reflect_one_X,← C_eq_natCast,reflect_C,pow_one]
  calc
    _ = reflect ((n-i)+i*1) (1*(X+(c:ℤ[X]))^i) := by rw [mul_one,Nat.sub_add_cancel hi,one_mul]
    _ = _ := by
      rw [reflect_mul _ _ (by simp : (1:ℤ[X]).natDegree ≤ n-i)
        (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hl)),reflect_one,reflect_pow hl,he]

lemma D_degree (p : ℕ) [Fact p.Prime] : (X^p-X:ℤ[X]).natDegree ≤ p := by
  apply (natDegree_sub_le ..).trans
  rw [natDegree_X_pow,natDegree_X]
  exact max_le le_rfl (Fact.out (p:=Nat.Prime p)).pos

lemma D_rev (p : ℕ) [Fact p.Prime] : reflect p (X^p-X:ℤ[X]) = 1-X^(p-1) := by
  rw [reflect_sub,reflect_monomial,revAt_le le_rfl,Nat.sub_self,pow_zero]
  conv_lhs => rhs;rw [← pow_one (X:ℤ[X]),reflect_monomial,revAt_le (Fact.out (p:=Nat.Prime p)).pos]

lemma triangle (n m : ℕ) : (n+m).choose 2 = n.choose 2 + m.choose 2 + n*m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc,Nat.choose_succ_succ (n+m) 1,Nat.choose_succ_succ m 1,
      Nat.choose_one_right,Nat.choose_one_right,ih]
    ring

lemma prime_eval (hc : (p:R) = 0) {f g : ℤ[X]} (he : Connected.red p f = Connected.red p g)
    (n : ℕ) : φ (reflect n f) = φ (reflect n g) := by
  have eq : Connected.red p (reflect n f) = Connected.red p (reflect n g) := by
    have hh := congrArg (reflect n) he
    change reflect n (f.map (Int.castRingHom (ZMod p))) = reflect n (g.map (Int.castRingHom (ZMod p))) at hh
    rw [reflect_map,reflect_map] at hh
    exact hh
  have hd := (Connected.red_prime p (reflect n f - reflect n g)).mp (by
    rw [_root_.map_sub,eq,sub_self])
  have hh := _root_.map_dvd φ hd
  rwa [_root_.map_natCast,hc,zero_dvd_iff,_root_.map_sub,sub_eq_zero] at hh

omit hp in
lemma prime_translate {f g : ℤ[X]} (he : Connected.red p f = Connected.red p g) (c : ℕ) :
    Connected.red p (f.comp (X+(c:ℤ[X]))) = Connected.red p (g.comp (X+(c:ℤ[X]))) := by
  change Polynomial.map _ _ = Polynomial.map _ _
  rw [Polynomial.map_comp,Polynomial.map_comp]
  exact congrArg (fun h => h.comp ((X+(c:ℤ[X])).map (Int.castRingHom (ZMod p)))) he

lemma lucas_base (p : ℕ) [Fact p.Prime] (m : ℕ) :
    Connected.red p (circuitPolyStar (p+m)) = Connected.red p
      ((circuitPolyStar p).comp (X+(m:ℤ[X])) * circuitPolyStar m * (X^p-X)^m) := by
  have he := Terraces.lucas p m
  unfold Terraces.modJ at he
  rw [C_eq_natCast] at he
  change Polynomial.map _ _ = Polynomial.map _ _
  rw [he,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_comp,
    Polynomial.map_add,Polynomial.map_X,Polynomial.map_natCast,Polynomial.map_pow,
    Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X]

lemma P_shift (hc : (p:R) = 0) (m : ℕ) :
    φ (P (p+m)) = φ (reflect (p.choose 2) ((circuitPolyStar p).comp (X+(m:ℤ[X])))) *
      φ (P m) * (1-φ X^(p-1))^m := by
  have ht := (shift_bound _ m).trans (bounded p)
  have hf := natDegree_mul_le.trans (Nat.add_le_add ht (bounded m))
  rw [P,prime_eval hc (lucas_base p m),triangle,Nat.mul_comm p m,reflect_mul _ _ hf
      (natDegree_pow_le.trans (Nat.mul_le_mul_left m (D_degree p))),
      reflect_mul _ _ ht (bounded m),reflect_pow (D_degree p),D_rev,P]
  simp

end Leading
