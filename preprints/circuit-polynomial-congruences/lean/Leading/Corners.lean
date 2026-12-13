import Leading.ThirdDigit
/-! Return from reversed polynomials to descending coefficients in ℤ[T]. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Leading
open Finset
open Polynomial AlonTarsiOrders
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R] {φ : ℤ[X] →+* R} {n i : ℕ}
variable {m u v r q k : ℕ}

def E (p m u v : ℕ) : ℤ[X] :=
  circuitPolyStar (m+p*(u+v))*circuitPolyStar m -
    (X^p-X)^(p*u*v) * (circuitPolyStar (m+p*u)*circuitPolyStar (m+p*v))

def N (p m u v : ℕ) := (m+p*(u+v)).choose 2 + m.choose 2
def depth (p : ℕ) := if p=3 then 3 else p-1
def scale (p : ℕ) := if p=3 then 1 else 3

lemma max_degree (p m u v : ℕ) : N p m u v =
    (p*u*v)*p + ((m+p*u).choose 2+(m+p*v).choose 2) := by
  rw [N,Nat.mul_add,← Nat.add_assoc,triangle (m+p*u) (p*v),triangle m (p*v)]
  ring

lemma depth_le (hu : 0 < u) (hv : 0 < v) (m : ℕ) : depth p ≤ N p m u v := by
  have ht := hp.out.pos
  have hh : 1 ≤ p*u*v := Nat.mul_pos (Nat.mul_pos ht hu) hv
  rw [max_degree]
  have := Nat.mul_le_mul_right p hh
  unfold depth
  split <;> omega

lemma E_degree (p m u v : ℕ) [Fact p.Prime] : (E p m u v).natDegree ≤ N p m u v := by
  apply (natDegree_sub_le ..).trans
  apply max_le
  · exact natDegree_mul_le.trans (Nat.add_le_add (bounded _) (bounded _))
  · rw [max_degree]
    exact natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (D_degree p)))
      (natDegree_mul_le.trans (Nat.add_le_add (bounded _) (bounded _))))

lemma transform (p m u v : ℕ) [Fact p.Prime] (φ : ℤ[X] →+* R) :
    φ (reflect (N p m u v) (E p m u v)) = reversed (φ ∘ P) (φ X) p m u v := by
  rw [E,reflect_sub,_root_.map_sub]
  congr 1
  · rw [N,reflect_mul _ _ (bounded _) (bounded _),_root_.map_mul];rfl
  · rw [max_degree,reflect_mul _ _ (natDegree_pow_le.trans
      (Nat.mul_le_mul_left _ (D_degree p)))
      (natDegree_mul_le.trans (Nat.add_le_add (bounded _) (bounded _))),
      reflect_mul _ _ (bounded _) (bounded _),reflect_pow (D_degree p),D_rev]
    simp [P]

def cut (q r : ℕ) : Ideal ℤ[X] :=
  Ideal.span {(q:ℤ[X])} ⊔ Ideal.span {X^r}

abbrev ringAt (q r : ℕ) := ℤ[X] ⧸ cut q r
abbrev truncateAt (q r : ℕ) : ℤ[X] →+* ringAt q r := Ideal.Quotient.mk _

lemma cut_q (q r : ℕ) : (q:ringAt q r) = 0 := by
  apply (_root_.map_natCast (truncateAt q r) q).symm.trans
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr dvd_rfl))

lemma cut_X (q r : ℕ) : truncateAt q r X ^ r = 0 := by
  rw [← _root_.map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr dvd_rfl))

lemma read_cut {f : ℤ[X]} (he : truncateAt q r f = 0) (hi : i < r) : (q:ℤ) ∣ f.coeff i := by
  have hm := Ideal.Quotient.eq_zero_iff_mem.mp he
  obtain ⟨g,hg,j,hj,rfl⟩ := Submodule.mem_sup.mp hm
  have hg' := Ideal.mem_span_singleton.mp hg
  rw [← C_eq_natCast,C_dvd_iff_dvd_coeff] at hg'
  have hj' := X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp hj)
  rw [coeff_add,hj' i hi,add_zero]
  exact hg' i

omit hp in
lemma cut_data (h : p^k ∣ p*u*v) (r : ℕ) :
    let T := ringAt (p^(k+1)) r
    IsNilpotent (p:T) ∧ (p:T)*(p*u*v)=0 := by
  have hh := cut_q (p^(k+1)) r
  have ht := Nat.cast_dvd_cast (α:=ringAt (p^(k+1)) r)
    (show p^(k+1) ∣ p*(p*u*v) by rw [pow_succ'];exact mul_dvd_mul_left _ h)
  rw [hh,zero_dvd_iff,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at ht
  exact ⟨⟨k+1,by rwa [Nat.cast_pow] at hh⟩,ht⟩

theorem first_image (h : p^k ∣ p*u*v) (m : ℕ) :
    truncateAt (p^(k+1)) (depth p+1) (reflect (N p m u v) (E p m u v) +
      C (↑(scale p*(p*u*v)):ℤ) * X^(depth p)) = 0 := by
  obtain ⟨hn,hq⟩ := cut_data h (depth p+1)
  rw [_root_.map_add,transform,C_eq_natCast,_root_.map_mul,_root_.map_natCast,
    _root_.map_pow,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  by_cases he : p=3
  · subst p
    rw [show depth 3+1=4 by decide] at hn hq ⊢
    rw [show depth 3 = 3 by decide,show scale 3 = 1 by decide,Nat.cast_one,one_mul,Nat.cast_ofNat]
    rw [Nat.cast_ofNat] at hn hq
    rw [main_three hn (cut_X _ 4) hq]
    ring
  · have hw : depth p + 1=p := by rw [depth,ite_eq_right he,Nat.sub_add_cancel hp.out.pos]
    rw [hw] at hn hq ⊢
    rw [main_step hn (cut_X _ p) hq,depth,scale,ite_eq_right he,ite_eq_right he,Nat.cast_ofNat]
    ring

theorem first_coeff (hu : 0 < u) (hv : 0 < v) (h : p^k ∣ p*u*v) (m : ℕ) (hi : i ≤ depth p) :
    (p:ℤ)^(k+1) ∣ (E p m u v).coeff (N p m u v-i) +
      (if i=depth p then (↑(scale p*(p*u*v)):ℤ) else 0) := by
  have hh := read_cut (first_image h m) (Nat.lt_succ_of_le hi)
  rwa [coeff_add,coeff_reflect,revAt_le (hi.trans (depth_le hu hv m)),
    coeff_C_mul_X_pow,Nat.cast_pow] at hh

end Leading
