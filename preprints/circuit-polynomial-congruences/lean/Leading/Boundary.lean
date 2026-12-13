import Leading.Binom
/-! The two surviving factors of the rectangle, conditional only on a first-digit input. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Leading
open Finset
open Ring (inverse)
open Cumulants (mDiff mDiff_unit)
variable {R : Type} [CommRing R] {x a b : R} {F : ℕ → R}
variable {m n i k r u v p : ℕ}

variable [hp : Fact p.Prime] {j : ℕ}

lemma exterior (h₀ : (p:R)*(p*u*v) = 0) :
    (stepPower (p*u) (p*v) (p-1) 0 : R) = p*u*v := by
  obtain ⟨z,hz⟩ := long (R:=R) (p:=p) u
  rw [stepPower,Nat.sub_add_cancel hp.out.pos,Nat.choose_one_right,Nat.cast_mul,
    eq_add_of_sub_eq hz,Nat.cast_mul]
  linear_combination z*h₀

lemma interior (hn : IsNilpotent (p:R)) (h₀ : (p:R)*(p*u*v) = 0)
    (hi : i+1 < p) (hj : j+1 < p) :
    (stepPower (p*u) (p*v) i j : R) = 0 := by
  have he := mul_dvd_mul (short hn (p*u) hi) (short hn (p*v) hj)
  rw [show ((↑(p*u):R)*↑(p*v))=p*(p*u*v) by push_cast;ring,h₀,
    zero_dvd_iff] at he
  rwa [stepPower,Nat.cast_mul]

lemma square_top (hx : x^p = 0) : (x^(p-1))^2 = 0 := by
  have := hp.out.two_le
  rw [← pow_mul]
  exact pow_eq_zero_of_le (by omega) hx

lemma boundary_term (h : Profile x F) (hn : IsNilpotent (p:R)) (hx : x^p = 0)
    (h₀ : (p:R)*(p*u*v) = 0)
    (hs : (p:R) ∣ H F (p+1) 0 - 1 + 2*x^(p-1)) (m i j : ℕ) :
    H F (i+j+2) m ^ stepPower (p*u) (p*v) i j =
    (if i=p-1 ∧ j=0 then 1 - 2*(p*u*v:R)*x^(p-1) else 1) *
    (if i=0 ∧ j=p-1 then 1 - 2*(p*u*v:R)*x^(p-1) else 1) := by
  have ht := hp.out.two_le
  have hh (hij : i+j+2=p+1) (he : (stepPower (p*u) (p*v) i j : R) = p*u*v) :
      H F (i+j+2) m ^ stepPower (p*u) (p*v) i j = 1 - 2*(p*u*v:R)*x^(p-1) := by
    have ho : x^(p-1) ∣ H F (p+1) 0 - 1 := by
      simpa only [show p+1-2=p-1 by omega] using h.order (p+1) 0
    rw [hij,h.constant hx le_rfl,pow_sq (vanish hx ho),he]
    obtain ⟨z,hz⟩ := hs
    linear_combination (p*u*v:R)*hz + z*h₀
  split_ifs with he he' he'
  · omega
  · rw [mul_one]
    obtain ⟨rfl,rfl⟩ := he
    exact hh (by omega) (exterior h₀)
  · rw [one_mul]
    obtain ⟨rfl,rfl⟩ := he'
    apply hh (by omega)
    rw [show stepPower (p*u) (p*v) 0 (p-1)=stepPower (p*v) (p*u) (p-1) 0 by
      rw [stepPower,stepPower,Nat.mul_comm],mul_right_comm (p:R) (u:R) _]
    apply exterior
    rwa [mul_right_comm (p:R) (v:R) _]
  · rw [one_mul]
    by_cases hi : p ≤ i+j
    · rw [h.truncate hx (by omega),one_pow]
    · exact kill_pow hn hx (h.near _ _) (interior hn h₀ (by omega) (by omega))

lemma quad_principal (h : Profile x F) (hn : IsNilpotent (p:R)) (hx : x^p = 0)
    (h₀ : (p:R)*(p*u*v) = 0)
    (hs : (p:R) ∣ H F (p+1) 0 - 1 + 2*x^(p-1)) (m : ℕ) :
    quad F m (p*u) (p*v) = 1 - 4*(p*u*v:R)*x^(p-1) := by
  have ht := hp.out.two_le
  rw [quad_pad (U:=p) (V:=p) h.unit (by
    intro i j hi
    rw [h.truncate hx (by omega),one_pow])]
  simp_rw [boundary_term h hn hx h₀ hs,prod_mul_distrib,ite_and]
  have hp₀ : 0 ∈ range p := mem_range.mpr hp.out.pos
  have hp₁ : p-1 ∈ range p := mem_range.mpr (by omega)
  simp only [prod_ite_irrel,prod_ite_eq',hp₀,hp₁,prod_const_one,ite_true]
  linear_combination 4*(p*u*v:R)^2*square_top hx

def reversed (F : ℕ → R) (x : R) (p m u v : ℕ) :=
  F (m+p*(u+v))*F m - (1-x^(p-1))^(p*u*v)*(F (m+p*u)*F (m+p*v))

lemma principal (h : Profile x F) (hn : IsNilpotent (p:R)) (hx : x^p = 0)
    (h₀ : (p:R)*(p*u*v) = 0)
    (hs : (p:R) ∣ H F (p+1) 0 - 1 + 2*x^(p-1)) (m : ℕ) :
    reversed F x p m u v = -3*(p*u*v:R)*x^(p-1) := by
  have hw : ((1-x^(p-1))-1)^2 = 0 := by
    rw [sub_right_comm,sub_self,zero_sub,even_two.neg_pow,square_top hx]
  rw [reversed,Nat.mul_add,quad_clear h.unit,quad_principal h hn hx h₀ hs,pow_sq hw]
  push_cast
  linear_combination -3*(p*u*v:R)*sq_close hx (close_prod (h.close (m+p*u)) (h.close (m+p*v)))

end Leading
