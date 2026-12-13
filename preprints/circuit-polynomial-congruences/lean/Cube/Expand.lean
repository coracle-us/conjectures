import Cube.Sides
import Cube.Initial
/-! Denominator-free extraction for all side lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Cube
open Finset
open Polynomial
variable {p k j n m s : ℕ}
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
variable {f : ℕ → M} {g : ℕ → N} {a b : ℤ[X]}

variable {l : List ℕ}

lemma polynomial_expansion (p : ℕ) (hl : l.length=k+1) :
    steps p l =
    ∑ j ∈ range ((G l).natDegree+1), C ((G l).coeff j) * (A p)^(k+j+1) := by
  rw [steps_eq,hl]
  conv_lhs =>
    lhs
    lhs
    rw [(G l).as_sum_range_C_mul_X_pow]
  rw [Polynomial.sum_comp,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_comp,C_comp,pow_comp,X_comp,mul_assoc,← pow_add,show i+(k+1)=k+i+1 by omega]

lemma power_act (d : PrimeData p) (hk : 1 ≤ k)
    (hf : act (X^(2*p+k-1)) f=0) (j : ℕ) :
    act ((A p)^(k+j+1)) f = (p:ℤ)^(k+j) • act (d.J (k+j)) f := by
  have h₀ := d.powers (k+j-1)
  rw [show k+j-1+2=k+j+1 by omega,show k+j-1+1=k+j by omega] at h₀
  rw [act_congr hf ((pow_dvd_pow X (by omega)).trans h₀),act_mul,← _root_.map_pow,act_C]

lemma extract_act (d : PrimeData p) (hk : 1 ≤ k) (hl : l.length=k+1)
    (hf : act (X^(2*p+k-1)) f=0) (z : ℕ → ℤ)
    (hz : ∀ j, (G l).coeff j*(p:ℤ)^j=(p:ℤ)^s*z j) :
    act (steps p l) f = (p:ℤ)^(k+s) •
      (∑ j ∈ range ((G l).natDegree+1), (z j) • act (d.J (k+j)) f) := by
  rw [polynomial_expansion p hl,act_sum,Finset.smul_sum]
  apply sum_congr rfl
  intro j _
  rw [act_mul,act_C,power_act d hk hf,← mul_smul,← mul_smul,pow_add,pow_add]
  congr 1
  rw [mul_comm ((p:ℤ)^k) _,← mul_assoc,hz]
  ring

lemma reduce_act (d : PrimeData p) {u v : N} (π : M →+ N)
    (h : act (X^k*A p) (π ∘ f) = fun _ => u)
    (h' : act (X^(k+1)*C (p:ℤ)) (π ∘ f) = fun _ => v)
    (z : ℕ → ℤ) (n m : ℕ) :
    π ((∑ j ∈ range (n+1), (z j) • act (d.J (k+j)) f) m) =
        z 0 • ((k+1) • u - k • v) := by
  rw [Finset.sum_apply,map_sum,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · rw [Pi.smul_apply,map_zsmul,add_zero,← Function.comp_apply (f:=π) (g:=act _ _),act_map,d.head h h']
  · intro j _ hj
    rw [Pi.smul_apply,map_zsmul,← Function.comp_apply (f:=π) (g:=act _ _),act_map,
      d.tail h h' (by omega),Pi.zero_apply,smul_zero]

variable [hp : Fact p.Prime]

theorem lift_act {u v : N} (π : M →+ N) (hk : 1 ≤ k) (hl : l.length=k+1)
    (hm : l.prod ≠ 0) (hf : act (X^(2*p+k-1)) f=0)
    (h : act (X^k*A p) (π ∘ f) = fun _ => u)
    (h' : act (X^(k+1)*C (p:ℤ)) (π ∘ f) = fun _ => v) (m : ℕ) :
    ∃ (b : ℕ) (w : M), p^padicValNat p l.prod * b = l.prod ∧
      act (steps p l) f m = (p^(k+padicValNat p l.prod)) • w ∧
      π w = b • ((k+1) • u - k • v) := by
  choose z hz using coefficients (p:=p) hm
  let d := data p
  obtain ⟨b,hb⟩ := pow_padicValNat_dvd (p:=p) (n:=l.prod)
  have he : z 0 = b := by
    have hh := hz 0
    rw [constant,pow_zero,mul_one] at hh
    conv_lhs at hh => rw [hb,Nat.cast_mul,Nat.cast_pow]
    apply mul_left_cancel₀ (pow_ne_zero (padicValNat p l.prod) (show (p:ℤ) ≠ 0 by exact_mod_cast hp.out.ne_zero))
    exact hh.symm
  refine ⟨b, (∑ j ∈ range ((G l).natDegree+1), (z j) • act (d.J (k+j)) f) m, hb.symm,?_,?_⟩
  · rw [extract_act d hk hl hf z hz,Pi.smul_apply,← Nat.cast_pow,natCast_zsmul]
  · rw [reduce_act _ π h h',he,natCast_zsmul]

end Cube
