import Ladder.Top
set_option autoImplicit false
noncomputable section
namespace Ladder
open Finset Equiv Matrix Flags Socle
variable {r m n t i j k p d h q b a z e : ℕ}
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
variable {A B : Grid m} {w : R} {Y : Matrix (Fin m) (Fin m) R}
open MvPolynomial
variable {F : R →ₗ[K] K}

lemma isolate [Fact p.Prime] [CharP R p] {D : Ex m} (hd : ∀ u, D u < p)
    (P Q : RingX m R) :
    (P*Q^p).coeff D = P.coeff D * constantCoeff Q ^ p := by
  induction Q using MvPolynomial.induction_on' with
  | monomial b r =>
    by_cases h : b = 0
    · subst b
      rw [monomial_zero',←map_pow,mul_comm,MvPolynomial.coeff_C_mul,constantCoeff_C,mul_comm]
    rw [monomial_pow,←eval_zero,eval_monomial]
    obtain ⟨i,hi⟩ := not_forall.mp (mt Finsupp.ext_iff.mpr h)
    have hb : b i ≠ 0 := hi
    have hv : b.prod (fun j n => (0 : Cell m → R) j ^ n) = 0 := by
      unfold Finsupp.prod
      exact prod_eq_zero (Finsupp.mem_support_iff.mpr hb) (zero_pow hb)
    rw [hv,mul_zero,zero_pow (Fact.out : p.Prime).ne_zero,mul_zero,coeff_mul]
    apply sum_eq_zero
    rintro ⟨a,c⟩ hac
    have he : a+c = D := HasAntidiagonal.mem_antidiagonal.mp hac
    have hn : p • b ≠ c := by
      intro ht
      have hl := hd i
      rw [←he,←ht,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hl
      have := Nat.mul_le_mul_left p (show 1 ≤ b i by omega)
      omega
    rw [coeff_monomial,ite_eq_right hn,mul_zero]
  | add q r hq hr =>
    rw [add_pow_char,mul_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hq,hr,map_add,add_pow_char,mul_add]

def insertK (R : Type) [CommRing R] [Algebra K R] (g : Cell m → K) : RingX m R →+* R :=
  eval (fun i => algebraMap K R (g i))

lemma through (F : R →ₗ[K] K) (P : RingX m R) :
    ∃ Q : RingX m K, (∀ D, Q.coeff D = F (P.coeff D)) ∧
      ∀ g : Cell m → K, eval g Q = F (insertK R g P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial D r =>
    refine ⟨monomial D (F r), fun E => ?_,fun g => ?_⟩
    · simp only [coeff_monomial]
      split <;> simp
    rw [insertK,eval_monomial,eval_monomial]
    have he : D.prod (fun i j => (algebraMap K R (g i)) ^ j) =
        algebraMap K R (D.prod fun i j => g i ^ j) := by
      simp only [Finsupp.prod,map_prod,map_pow]
    rw [he,mul_comm r,←Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  | add P Q hp hq =>
    obtain ⟨P',hp,hp'⟩ := hp
    obtain ⟨Q',hq,hq'⟩ := hq
    exact ⟨P'+Q',fun D => by rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hp,hq,map_add],
      fun g => by rw [map_add,map_add,hp',hq',map_add]⟩

theorem detected [Infinite K] {D : Ex m} (P : RingX m R)
    (h : F (P.coeff D) ≠ 0) : ∃ g : Cell m → K, F (insertK R g P) ≠ 0 := by
  by_contra! hh
  obtain ⟨Q,hQ,hg⟩ := through F P
  have he : Q = 0 := MvPolynomial.funext fun g => by rw [hg,hh,map_zero]
  exact h (by rw [←hQ,he,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply])

end Ladder
