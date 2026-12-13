import Ladder.Stack
import Onset.Repeated
set_option autoImplicit false
noncomputable section
namespace Ladder
open Finset Equiv Matrix Flags Socle
variable {r m n t i j k p d h q b a z e : ℕ}
open MvPolynomial AlonTarsiConstants
open scoped Nat
variable {K R J : Type} [Field K] [CommRing R] [CommRing J]
variable {A B : Grid m} {S T : Rates m}
variable {c : ℤ} {D : Ex m}

def signal (R : Type) [CommRing R] (m r : ℕ) (c : ℤ) : RingX m R →ₗ[R] R where
  toFun P := ∑ D ∈ (detX m ^ r).support, ((Rect.signed r D / c : ℤ) : R) * P.coeff D
  map_add' P Q := by
    simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,mul_add,sum_add_distrib]
  map_smul' x P := by
    simp only [smul_eq_C_mul,coeff_C_mul,RingHom.id_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    ring

lemma signal_def (r : ℕ) (c : ℤ) (P : RingX m R) :
    signal R m r c P = ∑ D ∈ (detX m ^ r).support,
      ((Rect.signed r D / c : ℤ) : R) * P.coeff D := rfl

lemma signal_point (r : ℕ) (c : ℤ) (D : Ex m) (a : R) :
    signal R m r c (monomial D a) = ((Rect.signed r D / c : ℤ) : R) * a := by
  simp only [signal_def,coeff_monomial,mul_ite,mul_zero,sum_ite_eq,mem_support_iff]
  split
  · rfl
  next hz =>
    push Not at hz
    simp [Rect.signed,hz]

lemma grid_form (A : Grid m) (R : Type) [CommRing R] :
    value (vars m R) A = monomial (tab A) 1 := by
  rw [monomial_eq,map_one,one_mul,Finsupp.prod_fintype _ _ (by simp),Fintype.prod_prod_type]
  rfl

lemma signal_val (r : ℕ) (c : ℤ) (A : Grid m) (R : Type) [CommRing R] :
    signal R m r c (value (vars m R) A) = ((Rect.signed r (tab A) / c : ℤ) : R) := by
  rw [grid_form,signal_point,mul_one]

lemma signal_map (f : R →+* J) (r : ℕ) (c : ℤ) (P : RingX m R) :
    f (signal R m r c P) = signal J m r c (MvPolynomial.map f P) := by
  simp only [signal_def,map_sum,map_mul,map_intCast,coeff_map]

lemma vars_map (f : R →+* J) :
    (vars m R).map (MvPolynomial.map f) = vars m J := by
  apply Matrix.ext
  intro i j
  exact map_X _ _

lemma det_vars (m r : ℕ) (R : Type) [CommRing R] :
    (vars m R).det ^ r = MvPolynomial.map (Int.castRingHom R) (detX m ^ r) := by
  change _ = MvPolynomial.map (Int.castRingHom R) ((vars m ℤ).det ^ r)
  rw [map_pow,det_map,vars_map]

lemma scaled (h : ∀ D : Ex m, c ∣ Rect.signed r D) (P : RingX m R) :
    (c : R) * signal R m r c P = fis P ((vars m R).det ^ r) := by
  rw [fis_comm,det_vars,signal_def,mul_sum]
  have hs : (MvPolynomial.map (Int.castRingHom R) (detX m ^ r)).support ⊆
      (detX m ^ r).support := by
    intro d hd
    rw [mem_support_iff,coeff_map] at hd
    rw [mem_support_iff]
    exact fun he => hd (by rw [he,map_zero])
  rw [fis_eq_sum hs]
  apply sum_congr rfl
  intro d _
  rw [←mul_assoc,←Int.cast_mul,Int.mul_ediv_cancel' (h _),Rect.signed,coeff_map,
    Int.cast_mul,Int.cast_natCast,Int.coe_castRingHom]

end Ladder
