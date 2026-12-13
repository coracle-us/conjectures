import Rect.StableReview
import Socle.Result
set_option autoImplicit false
noncomputable section
namespace Onset
open Finset MvPolynomial Equiv AlonTarsiConstants Rect
open scoped Nat
variable {p r m n k a b d s t z : ℕ}

def pair (r : ℕ) (P : ZPoly m) : ℤ :=
  ∑ D ∈ (detX m ^ r).support, P.coeff D * signed r D

lemma pair_add (r : ℕ) (P Q : ZPoly m) :
    pair r (P+Q) = pair r P + pair r Q := by
  simp only [pair,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,add_mul,sum_add_distrib]

lemma pair_sum {ι : Type} (r : ℕ) (s : Finset ι) (P : ι → ZPoly m) :
    pair r (∑ i ∈ s, P i) = ∑ i ∈ s, pair r (P i) := by
  simp only [pair,coeff_sum,sum_mul]
  rw [sum_comm]

lemma pair_scale (r : ℕ) (P : ZPoly m) (v : ℤ) :
    pair r (C v * P) = v * pair r P := by
  simp only [pair,coeff_C_mul,mul_sum,mul_assoc]

lemma pair_mono (r : ℕ) (D : Table m) (v : ℤ) :
    pair r (monomial D v) = v * signed r D := by
  simp only [pair,coeff_monomial,ite_mul,zero_mul,sum_ite_eq,mem_support_iff]
  split
  · rfl
  next hz =>
    push Not at hz
    simp [signed,hz]

def ann (m r : ℕ) (c : ℤ) : Ideal (ZPoly m) where
  carrier := { P | ∀ Q : ZPoly m, c ∣ pair r (Q * P) }
  zero_mem' := by
    intro Q
    simp [pair]
  add_mem' := by
    intro P P' h h' Q
    rw [mul_add,pair_add]
    exact dvd_add (h Q) (h' Q)
  smul_mem' := by
    intro P Q h B
    change c ∣ pair r (B * (P * Q))
    rw [←mul_assoc]
    exact h _

variable {c : ℤ} {P : ZPoly m}

lemma belongs (h : ∀ D : Table m, c ∣ pair r (monomial D 1 * P)) : P ∈ ann m r c := by
  intro Q
  induction Q using MvPolynomial.induction_on' with
  | monomial D v =>
    have he : monomial D v = C v * monomial D 1 := by rw [C_mul_monomial,mul_one]
    rw [he,mul_assoc,pair_scale]
    exact dvd_mul_of_dvd_right (h D) _
  | add Q Q' hq hq' =>
    rw [add_mul,pair_add]
    exact dvd_add hq hq'

lemma take_mono (D : Table m) (hd : monomial D 1 ∈ ann m r c) : c ∣ signed r D := by
  have he : c ∣ pair r (1 * monomial D 1) := hd 1
  rwa [one_mul,pair_mono,one_mul] at he

lemma one_more (h : ∀ D : Table m, (p:ℤ)^a ∣ signed r D) :
    (p : ZPoly m) ∈ ann m r ((p:ℤ)^(a+1)) := by
  apply belongs
  intro D
  rw [show (p : ZPoly m) = C (p:ℤ) by simp,mul_comm,pair_scale,pair_mono,one_mul,pow_succ']
  exact mul_dvd_mul_left _ (h D)

lemma minor_sum (r : ℕ) (D : Table m) (v u : Fin k → Fin m) :
    pair r (monomial D 1 * ((Socle.Generic.matrix ℤ m m).submatrix v u).det) =
    testSum r D v u := by
  have he : ((Socle.Generic.matrix ℤ m m).submatrix v u).det =
      ∑ π : Perm (Fin k), monomial (links v u π) (sgn π : ℤ) := by
    rw [←Matrix.det_transpose,Matrix.det_apply]
    apply sum_congr rfl
    intro π _
    rw [links,arm,monomial_sum_index,Units.smul_def,zsmul_eq_mul]
    simp [Socle.Generic.matrix,X,sgn]
  rw [he,mul_sum,pair_sum,testSum]
  simp only [monomial_mul_monomial,pair_mono,one_mul]

lemma incl_minor (a k : ℕ)
    (h : ∀ D : Table m, (p:ℤ)^b ∣ signed r D)
    (hcost : a ≤ b + risingVal p (r+1) (k+1)) :
    Socle.Generic.minors ℤ m m k ≤ ann m (r+1) ((p:ℤ)^a) := by
  rw [Socle.Generic.minors,Ideal.span_le]
  rintro _ ⟨⟨v,u⟩,rfl⟩
  apply belongs
  intro D
  rw [minor_sum]
  have h0 : ∀ d : Table m, (p:ℤ)^0 ∣ signed (r+1) d := by simp
  exact (pow_dvd_pow _ (hcost.trans (le_max_right _ _))).trans
    (test_bound (by omega) D _ _ h0 h)

end Onset
