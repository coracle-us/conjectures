import Cube.Operator
/-! Arbitrary side lengths. The valuations are carried by a single dilated polynomial. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Cube
open Finset
open Polynomial
variable {p k j n m s : ℕ}

def g (u : ℕ) : ℤ[X] := ∑ a ∈ range u, (X+1)^a
def G : List ℕ → ℤ[X]
  | [] => 1
  | u :: l => g u * G l
def steps (p : ℕ) : List ℕ → ℤ[X]
  | [] => 1
  | u :: l => A (p*u) * steps p l

lemma factor (u : ℕ) : g u * X = A u := by
  rw [A,g,eq_sub_iff_add_eq]
  exact geom_sum_mul_add X u

lemma compose (p u : ℕ) : (g u).comp (A p) * A p = A (p*u) := by
  have he := congrArg (fun h : ℤ[X] => h.comp (A p)) (factor u)
  rw [mul_comp,X_comp,A,A,sub_comp,pow_comp,add_comp,X_comp,one_comp,sub_add_cancel,← pow_mul] at he
  exact he

lemma dilate (p u : ℕ) : g (p*u) = (g p).comp (A u) * g u := by
  apply mul_right_cancel₀ (show (X:ℤ[X])≠0 from X_ne_zero)
  rw [factor,mul_assoc,factor,compose,Nat.mul_comm]

lemma steps_eq (p : ℕ) (l : List ℕ) :
    steps p l = (G l).comp (A p) * (A p)^l.length := by
  induction l with
  | nil => simp [steps,G]
  | cons u l ih =>
    rw [steps,G,List.length_cons,ih,mul_comp,pow_succ,← compose]
    ring

lemma g_constant (u : ℕ) : eval 0 (g u) = (u:ℤ) := by simp [g,eval_finsetSum]

lemma constant (l : List ℕ) : (G l).coeff 0 = (l.prod:ℤ) := by
  simp only [coeff_zero_eq_eval_zero]
  induction l with
  | nil => simp [G]
  | cons u l ih => rw [G,eval_mul,g_constant,ih,List.prod_cons,Nat.cast_mul]

lemma dilate_dvd {f : ℤ[X]} (h : eval 0 f = (p:ℤ)) :
    C (p:ℤ) ∣ f.comp (C (p:ℤ)*X) := by
  have hx : X ∣ f - C (p:ℤ) := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_C,h,sub_self]
  obtain ⟨z,hz⟩ := hx
  rw [eq_add_of_sub_eq hz,add_comp,C_comp,mul_comp,X_comp]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) dvd_rfl

lemma g_dvd {u : ℕ} (hs : p^s ∣ u) :
    C (p:ℤ)^s ∣ (g u).comp (C (p:ℤ)*X) := by
  induction s generalizing u with
  | zero => simp
  | succ s ih =>
    rw [pow_succ'] at hs
    obtain ⟨a,rfl⟩ := hs
    rw [mul_assoc,dilate,mul_comp,pow_succ']
    exact mul_dvd_mul (dilate_dvd (by rw [eval_comp,A,eval_sub,eval_pow,eval_add,eval_X,
      zero_add,eval_one,one_pow,sub_self,g_constant])) (ih (dvd_mul_right _ _))

lemma coefficient (f : ℤ[X]) (p j : ℕ) :
    (f.comp (C (p:ℤ)*X)).coeff j = f.coeff j*(p:ℤ)^j := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [add_comp,coeff_add,hf,hg,coeff_add,add_mul]
  | monomial i b =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,pow_comp,C_comp,X_comp,mul_pow,
      ← _root_.map_pow,← mul_assoc,← _root_.map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split_ifs with h
    · rw [h]
    · simp

variable [hp : Fact p.Prime] {l : List ℕ}

lemma G_dvd (h : l.prod ≠ 0) :
    C (p:ℤ)^padicValNat p l.prod ∣ (G l).comp (C (p:ℤ)*X) := by
  induction l with
  | nil => simp [G]
  | cons u l ih =>
    rw [List.prod_cons,mul_ne_zero_iff] at h
    rw [List.prod_cons,padicValNat.mul h.1 h.2,G,mul_comp,pow_add]
    exact mul_dvd_mul (g_dvd pow_padicValNat_dvd) (ih h.2)

lemma coefficients (h : l.prod ≠ 0) (j : ℕ) :
    (p:ℤ)^padicValNat p l.prod ∣ (G l).coeff j * (p:ℤ)^j := by
  have he := G_dvd (p:=p) h
  rw [← _root_.map_pow,C_dvd_iff_dvd_coeff] at he
  rw [← coefficient]
  exact he _

end Cube
