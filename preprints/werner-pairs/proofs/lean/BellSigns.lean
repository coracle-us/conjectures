import BellPaired

/-! # Independent signs on the two quaternion factors -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace Bell

theorem U_scale (r : ℝ) (s : Coord) : U (r • s) = (r:ℂ) • U s := by
  rw [U,U,smul_add,smul_smul,smul_comm (r:ℂ) Complex.I,Finset.smul_sum]
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Finset.smul_sum,smul_smul]

theorem delta_scale (r u : ℝ) (s t : Coord) :
    delta (r • s) (u • t) = (r*u:ℂ) * delta s t := by
  rw [delta,delta,U_scale,U_scale,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,
    smul_eq_mul,smul_eq_mul]
  ring

theorem coeff_scale (r u : ℝ) (s t : Coord) (a b : Fin 3) :
    coeff (r • s) (u • t) a b = (r*u:ℂ) * coeff s t a b := by
  simp only [coeff,U_scale,Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul]
  ring

theorem B_scale (r u : ℝ) (s t : Coord) :
    B (r • s) (u • t) = (r*u:ℂ) • B s t := by
  simp only [B,coeff_scale,mul_smul,Finset.smul_sum]

theorem C_scale (r u : ℝ) (s t : Coord) :
    C (r • s) (u • t) = (r*u:ℂ) • C s t := by
  rw [C,C,B_scale,delta_scale,mul_smul (r*u:ℂ) (delta s t),← smul_add,smul_comm]

theorem candidate_neg (i j : Fin 4) (z : ℝ) (T : Op) (c : ℂ) :
    candidate i j z (-T) (-c) = candidate i j z T c := by
  simp [candidate]

theorem certified_neg {T G M : Op} {p q : ℝ} {f : ℝ → ℝ → ℝ} (h : Certified T G M p q f) :
    Certified (-T) (-G) M p q f := by
  obtain ⟨hp,hm,he,hf,hg⟩ := h
  refine ⟨?_,?_,he,hf,?_⟩
  · rw [← sub_eq_add_neg]
    exact hm
  · rw [sub_neg_eq_add]
    exact hp
  · intro x y
    rw [Matrix.neg_mul,Matrix.neg_mul,Matrix.mul_neg,neg_neg,hg]

theorem signed (i j : Fin 4) {r u z : ℝ} (hr : r = 1 ∨ r = -1) (hu : u = 1 ∨ u = -1)
    (hz : 0 < z) :
    let s := r • basis i
    let t := u • basis j
    candidate i j z (B s t) (delta s t) = A i j z ∧
    Certified (B s t) (C s t) (A i j z) (pValue i j z) (qValue i j z) (payout i j) := by
  dsimp only
  have hs : (r*u:ℂ) = 1 ∨ (r*u:ℂ) = -1 := by
    rcases hr with rfl|rfl <;> rcases hu with rfl|rfl <;> norm_num
  rw [B_scale,C_scale,delta_scale]
  rcases hs with h|h
  · rw [h,one_smul,one_smul,one_mul]
    exact ⟨rfl,classified i j hz⟩
  · rw [h,neg_one_smul,neg_one_smul,neg_one_mul,candidate_neg]
    exact ⟨rfl,certified_neg (classified i j hz)⟩

end Bell

#print axioms Bell.U_scale
#print axioms Bell.delta_scale
#print axioms Bell.coeff_scale
#print axioms Bell.B_scale
#print axioms Bell.C_scale
#print axioms Bell.candidate_neg
#print axioms Bell.certified_neg
#print axioms Bell.signed
