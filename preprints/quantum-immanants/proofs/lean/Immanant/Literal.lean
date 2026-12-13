import Immanant.Select

/-! A trace identity that the classical determinant violates. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Immanant
open Finset Equiv
variable {K : Type} [Field K] {v : K} {n r : ℕ}

open MvPolynomial

def signK (K : Type) [Field K] (s : W 3) : K := ((Perm.sign s).val : K)

lemma classical_det (K : Type) [Field K] :
    (fresh K).det = im (fresh K) id id (signK K) := by
  rw [← Matrix.det_transpose,Matrix.det_apply',im]
  simp only [signK,Matrix.transpose_apply,id_eq,map_intCast]

lemma classical_coord (w : W 3) :
    coord w (fresh K).det = signK K w := by
  rw [classical_det, select_order monotone_id monotone_id]
  simp

def s₁ : W 3 := Equiv.swap 0 1
def s₂ : W 3 := Equiv.swap 1 2

def kills (v : K) (g : Grid K) : Prop :=
  coord (s₁ * (s₂ * s₁)) g = coord s₂ g + (v-v⁻¹)*coord (s₂*s₁) g

lemma trace_identity {f : W 3 → K} (hf : Cyclic v f) :
    f (s₁ * (s₂ * s₁)) = f s₂ + (v-v⁻¹)*f (s₂*s₁) := by
  have h := hf 0 1 rfl (s₂*s₁)
  rw [ite_eq_right (by decide),add_zero,ite_eq_left (by decide),
    show (s₂*s₁) * Equiv.swap 0 1 = s₂ by rw [s₁,mul_assoc,swap_mul_self,mul_one]] at h
  exact h

lemma span_killed {g : Grid K} (h : g ∈ Submodule.span K (admissible v (fresh K))) :
    kills v g := by
  induction h using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨r,a,b,f,ha,hb,hf,rfl⟩ := hg
    by_cases hr : r=3
    · subst r
      simp only [kills,select_order ha hb]
      split
      · exact trace_identity hf
      · ring
    simp [kills,select_size hr]
  | zero => simp [kills,coord]
  | add x y _ _ hx hy =>
    unfold kills coord at *
    simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
    rw [hx,hy]
    ring
  | smul a x _ hx =>
    unfold kills coord at *
    simp only [MvPolynomial.coeff_smul, smul_eq_mul]
    rw [hx]
    ring

theorem literal : Literal := by
  intro K _ v hv hn h
  have he := span_killed (transfer v h)
  simp only [kills,classical_coord,signK,s₁,s₂,Perm.sign_mul,
    Perm.sign_swap (by decide : (0:Fin 3)≠1),Perm.sign_swap (by decide : (1:Fin 3)≠2)] at he
  norm_num at he
  have hz : v-v⁻¹=0 := he
  apply hn
  calc
    v^2 = v*v⁻¹ := by rw [← sub_eq_zero.mp hz, sq]
    _ = 1 := mul_inv_cancel₀ hv

end Immanant
