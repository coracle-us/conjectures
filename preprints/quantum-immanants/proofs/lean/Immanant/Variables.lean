import Immanant.Statement

/-! Diagonal evaluation produces nine independent elementary symmetric functions. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Immanant
open Finset Equiv
variable {K : Type} [Field K] {v : K} {n r : ℕ}

lemma inv_identity (n : ℕ) : invs (1 : W n) = 0 := by
  unfold invs
  rw [card_eq_zero, filter_eq_empty_iff]
  exact fun p _ h => h.1.not_ge h.2.le

lemma qdet_diag {A : Type} [CommRing A] (u : A) (d : Fin n → A) :
    quantumDet u (Matrix.diagonal d) = ∏ i, d i := by
  rw [quantumDet, sum_eq_single (1:W n)]
  · simp [inv_identity]
  · intro b _ hb
    have h : ∃ i, b i ≠ i := by
      by_contra! he
      exact hb (Equiv.ext he)
    obtain ⟨i,hi⟩ := h
    rw [prod_eq_zero (mem_univ i) (show Matrix.diagonal d i (b i) = 0 by
      simp [Ne.symm hi]),mul_zero]
  · simp

lemma alphaN_eq (n : ℕ) (v : K) (k : ℕ) : alphaN n v k = MvPolynomial.esymm (Fin n) K k := by
  dsimp only [alphaN]
  rw [qdet_diag,prod_one_add, Polynomial.finsetSum_coeff,MvPolynomial.esymm,
    powersetCard_eq_filter,sum_filter]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_mul_distrib,prod_const,← map_prod,mul_comm,Polynomial.coeff_C_mul_X_pow]
  simp only [eq_comm]

lemma alpha_eq (v : K) (k : ℕ) : alpha v k = MvPolynomial.esymm (Fin 15) K k :=
  alphaN_eq 15 v k

attribute [local irreducible] alpha alphaN

abbrev Grid (K : Type) [Field K] := MvPolynomial (Fin 9) K

def slot (i j : Fin 3) : Fin 9 :=
  ⟨6-3*i.val+j.val,by omega⟩

lemma unique_slot {i j k l : Fin 3} (h : slot i j = slot k l) : i = k ∧ j = l := by
  have ht : 6-3*i.val+j.val = 6-3*k.val+l.val := congrArg Fin.val h
  omega

def fresh (K : Type) [Field K] : Matrix (Fin 3) (Fin 3) (Grid K) :=
  Matrix.of fun i j => MvPolynomial.X (slot i j)

def substE (K : Type) [Field K] : Grid K →ₐ[K] D K :=
  MvPolynomial.aeval fun i : Fin 9 => MvPolynomial.esymm (Fin 15) K (i.val+1)

theorem substE_inj (K : Type) [Field K] : Function.Injective (substE K) := by
  intro f g he
  apply MvPolynomial.esymmAlgHom_fin_injective K (by decide : 9 ≤ 15)
  exact Subtype.ext (by rw [MvPolynomial.esymmAlgHom_apply,MvPolynomial.esymmAlgHom_apply];exact he)

lemma substE_var (v : K) (i j : Fin 3) :
    substE K (fresh K i j) = jacobi v i j := by
  rw [substE,fresh,jacobi,Matrix.of_apply,Matrix.of_apply,MvPolynomial.aeval_X,alpha_eq]
  congr 1
  change 6-3*i.val+j.val+1 = 7-3*i.val+j.val
  omega

lemma substE_det (v : K) :
    substE K (fresh K).det = (jacobi v).det := by
  rw [Matrix.det_fin_three,Matrix.det_fin_three]
  simp only [map_add,map_sub,map_mul,substE_var v]

lemma substE_im (v : K) (a b : Fin r → Fin 3) (f : W r → K) :
    substE K (im (fresh K) a b f) = im (jacobi v) a b f := by
  simp only [im,map_sum,map_mul,AlgHom.commutes,map_prod,substE_var v]

lemma transfer (v : K)
    (h : (jacobi v).det ∈ Submodule.span K (admissible v (jacobi v))) :
    (fresh K).det ∈ Submodule.span K (admissible v (fresh K)) := by
  have hl : Submodule.span K (admissible v (jacobi v)) ≤
      Submodule.map (substE K).toLinearMap (Submodule.span K (admissible v (fresh K))) := by
    rw [Submodule.span_le]
    rintro _ ⟨r,a,b,f,ha,hb,hf,rfl⟩
    exact ⟨_,Submodule.subset_span ⟨r,a,b,f,ha,hb,hf,rfl⟩,substE_im v a b f⟩
  obtain ⟨g,hg,he⟩ := hl h
  rwa [← substE_inj K (show substE K g = substE K (fresh K).det by
    rw [substE_det v];exact he)]
end Immanant
