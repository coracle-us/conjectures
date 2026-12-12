import ThresholdSingleton

/-! # The two physical tensors coincide after regrouping indices -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate
namespace Bell.Threshold

open Bell.Gauge
open scoped Kronecker

abbrev Sections (g h : ℕ) (α : Type) := (α × α) × (Arcs g h → α)
abbrev lengthOf (g h : ℕ) := g+1+(h+1)

def combine (g h : ℕ) (α : Type) : Sections g h α ≃ (Fin (lengthOf g h) → α) :=
  (Equiv.prodCongr (Equiv.refl (α × α)) (Equiv.sumArrowEquivProdArrow (Fin g) (Fin h) α)).trans
    ((Equiv.prodProdProdComm α α (Fin g → α) (Fin h → α)).trans
      ((Equiv.prodCongr (Fin.consEquiv (fun _ : Fin (g+1) => α))
        (Fin.consEquiv (fun _ : Fin (h+1) => α))).trans (Fin.appendEquiv _ _)))

def grouping (g h : ℕ) : Sections g h (Fin 2) ≃ (Unit × (Fin (lengthOf g h) → Fin 2)) where
  toFun p := ((),combine g h (Fin 2) p)
  invFun q := (combine g h (Fin 2)).symm q.2
  left_inv _ := Equiv.symm_apply_apply _ _
  right_inv _ := Prod.ext (Subsingleton.elim _ _) (Equiv.apply_symm_apply _ _)

variable {g h : ℕ}

theorem combine_apply {α : Type} (p : Sections g h α) :
    combine g h α p = Fin.append
      (Fin.cons p.1.1 (p.2 ∘ Sum.inl) : Fin (g+1) → α)
      (Fin.cons p.1.2 (p.2 ∘ Sum.inr) : Fin (h+1) → α) := rfl

theorem combine_word (w : Labels g h) (a b : Fin 3) :
    combine g h (Fin 3) ((a,b),w) = pairWord a (w ∘ Sum.inl) b (w ∘ Sum.inr) := rfl

theorem combine_entry (w : Labels g h) (a b : Fin 3) (p q : Sections g h (Fin 2)) :
    word (pairWord a (w ∘ Sum.inl) b (w ∘ Sum.inr)) (combine g h (Fin 2) p) (combine g h (Fin 2) q) =
    (sigma a ⊗ₖ sigma b) p.1 q.1 * word w p.2 q.2 := by
  simp only [combine_apply,pairWord,word,singletons,Matrix.of_apply]
  rw [Fin.prod_univ_add,Fintype.prod_sum_type]
  simp only [Fin.append_left,Fin.append_right,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
    Function.comp_apply,Matrix.kroneckerMap_apply]
  ring

theorem combine_sum (p q : Sections g h (Fin 2)) :
    body (scalar (lengthOf g h)) (grouping g h p) (grouping g h q) =
      body (blocks g h (epsilon (g+h))) p q := by
  change body _ ((),combine g h _ p) ((),combine g h _ q) = _
  rw [body,← (combine g h (Fin 3)).sum_comp,body]
  rw [Fintype.sum_prod_type_right]
  simp only [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro w _
  simp only [Fintype.sum_prod_type,Matrix.kroneckerMap_apply,combine_entry,
    blocks,arcBlock_s,combine_word,scalar,Matrix.sum_apply,Matrix.smul_apply,
    Matrix.one_apply_eq,Complex.real_smul,mul_one,smul_eq_mul,Finset.sum_mul,mul_assoc]

theorem regrouped (g h : ℕ) (t : ℝ) :
    (singleState (lengthOf g h) t).submatrix (grouping g h) (grouping g h) = pairState g h t := by
  have he : lengthOf g h = g+h+2 := by unfold lengthOf; omega
  ext p q : 1
  have hi : (1:Full Unit (Fin (lengthOf g h))) (grouping g h p) (grouping g h q) =
      (1:Full Site (Arcs g h)) p q := by simp [Matrix.one_apply]
  simp only [singleState,pairState,state,body_smul,submatrix_apply,Matrix.smul_apply,
    Matrix.add_apply,hi,combine_sum,he]

end Bell.Threshold
