import Pivot.Split
import Trail.Review
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace Pivot
open Finset Equiv Trail
open scoped Nat
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {p d : ℕ}


abbrev Blocks4 (V : Type) := Perm V × (Table V × Perm V)
def repack : Blocks4 V ≃ Box V where
  toFun := fun w => (![w.1,w.2.1.1 0,w.2.1.1 1,w.2.2],w.2.1.2)
  invFun := fun t => (t.1 0,(![t.1 1,t.1 2],t.2),t.1 3)
  left_inv := by
    rintro ⟨m,⟨P,D⟩,q⟩
    have he : ![P 0,P 1] = P := by funext i; fin_cases i <;> rfl
    exact congrArg (fun Q : Pair V => (m,(Q,D),q)) he
  right_inv := by
    rintro ⟨P,D⟩
    refine Prod.ext ?_ rfl
    funext i
    fin_cases i <;> rfl

lemma equals_sign (w : Blocks4 V) : signP (repack w).1 = signed4 w.1 w.2.1 w.2.2 := by
  rw [signP,signed4,pairSign]
  simp [K,Fin.prod_univ_four,Fin.prod_univ_two,repack,mul_assoc]

omit [Fintype V] [DecidableEq V] in
lemma inj_line (F : Word V) : Function.Injective F ↔
   (∀ k, (![F 1,F 2] : Fin 2 → V) k ≠ F 0) ∧ F 1 ≠ F 2 ∧ F 3 ≠ F 0 ∧
       ∀ k, F 3 ≠ (![F 1,F 2] : Fin 2 → V) k := by
  simp only [Fin.forall_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one]
  constructor
  · intro h
    exact ⟨⟨h.ne (by decide),h.ne (by decide)⟩,h.ne (by decide),h.ne (by decide),
      h.ne (by decide),h.ne (by decide)⟩
  · intro h i j
    fin_cases i <;> fin_cases j <;> simp at * <;> grind

lemma equals_valid (w : Blocks4 V) : valid d (repack w) ↔ filling d w.1 w.2.1 w.2.2 := by
  rw [valid,filling]
  simp only [regular,ok,forall_and]
  have hs (v : V) : Function.Injective (arm (repack w).1 v) ↔
      (∀ k, w.2.1.1 k v ≠ w.1 v) ∧ w.2.1.1 0 v ≠ w.2.1.1 1 v ∧ w.2.2 v ≠ w.1 v ∧
      ∀ k, w.2.2 v ≠ w.2.1.1 k v := by
    rw [inj_line]
    simp [Fin.forall_fin_two,repack,arm]
  simp_rw [hs]
  have hx : (∀ v k, arm (repack w).1 v k ∉ line (repack w).2 v) ↔
     ∀ v u, (v,u) ∈ w.2.1.2 → w.1 v ≠ u ∧ (∀ k, w.2.1.1 k v ≠ u) ∧ w.2.2 v ≠ u := by
    simp only [mem_line]
    constructor
    · intro h v u hu
      refine ⟨fun he => h v 0 (by subst u; exact hu),?_,fun he => h v 3 (by subst u; exact hu)⟩
      intro k
      fin_cases k
      · exact fun he => h v 1 (by subst u; exact hu)
      · exact fun he => h v 2 (by subst u; exact hu)
    · intro h v k e
      have f := h v _ e
      fin_cases k
      · exact f.1 rfl
      · exact f.2.1 0 rfl
      · exact f.2.1 1 rfl
      · exact f.2.2 rfl
  rw [hx]
  simp only [show (repack w).2 = w.2.1.2 from rfl,forall_and]
  tauto

lemma equals_four : Pivot.total V d = four V d := by
  classical
  rw [Pivot.total,four]
  simp only [groupSum,← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv repack _ _ (fun w => by
     rw [equals_sign,equals_valid]
     by_cases h : filling d w.1 w.2.1 w.2.2 <;> simp [h])).symm

end Pivot
