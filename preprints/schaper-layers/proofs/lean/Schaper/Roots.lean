import Schaper.Adjoint
/-! # Row operators and the products of flag minors -/
open Finset MvPolynomial Equiv AlonTarsiConstants Rect
open scoped Nat
noncomputable section
namespace Schaper

variable {n m k : ℕ}
def gen (n : ℕ) : Matrix (Fin n) (Fin n) (ZPoly n) :=
  Matrix.of fun i j => X (i,j)
def cut (v u : Fin k → Fin n) : ZPoly n := ((gen n).submatrix v u).det
def headD (n k : ℕ) : ZPoly n := if h : k ≤ n then cut (Fin.castLE h) (Fin.castLE h) else 0

def root (i j : Fin n) (P : ZPoly n) : ZPoly n :=
  ∑ u : Fin n, X (i,u) * pderiv (j,u) P

lemma root_sum {ι : Type} (i j : Fin n) (s : Finset ι) (F : ι → ZPoly n) :
    root i j (∑ x ∈ s, F x) = ∑ x ∈ s, root i j (F x) := by
  simp only [root,map_sum,mul_sum]
  rw [sum_comm]
lemma root_mul (i j : Fin n) (P Q : ZPoly n) :
    root i j (P * Q) = root i j P * Q + P * root i j Q := by
  simp only [root,pderiv_mul,mul_add,sum_add_distrib,sum_mul,mul_sum]
  apply congrArg₂ (· + ·) <;> refine sum_congr rfl fun l _ => ?_ <;> ring
lemma root_C (i j : Fin n) (a : ℤ) : root i j (C a) = 0 := by simp [root]
lemma root_X (i j s t : Fin n) : root i j (X (s,t)) = if s=j then X (i,t) else 0 := by
  simp only [root,pderiv_X,Pi.single_apply,Prod.mk.injEq,mul_ite,mul_one,mul_zero]
  by_cases h : s = j <;> simp [h]

lemma root_absent {ι : Type} (i j : Fin n) (v u : ι → Fin n) (S : Finset ι)
    (h : ∀ l ∈ S, v l ≠ j) :
    root i j (∏ l ∈ S, X (v l,u l)) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [root]
  | @insert a S ha ih =>
    rw [prod_insert ha,root_mul,root_X,ite_eq_right (h a (mem_insert_self _ _)),
      ih (fun l hl => h l (mem_insert_of_mem hl)),zero_mul,mul_zero,add_zero]

lemma root_prod {ι : Type} [Fintype ι] (i j : Fin n) (v u : ι → Fin n)
    (a : ι) (h : ∀ l, v l = j ↔ l = a) :
    root i j (∏ l, X (v l,u l)) =
    ∏ l, X ((if v l = j then i else v l),u l) := by
  classical
  rw [←mul_prod_erase _ _ (mem_univ a),←mul_prod_erase _ (fun l =>
    (X ((if v l = j then i else v l),u l) : ZPoly n)) (mem_univ a),root_mul,
    root_X,ite_eq_left ((h a).mpr rfl),root_absent i j v u _ (by
      intro l hl e; exact (mem_erase.mp hl).1 ((h l).mp e)),mul_zero,add_zero,ite_eq_left ((h a).mpr rfl)]
  apply congrArg (fun z : ZPoly n => X (i,u a) * z)
  refine prod_congr rfl fun l hl => ?_
  rw [ite_eq_right (mt (h l).mp (mem_erase.mp hl).1)]

lemma cut_expand (v u : Fin k → Fin n) :
    cut v u = ∑ σ : Perm (Fin k), C (sgn σ) * ∏ i, X (v (σ i),u i) := by
  rw [cut,Matrix.det_apply']
  simp [sgn,gen]

lemma root_cut (v u : Fin k → Fin n) (hv : Function.Injective v)
    (i j : Fin n) (a : Fin k) (ha : v a = j) :
    root i j (cut v u) = cut (fun l => if v l = j then i else v l) u := by
  subst j
  rw [cut_expand,root_sum,cut_expand]
  refine sum_congr rfl fun π _ => ?_
  rw [root_mul,root_C,zero_mul,zero_add]
  congr 1
  apply root_prod _ _ _ _ (π.symm a)
  intro l; exact hv.eq_iff.trans π.eq_symm_apply.symm

lemma root_no (v u : Fin k → Fin n) (i j : Fin n) (h : ∀ a, v a ≠ j) :
    root i j (cut v u) = 0 := by
  rw [cut_expand,root_sum]
  exact sum_eq_zero fun π _ => by
    rw [root_mul,root_C,zero_mul,root_absent _ _ _ _ _ (fun l _ => h (π l)),mul_zero,add_zero]

lemma cut_zero_row (v u : Fin k → Fin n) (h : ¬Function.Injective v) : cut v u = 0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,e,g⟩ := h
  exact Matrix.det_zero_of_row_eq g (by funext t; simp [e])

lemma cut_zero_col (v u : Fin k → Fin n) (h : ¬Function.Injective u) : cut v u = 0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,e,g⟩ := h
  exact Matrix.det_zero_of_column_eq g (by intro t; simp [e])

lemma root_headD (hk : k ≤ n) (i j : Fin n) (hij : i ≤ j) :
    root i j (headD n k) = (if i = j then C (if i.val < k then 1 else 0) else 0) * headD n k := by
  rw [headD,dite_eq_left hk]
  by_cases hj : j.val < k
  · rw [root_cut _ _ (Fin.castLE_injective hk) i j ⟨j,hj⟩ rfl]
    by_cases h : i = j
    · subst i
      have he : (fun l : Fin k => if Fin.castLE hk l = j then j else Fin.castLE hk l) =
          Fin.castLE hk := by funext l; split <;> simp_all
      rw [he,ite_eq_left rfl,ite_eq_left hj,map_one,one_mul]
    · rw [ite_eq_right h,zero_mul]
      apply cut_zero_row
      intro he
      have hi : i.val < k := lt_of_le_of_lt hij hj
      have hn : (⟨i,hi⟩ : Fin k) = ⟨j,hj⟩ := he (by
        change (if i=j then i else i) = if j=j then i else j
        simp)
      exact h (Fin.ext (congrArg (fun w : Fin k => w.val) hn))
  · rw [root_no _ _ i j (fun a ha => hj (by rw [←ha]; exact a.isLt))]
    by_cases h : i = j
    · subst i; simp [hj]
    · simp [h]
