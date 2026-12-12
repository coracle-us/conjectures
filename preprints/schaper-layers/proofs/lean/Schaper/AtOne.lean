import Schaper.Flag
/-! # Minor tests at the identity by a signed permutation recurrence -/
open Finset MvPolynomial Equiv AlonTarsiConstants Rect
open scoped Nat
noncomputable section
namespace Schaper

variable {n k : ℕ} {P : ZPoly n} {w : Fin n → ℤ}
def probe (P Q : ZPoly n) := fis Q (translate 1 P)

lemma root_fis (i j : Fin n) (Q R : ZPoly n) :
    fis Q (root j i R) = fis (root i j Q) R := by
  rw [root,root,fis_sum_left,fis_sum_right]
  refine sum_congr rfl fun l _ => ?_
  rw [fis_comm,fis_X_mul,fis_X_mul,fis_comm]

lemma translate_root (i j : Fin n) (P : ZPoly n) :
    translate 1 (root j i P) = root j i (translate 1 P) + pderiv (i,j) (translate 1 P) := by
  simp only [translate,root,sh_deriv,map_sum,map_mul]
  have hs (l : Fin n) : sh (fun x : Cell n => (1 : Square n) x.1 x.2) (X (j,l)) =
    X (j,l) + if j=l then 1 else 0 := by
    rw [sh,aeval_X,Matrix.one_apply,apply_ite C,map_zero,map_one]
  simp only [hs,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq]

lemma root_probe (hp : Semi P w) (i j : Fin n) (h : j ≤ i) (Q : ZPoly n) :
    probe P (X (i,j) * Q) =
    (if j=i then w j else 0) * probe P Q - probe P (root i j Q) := by
  have e := congrArg (fis Q) (translate_root i j P)
  rw [hp.lie j i h,map_mul,fis_add_right,root_fis] at e
  rw [probe,fis_X_mul,probe,probe]
  by_cases hj : j=i
  · rw [ite_eq_left hj] at e ⊢
    have he (b : ℤ) : translate (1 : Square n) (C b) = C b := by simp [translate,sh]
    rw [he,fis_C_mul_right] at e
    exact eq_sub_of_add_eq' e.symm
  · rw [ite_eq_right hj,map_zero,zero_mul,fis_zero_right] at e
    rw [ite_eq_right hj,zero_mul]
    exact eq_sub_of_add_eq' e.symm

lemma probe_X (hp : Semi P w) (i j : Fin n) (h : j ≤ i) :
    probe P (X (i,j)) = if i=j then w i else 0 := by
  have h1 : probe P 1 = 1 := by
    rw [probe, show (1 : ZPoly n) = monomial 0 1 by rw [monomial_zero',map_one],fis_monomial,
       ←constantCoeff_eq,←eval_zero]
    have he := translated (1 : Square n) 0 P
    rw [zero_add,hp.unit] at he
    change eval 0 (translate 1 P) = 1 at he
    rw [he]; simp [mfact]
  have H := root_probe hp i j h 1
  rw [mul_one,h1,mul_one,show root i j 1 = 0 by simp [root],
    show probe P 0 = 0 by rw [probe,fis_zero_left],sub_zero] at H
  by_cases e : i=j <;> simp_all [Ne.symm]

def trMap : ZPoly n →ₐ[ℤ] ZPoly n :=
  lsubst fun u v : Cell n => if u.swap = v then 1 else 0
lemma tr_X (i j : Fin n) : trMap (X (i,j)) = X (j,i) := by
  rw [trMap,lsubst_X]
  simp [apply_ite C]
lemma tr_ev (A : Square n) (Q : ZPoly n) : atM A (trMap Q) = atM A.transpose Q := by
  induction Q using MvPolynomial.induction_on with
  | C => simp [trMap,lsubst,atM]
  | add _ _ ha hb => rw [map_add,map_add,ha,hb,map_add]
  | mul_X a i ha =>
    obtain ⟨i,j⟩ := i
    rw [map_mul,map_mul,ha,tr_X,map_mul,atM,atM,eval_X,eval_X]
    rfl
lemma probe_tr (hp : Semi P w) (Q : ZPoly n) : probe P (trMap Q) = probe P Q := by
  rw [probe,probe,trMap,fis_lsubst]
  congr 1
  have he : (fun u v : Cell n => if v.swap = u then (1:ℤ) else 0) =
      (fun u v => if u.swap = v then 1 else 0) := by
    funext u v; apply if_congr _ rfl rfl
    exact Prod.swap_eq_iff_eq_swap.trans eq_comm
  rw [he]
  change trMap _ = _
  apply check_all
  intro A
  rw [tr_ev,translated,translated,←Matrix.transpose_one,←Matrix.transpose_add,hp.symm,
    Matrix.transpose_one]
lemma probe_var (hp : Semi P w) (i j : Fin n) :
    probe P (X (i,j)) = if i=j then w i else 0 := by
  rcases le_total j i with h|h
  · exact probe_X hp _ _ h
  rw [←tr_X,probe_tr hp,probe_X hp _ _ h]
  by_cases g : i=j
  · subst i; simp
  · rw [ite_eq_right g,ite_eq_right (Ne.symm g)]

lemma tr_cut (v u : Fin k → Fin n) : trMap (cut v u) = cut u v := by
  apply check_all
  intro A
  rw [tr_ev,at_cut,at_cut]
  exact Matrix.det_transpose _

def word (v u : Fin k → Fin n) (σ : Perm (Fin k)) : ZPoly n := ∏ i, X (v (σ i),u i)

lemma probe_cut (P : ZPoly n) (v u : Fin k → Fin n) :
    probe P (cut v u) = ∑ σ, sgn σ * probe P (word v u σ) := by
  rw [probe,cut_expand,fis_sum_left]
  exact sum_congr rfl fun _ _ => fis_C_mul_left _ _ _

lemma probe_insert (hp : Semi P w) (v u : Fin (k+1) → Fin n)
    (hv : StrictMono v) (huv : u 0 ≤ v 0)
    (a : Fin (k+1)) (σ : Perm (Fin k)) :
    let τ := Perm.decomposeFin.symm (a,σ)
    sgn τ * probe P (word v u τ) =
    (if u 0 = v 0 then (if a=0 then w (v 0) else 1)
        * (sgn σ * probe P (word (v ∘ Fin.succ) (u ∘ Fin.succ) σ)) else 0) := by
  dsimp only
  let z : Fin k → Fin n := fun i => v (swap 0 a (σ i).succ)
  let y := u ∘ Fin.succ
  have hs : sgn (Perm.decomposeFin.symm (a,σ)) =
      (if a=0 then 1 else -1) * sgn σ := by
    rw [sgn,sgn,Perm.decomposeFin.symm_sign]; split <;> simp
  have hw : word v u (Perm.decomposeFin.symm (a,σ)) =
     X (v a,u 0) * ∏ l, X (z l,y l) := by
    rw [word,Fin.prod_univ_succ]
    simp only [Perm.decomposeFin_symm_apply_zero,Perm.decomposeFin_symm_apply_succ]
    rfl
  have hmin : ∀ i, v 0 ≤ v i := fun i => hv.monotone (Fin.zero_le i)
  rw [hs,hw,root_probe hp _ _ (huv.trans (hmin _))]
  rcases huv.eq_or_lt with e|e
  · rw [ite_eq_left e,e]
    by_cases ha : a=0
    · subst a
      have hn : ∀ i ∈ univ, z i ≠ v 0 := by
        intro i _
        simp only [z,swap_self,refl_apply]
        exact fun H => Fin.succ_ne_zero _ (hv.injective H)
      rw [root_absent _ _ _ _ _ hn]
      simp [word,z,y,probe,fis_zero_left,mul_left_comm]
    · have hne : v 0 ≠ v a := fun H => ha (hv.injective H.symm)
      rw [ite_eq_right ha,ite_eq_right hne]
      have hq : root (v a) (v 0) (∏ i, X (z i,y i)) =
          word (v ∘ Fin.succ) (u ∘ Fin.succ) σ := by
        obtain ⟨j,hj⟩ := Fin.exists_succ_eq_of_ne_zero ha
        have E (l : Fin k) : z l = v 0 ↔ σ l = j := by
          rw [show z l = v (swap 0 a (σ l).succ) from rfl,hv.injective.eq_iff,
            swap_apply_def,ite_eq_right (Fin.succ_ne_zero _),←hj]
          simp
        rw [root_prod _ _ z y (σ.symm j) (fun l => (E l).trans σ.eq_symm_apply.symm)]
        apply prod_congr rfl
        intro l _
        dsimp [Function.comp,y]
        simp only [E]
        by_cases hlj : σ l = j
        · rw [ite_eq_left hlj,hlj,hj]
        · rw [ite_eq_right hlj]
          simp [z,swap_apply_def,←hj,hlj]
      rw [hq,ite_eq_right ha]
      ring
  · have hn : ∀ i ∈ univ, z i ≠ u 0 := fun i _ => (e.trans_le (hmin _)).ne'
    rw [ite_eq_right e.ne,ite_eq_right (e.trans_le (hmin _)).ne,root_absent _ _ _ _ _ hn]
    simp [probe,fis_zero_left]

lemma probe_step (hp : Semi P w) (v u : Fin (k+1) → Fin n) (hv : StrictMono v) (huv : u 0 ≤ v 0) :
    probe P (cut v u) =
    if u 0 = v 0 then (w (v 0) + (k:ℤ)) *
      probe P (cut (v ∘ Fin.succ) (u ∘ Fin.succ)) else 0 := by
  rw [probe_cut,←Equiv.sum_comp Perm.decomposeFin.symm,Fintype.sum_prod_type,probe_cut]
  simp_rw [probe_insert hp v u hv huv]
  by_cases e : u 0 = v 0
  · simp only [e,ite_true,Fin.sum_univ_succ,Fin.succ_ne_zero,ite_false,one_mul,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,add_mul,mul_sum,sum_add_distrib]
  · simp [e]

def eigen (w : Fin n → ℤ) (v : Fin k → Fin n) : ℤ :=
  ∏ i, (w (v i) + ((k-1-i.val:ℕ):ℤ))

lemma probe_diag (hp : Semi P w) (v : Fin k → Fin n) (hv : StrictMono v) :
    probe P (cut v v) = eigen w v := by
  induction k with
  | zero =>
    rw [cut,Matrix.det_fin_zero,eigen,Fintype.prod_empty]
    rw [probe,show (1 : ZPoly n) = monomial 0 1 by rw [monomial_zero',map_one], fis_monomial,
       ←constantCoeff_eq,←eval_zero]
    have he := translated (1 : Square n) 0 P
    rw [zero_add,hp.unit] at he
    change eval 0 (translate 1 P) = 1 at he
    rw [he]; simp [mfact]
  | succ k ih =>
    rw [probe_step hp v v hv le_rfl,ite_eq_left rfl,ih _ (hv.comp Fin.strictMono_succ)]
    conv_rhs => rw [eigen,Fin.prod_univ_succ]
    simp only [eigen, Fin.val_zero,Nat.add_sub_cancel,Nat.sub_zero,Fin.val_succ,
      Function.comp_apply, Nat.sub_sub,Nat.add_comm 1]

lemma probe_off (hp : Semi P w) (v u : Fin k → Fin n) (hv : StrictMono v)
    (hu : StrictMono u) (h : v ≠ u) : probe P (cut v u) = 0 := by
  induction k with
  | zero => exact (h (funext fun i => Fin.elim0 i)).elim
  | succ k ih =>
    rcases lt_trichotomy (u 0) (v 0) with e|e|e
    · rw [probe_step hp _ _ hv e.le,ite_eq_right e.ne]
    · have ht : v ∘ Fin.succ ≠ u ∘ Fin.succ := by
        intro H
        apply h; funext i
        cases i using Fin.cases with
        | zero => exact e.symm
        | succ j => exact congrFun H j
      rw [probe_step hp _ _ hv e.le, ite_eq_left e,
        ih _ _ (hv.comp Fin.strictMono_succ) (hu.comp Fin.strictMono_succ) ht,mul_zero]
    · rw [←probe_tr hp,tr_cut,probe_step hp _ _ hu e.le,ite_eq_right e.ne]

end Schaper
end
