import Schaper.Depth
/-! # Matching the first row and first column of an arbitrary flag product
The coefficient extraction for psi adapts AlonTarsiConstants/Transport.lean
by Nils Juenemann (Apache 2.0).
-/
open Finset MvPolynomial Equiv AlonTarsiConstants Rect
open scoped Nat
noncomputable section
namespace Schaper

variable {n k : ℕ}
lemma cut_links (v u : Fin k → Fin n) :
    cut v u = ∑ π : Perm (Fin k), monomial (links v u π) (sgn π) := by
  rw [cut,←Matrix.det_transpose,Matrix.det_apply']
  refine sum_congr rfl fun π _ => ?_
  simp [links,arm,monomial_sum_index,gen,X,sgn]

lemma first_head {M : Table (n+1)} (h : (headD (n+1) (k+1)).coeff M ≠ 0) :
    ∑ i, M (0,i) = 1 ∧ ∑ j, M (j,0) = 1 := by
  by_cases g : k+1 ≤ n+1
  · rw [headD,dite_eq_left g,cut_links,coeff_sum] at h
    obtain ⟨π,_,hπ⟩ := exists_ne_zero_of_sum_ne_zero h
    have he : links (Fin.castLE g) (Fin.castLE g) π = M := by
      by_contra he; simp [coeff_monomial,he] at hπ
    rw [←he]
    have hz (i : Fin (k+1)) : Fin.castLE g i = 0 ↔ i=0 := by
      rw [←Fin.castLE_zero g,(Fin.castLE_injective g).eq_iff]
    simp only [links,arm,Finsupp.finsetSum_apply,Finsupp.single_apply,Prod.mk.injEq,hz]
    constructor
    · rw [sum_comm]
      simp only [ite_and]
      simp
    · rw [sum_comm]
      simp only [ite_and,Fintype.sum_ite_eq,←π.eq_symm_apply];simp
  · simp [headD,g] at h

lemma first_flag {M : Table (n+1)} {xs : List ℕ}
    (h : (flag (n+1) (xs.map Nat.succ)).coeff M ≠ 0) :
    ∑ i, M (0,i) = xs.length ∧ ∑ j, M (j,0) = xs.length := by
  induction xs generalizing M with
  | nil =>
    rw [List.map_nil,flag_nil,show (1 : ZPoly (n+1)) = monomial 0 1 by
      rw [monomial_zero',map_one],coeff_monomial] at h
    split at h
    · rename_i e; subst M; simp
    · contradiction
  | cons l xs ih =>
    rw [List.map_cons,flag_cons,coeff_mul] at h
    obtain ⟨⟨D,E⟩,hDE,h₁⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨h₂,h₃⟩ := mul_ne_zero_iff.mp h₁
    obtain ⟨q,r⟩ := first_head h₂
    obtain ⟨s,t⟩ := ih h₃
    have e : D + E = M := HasAntidiagonal.mem_antidiagonal.mp hDE
    subst M
    simp only [Finsupp.add_apply,sum_add_distrib,q,r,s,t,List.length_cons,add_comm,and_self]

lemma rank_head (k n : ℕ) :
    psi n (headD (n+1) (k+1)) = sigma n (headD n k) := by
  by_cases g : k ≤ n
  · have h : k+1 ≤ n+1 := Nat.succ_le_succ g
    have d : detX (k+1) = headD (k+1) (k+1) := by rw [head_full]; rfl
    have d' : detX k = headD k k := by rw [head_full]; rfl
    have hx : (psi n).comp (widen h) = (widen h).comp (psi k) := by
      ext w
      obtain ⟨i,j⟩ := w
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [psi,widen,psiVal,show ∀ i : Fin k, Fin.castLE h i.succ = (Fin.castLE g i).succ from fun _ => rfl]
    have hy : (sigma n).comp (widen g) = (widen h).comp (sigma k) := by
      ext w
      obtain ⟨i,j⟩ := w
      simp [sigma,widen,sigmaVal,show ∀ i : Fin k, Fin.castLE h i.succ = (Fin.castLE g i).succ from fun _ => rfl]
    rw [←widen_head h (le_refl _),←widen_head g (le_refl _),←d,←d',
      ←AlgHom.comp_apply,hx,AlgHom.comp_apply,psi_detX,←sigma_detX,
      ←AlgHom.comp_apply,←hy,AlgHom.comp_apply]
  · simp [headD,g]

lemma rank_flag (n : ℕ) (xs : List ℕ) :
    psi n (flag (n+1) (xs.map Nat.succ)) = sigma n (flag n xs) := by
  induction xs with
  | nil => simp
  | cons _ _ ih => rw [List.map_cons,flag_cons,flag_cons,map_mul,map_mul,rank_head,ih]

lemma project {xs : List ℕ} (M : Table (n+1)) (hM : ∑ j, M (0,j) = xs.length) :
    (sigma n (flag n xs)).coeff (M.erase (0,0)) =
    (flag (n+1) (xs.map Nat.succ)).coeff M * (-1)^(∑ j : Fin n, M (0,j.succ)) := by
  rw [←rank_flag]
  set f := flag (n+1) (xs.map Nat.succ)
  conv_lhs => rw [f.as_sum,map_sum,coeff_sum]
  simp only [psi_monomial,coeff_monomial]
  rw [sum_eq_single M]
  · rw [ite_eq_left rfl]
  · intro D hD hDM
    rw [ite_eq_right]
    intro hE
    apply hDM
    have hrow := (first_flag (Finsupp.mem_support_iff.mp hD)).1
    ext w
    by_cases hw : w = (0,0)
    · subst w
      rw [Fin.sum_univ_succ] at hrow hM
      have : ∀ j : Fin n, D (0,j.succ) = M (0,j.succ) := fun j =>
        by simpa [Finsupp.erase_apply] using DFunLike.congr_fun hE (0,j.succ)
      simp only [this] at hrow
      omega
    · simpa only [Finsupp.erase_ne hw] using DFunLike.congr_fun hE w
  · intro h; rw [Finsupp.notMem_support_iff.mp h]; simp

lemma weight_erase (M : Table (n+1)) :
    mfact M = (M (0,0))! * mfact (M.erase (0,0)) := by
  unfold mfact
  rw [←mul_prod_erase _ _ (mem_univ (0,0)),
    ←mul_prod_erase _ (fun w => (M.erase (0,0) w)!) (mem_univ (0,0)),
    Finsupp.erase_same,Nat.factorial_zero,one_mul]
  exact congrArg _ (prod_congr rfl fun w hw => by rw [Finsupp.erase_ne (mem_erase.mp hw).1])

theorem contract_at {xs : List ℕ} (M : Table (n+1))
    (h : (flag (n+1) (xs.map Nat.succ)).coeff M ≠ 0) :
    ∃ s : ℕ, s + M (0,0) = xs.length ∧
     ∃ (v u : Fin s → Fin n) (B : Table n),
      pair M (flag (n+1) (xs.map Nat.succ)) * (-1)^s =
      ((M (0,0))! : ℤ) * ∑ τ, pair (B + links v u τ) (flag n xs) := by
  obtain ⟨r,c⟩ := first_flag h
  let s := ∑ j : Fin n, M (0,j.succ)
  have h0 : s + M (0,0) = xs.length := by rw [Fin.sum_univ_succ,add_comm] at r; exact r
  have he : ∑ j, M.erase (0,0) (0,j) = s := by
    rw [Fin.sum_univ_succ,Finsupp.erase_same,zero_add]
    simp [s]
  have hv : ∑ i, M.erase (0,0) (i,0) = s := by
    rw [Fin.sum_univ_succ,Finsupp.erase_same,zero_add]
    rw [Fin.sum_univ_succ] at c
    simp only [Finsupp.erase_apply,Prod.mk.injEq,Fin.succ_ne_zero,false_and,ite_false]
    omega
  obtain ⟨v,u,B,H⟩ := border_lists _ Finsupp.erase_same he hv
  refine ⟨s,h0,v,u,B,?_⟩
  rw [←route_pair,←H,pair,pair,project M r,weight_erase M,Nat.cast_mul]
  dsimp [s]; ring
end Schaper
end
