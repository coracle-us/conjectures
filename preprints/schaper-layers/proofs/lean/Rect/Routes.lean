/-
Copyright (c) 2026. Released under Apache 2.0, see LICENSE.
-/
import Rect.Arms

/-!
# A labeled permanent at a corner

Match the incidence lists in the first row and column. The transposition
convention for deleting one label agrees with Perm.decomposeFin.
-/

open Finset MvPolynomial Equiv AlonTarsiConstants
noncomputable section
namespace Rect

variable {m n : ℕ}

def dropAt (u : Fin (n+1) → Fin m) (a : Fin (n+1)) (j : Fin n) :=
  u (Equiv.swap 0 a j.succ)

lemma horiz_remove (u : Fin (n+1) → Fin m) (a : Fin (n+1)) :
    horiz u = horiz (dropAt u a) + Finsupp.single (0,(u a).succ) 1 := by
  unfold horiz arm
  rw [← Equiv.sum_comp (Equiv.swap 0 a),Fin.sum_univ_succ,add_comm (Finsupp.single _ (1 : ℕ))]
  simp [dropAt]

lemma pair_horiz (u : Fin (n+1) → Fin m) (D : Table (m+1)) (P : ZPoly (m+1))
    (j : Fin m) (hd : D (0,j.succ) = 0) :
    pair (D + horiz u) (X (0,j.succ) * P) =
      ∑ a, if u a = j then pair (D + horiz (dropAt u a)) P else 0 := by
  rw [pair_var, Finsupp.add_apply,hd,zero_add]
  have he : horiz u (0,j.succ) = ∑ a, if u a = j then (1 : ℕ) else 0 := by
    simp [horiz,arm,Finsupp.finsetSum_apply,Finsupp.single_apply]
  rw [he,Nat.cast_sum,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : u a = j
  · subst j
    rw [horiz_remove u a,←add_assoc,add_tsub_cancel_right]
    simp
  · simp [ha]

lemma split_pair (v u : Fin (n+1) → Fin m) (B : Table m) (P : ZPoly m) :
    pair (inside B + vert v + horiz u) (sigma m P) =
    ∑ a, pair (inside B + vert (v ∘ Fin.succ) + horiz (dropAt u a))
      (sigma m (pderiv (v 0,u a) P)) := by
  have hs : vert v = Finsupp.single ((v 0).succ,0) 1 + vert (v ∘ Fin.succ) := by
    rw [vert,arm,Fin.sum_univ_succ]; rfl
  let D := inside B + vert (v ∘ Fin.succ)
  have hz : ∀ j : Fin m, D (0,j.succ) = 0 := by
    intro j
    simp [D,inside,vert,arm]
  rw [hs,show inside B + (Finsupp.single ((v 0).succ,0) 1 + vert (v ∘ Fin.succ)) + horiz u =
    D + horiz u + Finsupp.single ((v 0).succ,0) 1 by unfold D; ac_rfl,
    pair_diff,vert_diff]
  have H : ∀ f : Fin m → ZPoly (m+1), pair (D + horiz u) (∑ j, f j) =
      ∑ j, pair (D + horiz u) (f j) := by intro f; rw [pair,coeff_sum,mul_sum]; rfl
  rw [H]
  simp_rw [fun j => pair_horiz u D (sigma m (pderiv (v 0,j) P)) j (hz j)]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_ite_eq]

lemma links_succ (v u : Fin (n+1) → Fin m) (a : Fin (n+1)) (π : Perm (Fin n)) :
    links v u (Perm.decomposeFin.symm (a,π)) =
      links (v ∘ Fin.succ) (dropAt u a) π + Finsupp.single (v 0,u a) 1 := by
  rw [links, arm,Fin.sum_univ_succ, add_comm]
  simp only [Perm.decomposeFin_symm_apply_zero,Perm.decomposeFin_symm_apply_succ]
  rfl

theorem route_pair (v u : Fin n → Fin m) (B : Table m) (P : ZPoly m) :
    pair (inside B + vert v + horiz u) (sigma m P) =
      ∑ τ, pair (B + links v u τ) P := by
  induction n generalizing P with
  | zero =>
    simp [links,horiz,vert,arm,inside_pair]
  | succ n ih =>
    rw [split_pair,←Equiv.sum_comp Perm.decomposeFin.symm,Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [ih]
    refine sum_congr rfl fun π _ => ?_
    rw [links_succ,←add_assoc,pair_diff]

lemma list_of_counts (f : Fin m → ℕ) (h : ∑ i, f i = n) :
    ∃ v : Fin n → Fin m, ∀ i, ∑ a, (if v a = i then (1 : ℕ) else 0) = f i := by
  let e : Fin n ≃ Σ i, Fin (f i) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma,h])).symm
  refine ⟨fun a => (e a).1, fun i => ?_⟩
  rw [← Equiv.sum_comp e.symm]
  rw [Fintype.sum_sigma]
  simp

lemma border_lists (M : Table (m+1)) (hc : M (0,0) = 0)
    (hr : ∑ j, M (0,j) = n) (hv : ∑ i, M (i,0) = n) :
    ∃ (v u : Fin n → Fin m) (B : Table m), M = inside B + vert v + horiz u := by
  rw [Fin.sum_univ_succ,hc,zero_add] at hr hv
  obtain ⟨v,vh⟩ := list_of_counts _ hv
  obtain ⟨u,uh⟩ := list_of_counts _ hr
  refine ⟨v,u,Finsupp.equivFunOnFinite.symm (fun w : Cell m => M (w.1.succ,w.2.succ)),?_⟩
  ext ⟨i,j⟩
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [inside,vert,horiz,arm,Finsupp.single_apply,hc,uh,vh]

/-- Contraction at a zero. Nonzero corner factorials are unnecessary here. -/
theorem zero_routes (M : Table (m+1)) (hc : M (0,0) = 0)
    (hne : (detX (m+1) ^ n).coeff M ≠ 0) :
    ∃ (v u : Fin n → Fin m) (B : Table m),
      signed n M * (-1)^n = ∑ τ, signed n (B + links v u τ) := by
  have hr := coeff_detX_pow_rowSum hne 0
  obtain ⟨v,u,B,hB⟩ := border_lists M hc hr (coeff_detX_pow_colSum hne 0)
  refine ⟨v,u,B,?_⟩
  have hsig : sigma m (detX m ^ n) = psi m (detX (m+1) ^ n) := by
    rw [map_pow,map_pow,sigma_detX,psi_detX]
  have H := route_pair v u B (detX m ^ n)
  have he : M.erase (0,0) = M := Finsupp.erase_of_notMem_support (by simpa using hc)
  have Hc := coeff_psi_detX_pow M hr
  rw [Fin.sum_univ_succ,hc,zero_add] at hr
  rw [hr,he] at Hc
  rw [←hB,hsig,pair,Hc,← mul_assoc] at H
  exact H

end Rect
end
