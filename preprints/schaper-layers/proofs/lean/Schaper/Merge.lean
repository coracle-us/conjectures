import Schaper.Layers
/-! # Merging the longest run into the next one at unit cost -/
open Finset MvPolynomial Equiv AlonTarsiConstants Rect
open scoped Nat
noncomputable section
namespace Schaper

variable {l : List ℕ}

variable {p a b d m k : ℕ}

lemma clear_cut_last (v u : Fin k → Fin (m+1)) (h : ∀ i, v i ≠ Fin.last m) :
    pderiv (Fin.last m,Fin.last m) (cut v u) = 0 := by
  rw [cut_expand,map_sum]
  refine sum_eq_zero fun σ _ => ?_
  rw [pderiv_mul,pderiv_C,zero_mul,zero_add]
  suffices H : ∀ S : Finset (Fin k),
      pderiv (Fin.last m,Fin.last m) (∏ i ∈ S, X (v (σ i),u i) : ZPoly (m+1)) = 0 by
    rw [H,mul_zero]
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,pderiv_mul,ih,pderiv_X_of_ne (fun e => h (σ i) (congrArg Prod.fst e))]
    simp

lemma last_clear (hk : k ≤ m) :
    pderiv (Fin.last m,Fin.last m) (headD (m+1) k) = 0 := by
  rw [headD,dite_eq_left (by omega : k ≤ m+1)]
  apply clear_cut_last
  intro i he
  have hh := congrArg Fin.val he
  simp at hh;omega

lemma diff_last (m : ℕ) :
    pderiv (Fin.last m,Fin.last m) (headD (m+1) (m+1)) = headD (m+1) m := by
  have hc (j : Fin (m+1)) :
      pderiv (Fin.last m,Fin.last m)
        (((gen (m+1)).submatrix (Fin.last m).succAbove j.succAbove).det) = 0 :=
    clear_cut_last _ _ (Fin.succAbove_ne _)
  rw [head_full,Matrix.det_succ_row _ (Fin.last m),map_sum,sum_eq_single (Fin.last m)]
  · rw [show (-1 : ZPoly (m+1))^(↑(Fin.last m)+↑(Fin.last m):ℕ) = 1 by
          rw [←two_mul,pow_mul];simp,
        one_mul,pderiv_mul,hc,mul_zero,add_zero]
    change pderiv (Fin.last m,Fin.last m) (X (Fin.last m,Fin.last m)) * _ = _
    rw [pderiv_X_self,one_mul,headD,dite_eq_left (Nat.le_succ m),Fin.succAbove_last]
    rfl
  · intro j _ hj
    rw [pderiv_mul,hc,mul_zero,add_zero,pderiv_mul,pderiv_pow]
    have hn : pderiv (Fin.last m,Fin.last m) ((gen (m+1)) (Fin.last m) j) = 0 :=
      pderiv_X_of_ne (fun e => hj (congrArg Prod.snd e))
    simp [hn]
  · simp

lemma last_free (hg : ∀ k ∈ l, k ≤ m) :
    pderiv (Fin.last m,Fin.last m) (flag (m+1) l) = 0 := by
  induction l with
  | nil => simp
  | cons k s ih =>
    rw [flag_cons,pderiv_mul,last_clear (hg k (by simp)),ih (fun j hj => hg j (by simp [hj]))]
    simp

variable [hp : Fact p.Prime]

lemma lower_run {Q : ZPoly (m+1)}
    (hq : pderiv (Fin.last m,Fin.last m) Q = 0) (ha : a < p)
    (h : Depth p d (headD (m+1) (m+1)^a * Q)) :
    Depth p d (headD (m+1) m ^ a * Q) := by
  induction a generalizing Q with
  | zero => simpa using h
  | succ a ih =>
    have hh := h.diff (Fin.last m,Fin.last m)
    rw [pderiv_mul,hq,pderiv_pow,diff_last,Nat.add_sub_cancel,mul_zero,add_zero,
      mul_assoc,mul_assoc] at hh
    have hc : Depth p d (headD (m+1) (m+1)^a * (headD (m+1) m * Q)) := by
      intro M
      have hd := hh M
      rw [pair,←map_natCast (C (σ:=Cell (m+1)) (R:=ℤ)),coeff_C_mul,mul_left_comm] at hd
      have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp.out)
      refine pp.pow_dvd_of_dvd_mul_left _ ?_ hd
      rw [Int.natCast_dvd_natCast]
      exact Nat.not_dvd_of_pos_of_lt (by omega) ha
    rw [pow_succ,mul_assoc]
    refine ih ?_ (by omega) hc
    rw [pderiv_mul,hq,last_clear le_rfl]; simp

theorem merge_run (hg : ∀ k ∈ l, k ≤ m) (ha : a < p)
    (h : Bound p d (run a (m+1) ++ l)) :
    Bound p d (run a m ++ l) := by
  apply Bound.of_at (n:=m+1)
  · intro k hk
    rcases List.mem_append.mp hk with hk|hk
    · have := (List.mem_replicate.mp hk).2; omega
    · have := hg k hk;omega
  have H := h (m+1)
  simp only [run,flag_append,flag_const] at H ⊢
  exact lower_run (last_free hg) ha H

end Schaper
end
