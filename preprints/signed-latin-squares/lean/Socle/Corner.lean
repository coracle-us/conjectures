import Socle.Density
set_option autoImplicit false
noncomputable section
namespace Socle
open Finset Equiv Matrix Flags
variable {r m n t i j k p d h : ℕ}

variable {X : Grid m}

lemma opp_area (h : Binary X) : area (opposite X) + area X = m*m := by
  unfold area
  rw [←sum_add_distrib]
  have he (i : Fin m) : ∑ j, opposite X i j + ∑ j, X i j = m := by
    rw [←Equiv.sum_comp Fin.revPerm (X i),←sum_add_distrib]
    have hh (j : Fin m) : opposite X i j + X i (Fin.revPerm j) = 1 :=
      Nat.sub_add_cancel (h i j.rev)
    simp only [hh,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  simp [he]

lemma opp_col (h : Binary X) (hc : Ordered (tr X)) : Ordered (tr (opposite X)) := by
  intro i k hk t
  have e (a : Fin m) : pref (tr (opposite X)) a t + pref (tr X) a.rev t =
      ∑ b : Fin m, if b.val < t then 1 else 0 := by
    rw [pref,pref,←sum_add_distrib]
    apply sum_congr rfl
    intro b _
    simp only [tr_apply,opposite]
    split
    · exact Nat.sub_add_cancel (h _ _)
    · simp
  have := hc _ _ (Fin.rev_le_rev.mpr hk) t
  have eq := (e i).trans (e k).symm
  omega

lemma opp_later (h : Binary X) (hr : Ordered X) : Later (opposite X) := by
  intro a b hab s
  have he (i : Fin m) : tail (opposite X) i s + pref X i (m-s) =
      ∑ j : Fin m, if j.val < s then 0 else 1 := by
    rw [tail,pref]
    conv => lhs; rhs; rw [←Equiv.sum_comp Fin.revPerm]
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp only [opposite,Fin.revPerm_apply]
    have := h i j.rev
    rw [Fin.val_rev]
    split_ifs <;> omega
  have := hr a b hab (m-s)
  have eq := (he a).trans (he b).symm
  omega

/-- There is no constant-margin hypothesis. -/
theorem corner (h : Binary X) (hr : Ordered X) (hc : Ordered (tr X)) (a b : Fin m)
    (hab : (a.val+b.val)*m < area X) : X a b = 1 := by
  by_contra hn
  have hs : Binary (opposite X) := fun _ _ => Nat.sub_le _ _
  have ho := opp_col h hc
  have hh := wedge hs (opp_later h hr) ho (show 1 ≤ a.val+1 by omega)
    (show a.val+1 ≤ m by omega)
  have he := column_step (opposite X) 0 (a.val+1)
  rw [profile_left,zero_add] at he
  have hm : b.rev.val < tall (opposite X) 1 (a.val+1) := by
    rw [is_tall ho,pref_succ _ _ a.isLt,tr_apply]
    simp only [opposite,Fin.rev_rev]
    change 1 ≤ pref (tr (opposite X)) b.rev a.val + (1-X a b)
    have := h a b
    omega
  rw [Fin.val_rev] at hm
  have hz : (m:ℤ) - b.val ≤ (tall (opposite X) 1 (a.val+1):ℤ) := by omega
  have hz' : (m:ℤ) - b.val - (a.val+1) ≤ profile (opposite X) 1 (a.val+1) := by omega
  have ha : (area (opposite X):ℤ) + area X = (m:ℤ)*m := by exact_mod_cast opp_area h
  have ha' : ((a.val:ℤ)+b.val)*m < area X := by exact_mod_cast hab
  push_cast at hh
  linarith [mul_le_mul_of_nonneg_left hz' (show 0 ≤ (m:ℤ) by positivity)]

end Socle
