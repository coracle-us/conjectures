import Flags.Maximum
import Flags.Height
set_option autoImplicit false
noncomputable section
namespace Flags
open Finset Equiv Matrix
variable {r m t i j : ℕ}

variable {X : Grid m}

theorem height_bound (h : Regular r X) (hr : Ordered X) (hc : Ordered (tr X))
    (hj : j ≤ r) (ht : t ≤ m) : profile X j t ≤ inside j r :=
  bounded (profile X) (fun b _ => profile_left _ b) (fun _ hb => profile_right h hb)
    (fun a _ => profile_bottom _ a) (fun _ ha => profile_top h ha)
    (fun a _ _ hb => local_bound h hr hc a hb) hj ht

theorem width (h : Regular r X) (hr : Ordered X) (hc : Ordered (tr X))
    (a b : Fin m) (hab : X a b ≠ 0) : b.val < a.val + r := by
  have ha : X a b ≤ r := by
    simpa only [h.row] using (single_le_sum (f:=fun j => X a j)
      (s:=univ) (fun _ _ => Nat.zero_le _) (mem_univ b))
  have hh := height_bound h hr hc (show 1 ≤ r by omega) (show a.val+1 ≤ m by omega)
  have he := column_step X 0 (a.val+1)
  rw [profile_left,zero_add] at he
  have hm : b.val < tall X 1 (a.val+1) := by
    rw [is_tall hc,pref_succ _ _ a.isLt,tr_apply]
    change 1 ≤ pref (tr X) b a.val + X a b
    omega
  simp [inside] at hh
  omega

def opposite (X : Grid m) : Grid m := fun i j => 1-X i j.rev

lemma Regular.opposite {X : Grid m} (h : Regular r X) :
    Regular (m-r) (Flags.opposite X) := by
  refine ⟨fun _ _ => Nat.sub_le _ _,?_,?_⟩
  · intro i
    have hh : (∑ j, Flags.opposite X i j) + r = m := by
      conv => lhs; rhs; rw [←h.row i,←Equiv.sum_comp Fin.revPerm (X i)]
      rw [←sum_add_distrib]
      have hu (j : Fin m) : Flags.opposite X i j + X i (Fin.revPerm j) = 1 := by
        simp only [Flags.opposite,Fin.revPerm_apply]
        exact Nat.sub_add_cancel (h.small _ _)
      simp only [hu,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,mul_one]
    omega
  · intro j
    have hh : (∑ i, Flags.opposite X i j) + r = m := by
      conv => lhs; rhs; rw [←h.col j.rev]
      rw [←sum_add_distrib]
      have hu (i : Fin m) : Flags.opposite X i j + X i j.rev = 1 :=
        Nat.sub_add_cancel (h.small _ _)
      simp [hu]
    omega

lemma Ordered.opp_col (h : Regular r X) (hc : Ordered (tr X)) : Ordered (tr (opposite X)) := by
  intro i k hk t
  have e (a : Fin m) : pref (tr (opposite X)) a t + pref (tr X) a.rev t =
      ∑ b : Fin m, if b.val < t then 1 else 0 := by
    rw [pref,pref,←sum_add_distrib]
    apply sum_congr rfl
    intro b _
    simp only [tr_apply,opposite]
    split
    · exact Nat.sub_add_cancel (h.small _ _)
    · simp
  have := hc _ _ (Fin.rev_le_rev.mpr hk) t
  have eq := (e i).trans (e k).symm
  omega

lemma Ordered.opp_row (h : Regular r X) (hr : Ordered X) : Ordered (opposite X) := by
  intro i k hk t
  have e (a : Fin m) : pref (opposite X) a t + r =
      pref X a (m-t) + ∑ b : Fin m, if b.val < t then 1 else 0 := by
    conv => lhs; rhs; rw [←h.row a,←Equiv.sum_comp Fin.revPerm (X a)]
    conv => rhs; lhs; rw [pref,←Equiv.sum_comp Fin.revPerm]
    rw [pref,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro b _
    simp only [opposite,Fin.revPerm_apply]
    have := h.small a b.rev
    have hb := Fin.val_rev b
    split_ifs <;> omega
  have := hr i k hk (m-t)
  have hi := e i
  have hk' := e k
  omega

theorem triangle (h : Regular r X) (hr : Ordered X) (hc : Ordered (tr X))
    (a b : Fin m) (hab : a.val+b.val < r) : X a b = 1 := by
  by_contra hn
  have hu : opposite X a b.rev ≠ 0 := by
    simp only [opposite,Fin.rev_rev]
    have := h.small a b
    omega
  have hw := width h.opposite (Ordered.opp_row h hr) (Ordered.opp_col h hc) a b.rev hu
  rw [Fin.val_rev] at hw
  have hl : r ≤ m := by
    rw [← h.row a]
    simpa using (sum_le_sum (s:=univ) (fun j _ => h.small a j))
  omega

end Flags
