import Flags.Grid
set_option autoImplicit false
noncomputable section
namespace Flags
open Finset Equiv Matrix
variable {r m t i j : ℕ}

variable {X : Grid m}

lemma step (h : Regular r X) (hc : Ordered (tr X)) (j : ℕ) (ht : t < m) :
    trunc X j (t+1) + pref X ⟨t,ht⟩ (tall X j t) = trunc X j t + r := by
  conv => rhs; rw [← h.row ⟨t,ht⟩]
  rw [trunc,trunc,pref,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro k _
  simp only [pref_succ _ _ ht,tr_apply,is_tall hc]
  have := h.small ⟨t,ht⟩ k
  split <;> omega

lemma step' (h : Regular r X) (hc : Ordered (tr X)) (j : ℕ) (ht : t < m) :
    trunc X j (t+1) + pref X ⟨t,ht⟩ (tall X (j+1) (t+1)) = trunc X j t + r := by
  rw [←step h hc j ht]
  congr 1
  apply sum_congr rfl
  intro k _
  simp only [is_tall hc,pref_succ _ _ ht,tr_apply]
  have := h.small ⟨t,ht⟩ k
  split_ifs <;> omega

def profile (X : Grid m) (j t : ℕ) : ℤ := (trunc X j t : ℤ) - (j:ℤ)*t

lemma column_step (X : Grid m) (j t : ℕ) :
    profile X (j+1) t = profile X j t + tall X (j+1) t - t := by
  simp only [profile,taller,Nat.cast_add,Nat.cast_one]
  ring

lemma row_step (h : Regular r X) (hc : Ordered (tr X)) (j : ℕ) (ht : t < m) :
    profile X j (t+1) = profile X j t + r - j - pref X ⟨t,ht⟩ (tall X j t) := by
  have hq := step h hc j ht
  simp only [profile,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
  omega

lemma row_step' (h : Regular r X) (hc : Ordered (tr X)) (j : ℕ) (ht : t < m) :
    profile X j (t+1) = profile X j t + r - j - pref X ⟨t,ht⟩ (tall X (j+1) (t+1)) := by
  have hq := step' h hc j ht
  simp only [profile,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
  omega

lemma local_bound (h : Regular r X) (hr : Ordered X) (hc : Ordered (tr X)) (j : ℕ)
    (ht : t+1 < m) :
    2*profile X (j+1) (t+1) ≤ max
      (profile X (j+1) t + profile X (j+1) (t+2))
      (2 + profile X j t + profile X (j+2) (t+2)) := by
  have ht' : t < m := by omega
  have h1 := row_step h hc (j+1) ht'
  have h2 := row_step' h hc (j+1) ht
  have h3 := column_step X j t
  have h4 := column_step X (j+1) (t+2)
  have h5 := hr ⟨t,ht'⟩ ⟨t+1,ht⟩ (by simp) (tall X (j+2) (t+2))
  have h6 := pref_slope h ⟨t,ht'⟩ (tall X (j+1) t) (tall X (j+2) (t+2))
  simp only [show t+1+1=t+2 from rfl,show j+1+1=j+2 from rfl] at h2 h4
  rw [le_max_iff]
  omega

lemma profile_left (X : Grid m) (t : ℕ) : profile X 0 t = 0 := by
  simp [profile,trunc]
lemma profile_bottom (X : Grid m) (j : ℕ) : profile X j 0 = 0 := by
  simp [profile,trunc,pref_zero]
lemma profile_right (h : Regular r X) (ht : t ≤ m) : profile X r t = 0 := by
  simp [profile,trunc_total h t ht,mul_comm]
lemma profile_top (h : Regular r X) (hj : j ≤ r) : profile X j m = 0 := by
  simp only [profile,trunc,fun k => pref_full h.flip k le_rfl,min_eq_left hj,sum_const,
    smul_eq_mul,card_univ,Fintype.card_fin]
  simp [mul_comm]

end Flags
