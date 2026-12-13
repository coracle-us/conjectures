import Socle.Exchange
set_option autoImplicit false
noncomputable section
namespace Socle
open Finset Equiv Matrix Flags
variable {r m n t i j k p d h : ℕ}
universe u
variable {R : Type u} [CommRing R] {A B : Grid m}
variable {Y : Matrix (Fin m) (Fin m) R} {a b : Fin m} {s : ℕ}


def route (hk : k+1 ≤ m) (σ : Perm (Fin (k+1))) : Grid m :=
  ∑ i, point (Fin.castLE hk (σ i)) (Fin.castLE hk i) 1

lemma value_route (hk : k+1 ≤ m) (σ : Perm (Fin (k+1))) (Y : Matrix (Fin m) (Fin m) R) :
    value Y (route hk σ) = ∏ i, Y (Fin.castLE hk (σ i)) (Fin.castLE hk i) := by
  unfold route
  generalize (univ : Finset (Fin (k+1))) = S
  induction S using Finset.induction_on with
  | empty => simp [value]
  | @insert a S ha ih => rw [sum_insert ha,value_add,value_point,pow_one,prod_insert ha,ih]

lemma route_scores (hk : k+1 ≤ m) (σ : Perm (Fin (k+1))) :
    area (route hk σ) = k+1 ∧
    first (route hk σ) = 2 * ∑ i : Fin (k+1), i.val ∧
    second (route hk σ) = ∑ i, (σ i).val*i.val := by
  have hh (S : Finset (Fin (k+1))) :
      let T := ∑ i ∈ S, point (Fin.castLE hk (σ i)) (Fin.castLE hk i) 1
      area T = S.card ∧
      first T = ∑ i ∈ S, ((σ i).val+i.val) ∧
      second T = ∑ i ∈ S, (σ i).val*i.val := by
    induction S using Finset.induction_on with
    | empty => simp [area,first,second,score]
    | @insert i S hi ih =>
      dsimp only at ih ⊢
      simp only [sum_insert hi,area_add,first_add,second_add,card_insert_of_notMem hi,
        area_point,first_point,second_point,Fin.val_castLE,mul_one,ih.1,ih.2.1,ih.2.2,
        add_comm 1]
      exact ⟨trivial,trivial,trivial⟩
  obtain ⟨hd,h1,h2⟩ := hh univ
  rw [sum_add_distrib,Equiv.sum_comp σ (fun i => i.val),←two_mul] at h1
  exact ⟨by simpa [route] using hd,h1,h2⟩

lemma reverse_strict (σ : Perm (Fin (k+1))) (hn : σ ≠ Fin.revPerm) :
    (∑ i : Fin (k+1), (Fin.revPerm i).val*i.val) < ∑ i, (σ i).val*i.val := by
  have hv (i : Fin (k+1)) : (Fin.revPerm i).val + i.val = k := by
    rw [Fin.revPerm_apply,Fin.val_rev]
    omega
  have h1 : (∑ i, 2*((σ i).val*(Fin.revPerm i).val)) <
      ∑ i, ((σ i).val^2 + (Fin.revPerm i).val^2) := by
    apply sum_lt_sum
    · intro i _
      nlinarith [sq_nonneg ((σ i).val : ℤ),sq_nonneg (((σ i).val : ℤ) - (Fin.revPerm i).val)]
    have hex : ∃ i, σ i ≠ Fin.revPerm i := by
      by_contra! h
      exact hn (Equiv.ext h)
    obtain ⟨i,hi⟩ := hex
    refine ⟨i,mem_univ _,?_⟩
    have hne : ((σ i).val : ℤ) ≠ (Fin.revPerm i).val := by omega
    have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    zify
    nlinarith
  rw [←mul_sum,sum_add_distrib,Equiv.sum_comp σ (fun i => i.val^2),
    Equiv.sum_comp (Fin.revPerm (n:=k+1)) (fun i => i.val^2)] at h1
  have he (τ : Perm (Fin (k+1))) :
      (∑ i, (τ i).val * (Fin.revPerm i).val) + (∑ i, (τ i).val * i.val) =
      (∑ i : Fin (k+1), i.val) * k := by
    rw [←sum_add_distrib,←Equiv.sum_comp τ (fun i => i.val),sum_mul]
    apply sum_congr rfl
    intro i _
    rw [←mul_add,hv]
  have hr := he Fin.revPerm
  simp only [←sq] at hr
  rw [Equiv.sum_comp (Fin.revPerm (n:=k+1)) (fun i => i.val^2)] at hr
  have hs := he σ
  omega

lemma route_le (hk : k+1 ≤ m)
    (h : ∀ a b : Fin m, a.val+b.val = k → 0 < A a b) :
    route hk Fin.revPerm ≤ A := by
  intro a b
  by_cases hb : b.val < k+1
  · let j : Fin (k+1) := ⟨b.val,hb⟩
    have he : Fin.castLE hk j = b := rfl
    simp only [route,Finset.sum_apply,point,oneRow]
    rw [sum_eq_single_of_mem j (mem_univ j)]
    · rw [he]
      split_ifs
      · apply h
        subst a
        simp only [Fin.val_castLE,Fin.revPerm_apply,Fin.val_rev,j]
        omega
      all_goals exact Nat.zero_le _
    · intro i _ hi
      have hn : Fin.castLE hk i ≠ b := by rw [←he]; exact fun hi' => hi (Fin.castLE_inj.mp hi')
      simp [hn]
  · have hn (i : Fin (k+1)) : Fin.castLE hk i ≠ b := fun he =>
      hb (by rw [←he,Fin.val_castLE]; exact i.isLt)
    simp [route,Finset.sum_apply,point,oneRow,hn]

end Socle
