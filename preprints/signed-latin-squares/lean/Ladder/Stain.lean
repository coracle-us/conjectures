import Ladder.Lead
set_option autoImplicit false
noncomputable section
namespace Ladder
open Finset Equiv Matrix Flags Socle
variable {r m n t i j k p d h q b a z e : ℕ}
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
variable {A B : Grid m} {w : R} {Y : Matrix (Fin m) (Fin m) R}
variable {F : R →ₗ[K] K} {l u v c : Fin m} {x y : Fin m → ℕ} {W : Grid m}

lemma back_apply (k i j : Fin m) : back k i j = if i.val+j.val = k.val then 1 else 0 := by
  by_cases hb : j.val < k.val+1
  · let l : Fin (k.val+1) := ⟨j.val,hb⟩
    have he : Fin.castLE k.isLt l = j := rfl
    simp only [back,route,Finset.sum_apply,point,oneRow]
    rw [sum_eq_single_of_mem l (mem_univ l)]
    · rw [he]
      split_ifs <;> simp_all only [Fin.ext_iff,Fin.val_castLE,
        Fin.revPerm_apply,Fin.val_rev,l] <;> omega
    · intro r _ hi
      have hn : Fin.castLE k.isLt r ≠ j := by rw [←he]; exact fun hi' => hi (Fin.castLE_inj.mp hi')
      simp [hn]
  · have hn (r : Fin (k.val+1)) : Fin.castLE k.isLt r ≠ j := fun he =>
      hb (by rw [←he,Fin.val_castLE]; exact r.isLt)
    simp [back,route,Finset.sum_apply,point,oneRow,hn,show i.val+j.val ≠ k.val by omega]

lemma stain_apply (N : Rates m) (i j : Fin m) :
    stain N i j = if h : i.val+j.val < m then N ⟨i.val+j.val,h⟩ else 0 := by
  simp only [stain,Finset.sum_apply,Pi.smul_apply,back_apply,smul_eq_mul,
    mul_ite,mul_one,mul_zero]
  split
  next h =>
    rw [sum_eq_single_of_mem (⟨i.val+j.val,h⟩ : Fin m) (mem_univ _)]
    · exact ite_eq_left rfl
    intro l _ hn
    exact ite_eq_right (fun he => hn (Fin.ext he.symm))
  next h => exact sum_eq_zero fun l _ => ite_eq_right (by omega)

lemma area_stain (N : Rates m) : area (stain N) = size N := by
  have hh (S : Finset (Fin m)) :
      area (∑ k ∈ S, N k • back k) = ∑ k ∈ S, (k.val+1)*N k := by
    induction S using Finset.induction_on with
    | empty => simp [area]
    | @insert i S hi ih =>
      rw [sum_insert hi,area_add,ih,sum_insert hi]
      have hs := (route_scores i.isLt Fin.revPerm).1
      have he : area (N i • back i) = N i * area (back i) := by
        simp only [area,Pi.smul_apply,smul_eq_mul,mul_sum]
      rw [he,back,hs,mul_comm (N i)]
  exact hh univ

theorem extract [Fact p.Prime] [CharP K p] [Infinite K] (ha : Best p F Y A) :
    ∃ (U V : Mat m K) (B : Grid m),
      area B + size (load m (p-1) (area A)) = area A ∧
      F (flag (act U Y V) (load m (p-1) (area A)) * value (act U Y V) B) ≠ 0 := by
  obtain ⟨U,V,h⟩ := ha.live
  let N := load m (p-1) (area A)
  have hl : stain N ≤ A := by
    intro i j
    rw [stain_apply]
    split
    next h =>
      have hp := (Fact.out : p.Prime).one_lt
      exact fill_le (by omega : 0 < p-1) ha.small (ordered ha) (ordered ha.flip) _ rfl
    next => exact Nat.zero_le _
  obtain ⟨B,hB⟩ := exists_add_of_le hl
  rw [add_comm] at hB
  have hs : area A = area B + size N := by
    exact (congrArg area hB).trans (by rw [area_add,area_stain])
  refine ⟨U,V,B,hs.symm,?_⟩
  have hx : Peak F (act U Y V) A := by
    refine ⟨h,?_⟩
    intro C hc he ht
    by_contra! hh
    exact ht.not_ge (ha.max C ⟨U,V,hh⟩ hc he)
  exact (flag_lead K _ N F B (hB ▸ hx)).good

end Ladder
