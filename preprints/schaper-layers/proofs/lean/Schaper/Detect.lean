import Schaper.Saturation
/-! # Detecting an exact Schaper number with flag products -/
open Finset MvPolynomial Equiv AlonTarsiConstants Rect SchaperQuestion
open scoped Nat
noncomputable section
namespace Schaper

variable {l : List ℕ}

variable {p a : ℕ}

theorem detect (hh : divisibleLayer l p a = (specht l : Set (Ambient l))) :
    Bound p a l := by
  apply Bound.of_at (n:=l.sum) (fun _ hk => List.le_sum_of_mem hk)
  intro M
  by_cases he : (flag l.sum l).coeff M = 0
  · simp [pair,he]
  rw [expansion,coeff_sum] at he
  obtain ⟨τ,_,hτ⟩ := exists_ne_zero_of_sum_ne_zero he
  have hm : hist (paired τ) = M := by
    by_contra hn
    simp [coeff_monomial,hn] at hτ
  let s : Tableau l := (Fintype.equivFin (Box l)).symm
  let t : Tableau l := s.trans (act τ)
  have hx : hist (tagged s t) = M := by
    rw [←hm]
    exact Equiv.sum_comp s (fun x => Finsupp.single (paired τ x) 1)
  have hs : columnSum s ∈ divisibleLayer l p a := by
    rw [hh]; exact Submodule.subset_span ⟨s,rfl⟩
  have hp := hs.2 (columnSum t) (Submodule.subset_span ⟨t,rfl⟩)
  rw [gram,hx] at hp
  have hu := dvd_mul_of_dvd_left hp (unitSign s t)
  rw [mul_right_comm, unitSign, ←Units.val_mul,Int.units_mul_self,Units.val_one,one_mul] at hu
  exact hu

theorem exact_layer (hd : Diagram l) (hp : p ≠ 0) (ha : Bound p a l)
    (hn : ¬ Bound p (a+1) l) : Exactly l p a := by
  have he : divisibleLayer l p (a+1) ≠ (specht l : Set (Ambient l)) := fun h => hn (detect h)
  refine ⟨layer ha,he,?_,different hd hp ha he⟩
  intro i hi
  have h0 : Bound p i l := fun n => (ha n).mono (by omega)
  have h1 : Bound p (i+1) l := fun n => (ha n).mono hi
  rw [reduced,reduced,layer h0,layer h1]

end Schaper
end
