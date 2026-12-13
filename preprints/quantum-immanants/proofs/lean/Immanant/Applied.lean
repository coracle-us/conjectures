import Immanant.Result
import Immanant.Variants
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Immanant
open Finset Equiv
variable {K : Type} [Field K] {v : K} {n r : ℕ}


lemma fixed_here (i : Ix) (w : W 4) : fixedPoint i w i = i := by
  rw [fixedPoint,Fin.insertNth_apply_same]

lemma fixed_other (i : Ix) (w : W 4) (j : Fin 4) :
    fixedPoint i w (i.succAbove j) = i.succAbove (w j) := by
  rw [fixedPoint,Fin.insertNth_apply_succAbove]
  rfl

lemma fixed_bijective (i : Ix) (w : W 4) : Function.Bijective (fixedPoint i w) := by
  apply Function.Surjective.bijective_of_finite
  intro b
  by_cases h : b = i
  · exact ⟨i,(fixed_here i w).trans h.symm⟩
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
  exact ⟨i.succAbove (w.symm j),by rw [fixed_other,w.apply_symm_apply]⟩

lemma fixed_end (w : W 4) (i : Fin 4) :
    fixedPoint (Fin.last 4) w i.castSucc = (w i).castSucc := by
  simpa only [Fin.succAbove_last_apply] using fixed_other (Fin.last 4) w i

lemma leading_weight (v : K) (w : W 4) : ambientWeight v 4 w = (-v⁻¹)^invs w := by
  unfold ambientWeight invs
  congr 1
  symm
  change _ = ((univ : Finset (Ix × Ix)).filter fun p =>
    p.1 < p.2 ∧ fixedPoint (Fin.last 4) w p.1 > fixedPoint (Fin.last 4) w p.2).card
  refine card_bij (fun p _ => (p.1.castSucc,p.2.castSucc)) ?_ ?_ ?_
  · intro p hp
    simpa only [mem_filter,fixed_end,gt_iff_lt,Fin.castSucc_lt_castSucc_iff,mem_univ,true_and]
      using hp
  · intro x _ y _ h
    exact Prod.ext (Fin.castSucc_inj.mp (congrArg Prod.fst h))
      (Fin.castSucc_inj.mp (congrArg Prod.snd h))
  · rintro ⟨a,b⟩ hab
    simp only [mem_filter,mem_univ,true_and] at hab
    have ha : a ≠ Fin.last 4 := Fin.lt_last_iff_ne_last.mp (lt_of_lt_of_le hab.1 (Fin.le_last b))
    have hb : b ≠ Fin.last 4 := by
      rintro rfl
      rw [fixed_here] at hab
      exact (Fin.le_last _).not_gt hab.2
    obtain ⟨i,rfl⟩ := Fin.eq_castSucc_of_ne_last ha
    obtain ⟨j,rfl⟩ := Fin.eq_castSucc_of_ne_last hb
    refine ⟨(i,j),?_,rfl⟩
    simpa only [mem_filter,mem_univ,true_and,fixed_end,gt_iff_lt,Fin.castSucc_lt_castSucc_iff]
      using hab

theorem both_conventions : BothConventions := by
  intro K _ v hv hn
  exact ⟨originalX K v hv hn _ (leading_weight v),originalX K v hv hn _ (fun _ => rfl)⟩

end Immanant
