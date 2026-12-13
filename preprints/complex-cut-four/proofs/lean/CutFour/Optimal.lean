import CutFour.Delete
import CutFour.Short

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
namespace CutFour

variable {T Z : Big}

/-- Restore a deleted phase using the common ratio. -/
theorem complete_one (p : J) {s η : ℂ} {v : Fin 2 → ℂ}
    (hs : ‖s‖ = 1) (he : ‖η‖ = 1) (hv : ∀ i, ‖v i‖ = 1) :
    ∃ u : N → ℂ, (∀ i, ‖u i‖ = 1) ∧
      phase s u ∘ keep p = (fun i : Five => i.elim η (phase s v)) := by
  let r := if p.1 then η else η / s
  have hr : ‖r‖ = 1 := by
    unfold r
    split
    · exact he
    · rw [norm_div,he,hs,div_one]
  let u : N → ℂ := Fin.insertNth (α := fun _ => ℂ) p.2 r v
  have a : u p.2 = r := Fin.insertNth_apply_same _ _ _
  have h (i : Fin 2) : u (p.2.succAbove i) = v i :=
    Fin.insertNth_apply_succAbove _ _ _ i
  refine ⟨u,?_,?_⟩
  · intro i
    by_cases h' : i = p.2
    · rw [h',a,hr]
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h'
    rw [h,hv]
  · funext i
    cases i with
    | none =>
      have hs' : s ≠ 0 := by
        intro he'
        simp [he'] at hs
      change phase s u (!p.1,p.2) = η
      cases hb : p.1 <;> simp [phase,a,r,hb]
      rw [mul_comm, div_mul_cancel₀ _ hs']
    | some q =>
      obtain ⟨b,j⟩ := q
      simp [keep,phase,h]

theorem omitted_contact (hp : T.PosSemidef) (ht : Paired T) (hr : 4 ≤ T.rank)
    (hz : Z.IsHermitian) (hc : T * Z = 0) {p : J} (he : Z.col p = 0) : Contact Z := by
  have hD : (delete T p).PosSemidef := hp.submatrix _
  have hP := keep_paired ht p
  obtain ⟨s,η,v,hs,hη,hv,hx⟩ := CutContact.contact (delete T p) hD
    (fun _ => ht.1 _) hP (deletion_rank hp hr p) (two _ (hD.submatrix _) hP)
  obtain ⟨u,hu,heq⟩ := complete_one p hs hη hv
  refine ⟨s,u,hs,hu,vanish_rest hp.isHermitian hz hc p he _ ?_⟩
  rw [heq]
  exact hx

/-- A sparse complementary functional always has phase contact. -/
theorem optimal_contact (hp : T.PosSemidef) (ht : Paired T) (hz : Z.IsHermitian)
    (hs : Sparse Z) (hc : T * Z = 0) : Contact Z := by
  by_cases hr : T.rank ≤ 3
  · obtain ⟨s,u,hs',hu,hx⟩ := paired_contact (n := 3) (by decide) (le_refl _) T hp ht hr
    exact ⟨s,u,hs',hu,annihilate_range hz hp.isHermitian hc hx⟩
  have h₄ : 4 ≤ T.rank := by omega
  by_cases hi : Function.Injective (base T).mulVec
  · obtain ⟨p,he⟩ := omitted ht hi h₄ hz hs hc
    exact omitted_contact hp ht h₄ hz hc he
  exact singular_contact ht hp h₄ hi hz hc

end CutFour

