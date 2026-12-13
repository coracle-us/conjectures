import CutFour.Endpoint
import CutFour.DisksRank

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
open CutFour hiding Five
open CutDisks
namespace CutTorus


/-- Existence of a phase whose maximal PSD subtraction remains in the cone. -/
def Removable (C : Out) :=
  ∃ x : Vec, UnitPhase x ∧ remove C x (weight C x) ∈ cut

variable {K : Type} [Fintype K] [Nonempty K]

theorem leverage {C : Out} (hp : C.PosDef) (hd : ∀ i, C i i = 1)
    (p : K → ℝ) (v : K → Vec) (hw : ∀ k, 0 < p k) (hm : ∑ k, p k = 1)
    (hx : ∀ k, UnitPhase (v k)) (he : C = ∑ k, p k • atom (v k))
    (hr : (∑ k, p k • atom (edge (v k))).rank ≤ 4) : Removable C := by
  let D := ∑ k, p k • atom (edge (v k))
  have hh : Completes C D := edge_sum hw hm hx he
  obtain ⟨i,_,h₁,_,h₂⟩ := CutLever.exists_common_sub C D p v (edge ∘ v) hw he rfl
    (hr.trans_eq (rank_four hp).symm) (fun i => phase_nonzero (hx i))
    (fun i => phase_nonzero (edge_unit (hx i)))
  exact ⟨v i,hx i,remove_mem hd hh (hx i) (weight_lt hp hd (hx i)) h₁ h₂⟩

theorem augment {C R : Out} (hp : C.PosDef) (hd : ∀ i, C i i = 1)
    (x : Vec) (hx : UnitPhase x) (t : ℝ) (ha : 0 < t) (hb : t < 1)
    (hC : C = t • atom x + (1-t) • R)
    (p : K → ℝ) (v : K → Vec) (hw : ∀ k, 0 < p k) (hm : ∑ k, p k = 1)
    (hv : ∀ k, UnitPhase (v k)) (he : R = ∑ k, p k • atom (v k))
    (hr : (∑ k, p k • atom (edge (v k))).rank = 3) : Removable C := by
  let q := fun k : Option K => k.elim t (fun i => (1-t)*p i)
  let u := fun k : Option K => k.elim x v
  have h₁ (i : Option K) : 0 < q i := by
    cases i with
    | none => exact ha
    | some k => exact mul_pos (sub_pos.mpr hb) (hw k)
  have h₂ : ∑ i, q i = 1 := by
    rw [Fintype.sum_option]
    change t + ∑ i, (1-t)*p i = 1
    rw [← Finset.mul_sum,hm,mul_one,add_sub_cancel]
  have h₃ (i : Option K) : UnitPhase (u i) := by
    cases i
    · exact hx
    · exact hv _
  have hsum {J : Type} (f : Vec → Matrix J J ℂ) :
      ∑ k, q k • f (u k) = t • f x + (1-t) • ∑ k, p k • f (v k) := by
    rw [Fintype.sum_option, Finset.smul_sum]
    simp only [q,u,Option.elim_none,Option.elim_some,smul_smul]
  apply leverage hp hd q u h₁ h₂ h₃
  · rw [hsum (fun z => atom z),← he,hC]
  · rw [hsum (fun z => atom (edge z))]
    have h₄ : (atom (edge x)).rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
    exact (mix_rank _ _ _ _).trans (Nat.add_le_add h₄ hr.le)

/-- No inverse of a singular matrix, rank test on an arbitrary lift or
assumption of a finite phase-length bound is required. -/
theorem maximal {C : Out} (hc : C ∈ cut) (hp : C.PosDef) : Removable C := by
  let x := fun _ : Fin 4 => (1 : ℂ)
  have hx : UnitPhase x := fun _ => norm_one
  rcases endpoint_cases hc hp x hx with hv|⟨t,R,ha,hb,hr,hR,hbdy,hc'⟩
  · exact ⟨x,hx,hv⟩
  have hd := ((cut_iff C).1 hc).2.1
  have hd' := ((cut_iff R).1 hr).2.1
  obtain ⟨K,hf,hne,p,v,hw,hm,hv,he⟩ := ensemble hr
  have h₃ := boundary_rank hR hd' hbdy (edge_sum hw hm hv he)
  rcases ha.eq_or_lt with rfl|ha'
  · have he' : C = R := by simpa using hc'
    exact leverage hp hd p v hw hm hv (he'.trans he) (by rw [h₃];decide)
  exact augment hp hd x hx _ ha' hb hc' p v hw hm hv he h₃

end CutTorus
