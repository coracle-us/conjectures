import CutFour.DisksDeletion
import CutFour.Lever

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
open CutFour CutDisks
namespace CutTorus


abbrev Vec := Fin 4 → ℂ
abbrev Edge := Fin 5 → ℂ
def UnitPhase {α : Type} (x : α → ℂ) : Prop := ∀ i, ‖x i‖ = 1

theorem phase_nonzero {α : Type} [Nonempty α] {x : α → ℂ} (hx : UnitPhase x) : x ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty α›
  intro h
  have he := hx i
  simp [h] at he

/-- The five products have the order 12,34,13,24,14. -/
def edge (x : Vec) : Edge :=
  ![x 0*x 1,x 2*x 3,x 0*x 2,x 1*x 3,x 0*x 3]

theorem edge_unit {x : Vec} (hx : UnitPhase x) : UnitPhase (edge x) := by
  intro i
  unfold UnitPhase at hx
  fin_cases i <;> simp [edge,hx]

theorem atom_unit {α : Type} {x : α → ℂ} (hx : UnitPhase x) (i : α) : atom x i i = 1 :=
  unit_mul (hx i)

theorem edge_completes {x : Vec} (hx : UnitPhase x) : Completes (atom x) (atom (edge x)) := by
  have hc (i j k : Fin 4) : x i*x j*star (x i*x k) = x j*star (x k) := by
    rw [star_mul,show x i*x j*(star (x k)*star (x i)) =
      (x i*star (x i))*(x j*star (x k)) by ring,unit_mul (hx i),one_mul]
  refine ⟨atom_psd _,atom_unit (edge_unit hx),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact hc 0 1 2
  · change x 0*x 1*star (x 1*x 3) = x 0*star (x 3)
    rw [mul_comm (x 0) (x 1),hc]
  · exact hc 0 1 3
  · change x 2*x 3*star (x 0*x 2) = x 3*star (x 0)
    rw [mul_comm (x 0) (x 2),hc]
  · change x 2*x 3*star (x 1*x 3) = x 2*star (x 1)
    rw [mul_comm (x 2) (x 3),mul_comm (x 1) (x 3),hc]
  · change x 2*x 3*star (x 0*x 3) = x 2*star (x 0)
    rw [mul_comm (x 2) (x 3),mul_comm (x 0) (x 3),hc]
  · exact hc 0 2 3
  · change x 1*x 3*star (x 0*x 3) = x 1*star (x 0)
    rw [mul_comm (x 1) (x 3),mul_comm (x 0) (x 3),hc]

variable {ι : Type} [Fintype ι]

theorem positive_support {C : Out} {w : ι → ℝ} {x : ι → Vec}
    (hw : ∀ k, 0 ≤ w k) (hm : ∑ k, w k = 1)
    (hx : ∀ k, UnitPhase (x k)) (he : C = ∑ k, w k • atom (x k)) :
    ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K) (p : K → ℝ) (v : K → Vec),
      (∀ k, 0 < p k) ∧ ∑ k, p k = 1 ∧ (∀ k, UnitPhase (v k)) ∧
        C = ∑ k, p k • atom (v k) := by
  classical
  let f := fun i => 0 < w i
  have hs {M : Type} [AddCommMonoid M] [Module ℝ M] (a : ι → M) :
      ∑ i : Subtype f, w i.val • a i.val = ∑ i, w i • a i := by
    rw [← Fintype.sum_subtype_add_sum_subtype f (fun i => w i • a i)]
    rw [Finset.sum_eq_zero (f := fun i : {j // ¬ f j} => w i.val • a i.val)
      (fun i _ => by rw [(hw i.val).antisymm (le_of_not_gt i.property) |>.symm,zero_smul]),add_zero]
  have hmass : ∑ i : Subtype f, w i.val = 1 := by
    simpa [hm] using hs (fun _ => (1 : ℝ))
  have hne : Nonempty (Subtype f) := by
    by_contra hn
    let _ := not_nonempty_iff.mp hn
    simp at hmass
  exact ⟨Subtype f,inferInstance,hne,fun i => w i.val,fun i => x i.val,
    fun i => i.property,hmass,fun i => hx _,he.trans (hs (fun i => atom (x i))).symm⟩

theorem ensemble {C : Out} (h : C ∈ cut) :
    ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K) (p : K → ℝ) (v : K → Vec),
      (∀ k, 0 < p k) ∧ ∑ k, p k = 1 ∧ (∀ k, UnitPhase (v k)) ∧
        C = ∑ k, p k • atom (v k) := by
  obtain ⟨K,_,w,z,hw,hm,ha,he⟩ := mem_convexHull_iff_exists_fintype.mp h
  choose x hx hzx using ha
  simp_rw [hzx] at he
  exact positive_support (x := x) hw hm hx he.symm

theorem edge_sum {C : Out} {w : ι → ℝ} {x : ι → Vec}
    (hw : ∀ k, 0 < w k) (hm : ∑ k, w k = 1)
    (hx : ∀ k, UnitPhase (x k)) (he : C = ∑ k, w k • atom (x k)) :
    Completes C (∑ k, w k • atom (edge (x k))) := by
  have h k := edge_completes (hx k)
  subst C
  refine ⟨Matrix.posSemidef_sum _ (fun i _ => (h i).psd.smul (hw i).le),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j
    simp only [Matrix.sum_apply, Matrix.smul_apply, (h _).diag,← Finset.sum_smul,hm,one_smul]
  all_goals simp only [Matrix.sum_apply, Matrix.smul_apply]
  · simp_rw [(h _).e02]
  · simp_rw [(h _).e03]
  · simp_rw [(h _).e04]
  · simp_rw [(h _).e12]
  · simp_rw [(h _).e13]
  · simp_rw [(h _).e14]
  · simp_rw [(h _).e24]
  · simp_rw [(h _).e34]

end CutTorus
