import CutFour.BoxDisk
import CutFour.Extremizers

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
open CutFour hiding Five
open CutDisks
namespace CutTorus


abbrev Entries := Fin 4 × Fin 4 → ℂ
def reflect (u : Entries) : Out := Matrix.of fun i j =>
  if i < j then u (i,j) else if j < i then conj (u (j,i)) else 1

theorem reflect_hermitian (u : Entries) : (reflect u).IsHermitian := by
  ext i j
  rcases lt_trichotomy i j with h|h|h
  · simp [reflect,h,h.not_gt]
  · simp [reflect,h]
  · simp [reflect,h,h.not_gt]

theorem reflect_combo (u v : Entries) {a b : ℝ} (hab : a+b=1) :
    reflect (a • u + b • v) = a • reflect u + b • reflect v := by
  ext i j
  rcases lt_trichotomy i j with h|h|h
  · simp [reflect,h]
  · simp [reflect,h,← Complex.ofReal_add,hab]
  · simp [reflect,h,h.not_gt,Complex.real_smul]

theorem reflect_self {C : Out} (hh : C.IsHermitian) (hd : ∀ i, C i i = 1) :
    reflect (fun p => C p.1 p.2) = C := by
  ext i j
  rcases lt_trichotomy i j with h|h|h
  · simp [reflect,h]
  · simp [reflect,h,hd]
  · simpa [reflect,h,h.not_gt] using (show conj (C j i) = C i j from hh.apply i j)

/-- The five-row completion alone contains the entire product of six disks
of radius 1/2. The four-by-four array here need not be positive semidefinite. -/
theorem half_completion {C : Out} (hh : C.IsHermitian) (hd : ∀ i, C i i = 1)
    (hm : ∀ i j, i < j → ‖C i j‖ ≤ 1/2) : ∃ D, Completes C D := by
  let s : Set (Fin 4 × Fin 4) := {p | p.1 < p.2}
  let A : Set Entries := s.pi (fun _ => Metric.sphere (0:ℂ) (1/2))
  let S : Set Entries := {u | ∃ D, Completes (reflect u) D}
  have hs : A ⊆ S := by
    intro u h
    apply corner_completion (reflect_hermitian u)
    intro i j hij
    have ht := h (i,j) hij
    simpa [reflect,hij,Metric.mem_sphere] using ht
  have hc : Convex ℝ S := by
    rintro u ⟨D,hD⟩ v ⟨F,hF⟩ a b ha hb hab
    change ∃ X, Completes (reflect _) X
    rw [reflect_combo u v hab]
    exact ⟨_,completion_combo hD hF ha hb hab⟩
  have hu : (fun p : Fin 4 × Fin 4 => C p.1 p.2) ∈ convexHull ℝ A := by
    unfold A
    rw [convexHull_pi]
    intro p hp
    rw [convexHull_sphere_eq_closedBall _ (by norm_num : (0:ℝ) ≤ 1/2),
      Metric.mem_closedBall,dist_zero_right]
    exact hm p.1 p.2 hp
  obtain ⟨D,hD⟩ := convexHull_min hs hc hu
  rw [reflect_self hh hd] at hD
  exact ⟨D,hD⟩

theorem half_mem {C : Out} (hp : C.PosSemidef) (hd : ∀ i, C i i = 1)
    (hm : ∀ i j, i < j → ‖C i j‖ ≤ 1/2) : C ∈ convexHull ℝ (ordinaryAtoms 4) :=
  (cut_iff C).mpr ⟨hp,hd,half_completion hp.isHermitian hd hm⟩

theorem product_mem {X Y : Out} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hd : ∀ i, X i i = 1) (he : ∀ i, Y i i = 1)
    (hm : ∀ i j, i < j → ‖X i j‖ * ‖Y i j‖ ≤ 1/2) :
    X ⊙ Y ∈ convexHull ℝ (ordinaryAtoms 4) := by
  apply half_mem (hx.hadamard hy)
  · intro i; simp [hd,he]
  · intro i j hij
    simpa only [Matrix.hadamard_apply,norm_mul] using hm i j hij

def BoxIncludes (r : ℝ) : Prop := ∀ C : Matrix (Fin 4) (Fin 4) ℂ, C.PosSemidef →
    (∀ i, C i i = 1) → (∀ i j, i < j → ‖C i j‖ ≤ r) → C ∈ convexHull ℝ (ordinaryAtoms 4)

open CutSic (rad M H M_diag M_norm M_psd rad_sq rad_pos)

/-- Sharp entrywise sufficient condition, including singular correlations. -/
theorem sharp_box : IsGreatest {r : ℝ | BoxIncludes r} (1/2) := by
  refine ⟨fun _ hp hd hm => half_mem hp hd hm,?_⟩
  intro r hr
  by_contra! hn
  have hu : 1/2 < rad := by nlinarith [rad_sq,rad_pos]
  let s := min r rad
  have hs : 1/2 < s := lt_min hn hu
  have hs' : 0 < s := by linarith
  have hb : s/rad ≤ 1 := (div_le_one rad_pos).mpr (min_le_right _ _)
  have ha : 0 ≤ s/rad := div_nonneg hs'.le rad_pos.le
  have hp : (M s).PosSemidef := by
    have he : M s = (1-s/rad) • (1:Out) + (s/rad) • M rad := by
      rw [M,M,smul_add,smul_smul,div_mul_cancel₀ _ rad_pos.ne']
      module
    rw [he]
    exact (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hb)).add (M_psd.smul ha)
  have hm (i j : Fin 4) (h : i < j) : ‖M s i j‖ ≤ r :=
    ((sq_eq_sq₀ (norm_nonneg _) hs'.le).mp (M_norm s i j h.ne)).le.trans (min_le_left _ _)
  have hc : M s ∈ convexHull ℝ CutSic.phaseAtoms := hr _ hp (M_diag _) hm
  have h6 : CutSic.score (M s) ≤ 6 := CutSic.cut_max.2 ⟨_,hc,rfl⟩
  rw [CutSic.score_M] at h6
  linarith only [h6,hs]

end CutTorus
