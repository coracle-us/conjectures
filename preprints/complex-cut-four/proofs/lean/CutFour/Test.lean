import CutFour.Area
import CutFour.DisksCriterion
import CutFour.DisksDegenerate
import CutFour.DisksDeletion

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
open CutFour hiding Five
open CutDisks
namespace CutTorus


theorem scalar_iff {C : Out} (hp : C.PosSemidef) (hd : ∀ i, C i i = 1) :
    C ∈ cut ↔ Test C := by
  rw [cut_iff]
  obtain ⟨_,_,hb,hq⟩ := diagonal_nonneg hp hd
  by_cases he : B C = 0 ∨ D₀ C = 0
  · exact iff_of_true ⟨hp,hd,degenerate hp hd he⟩ (edge_test hp hd he)
  push Not at he
  have hr := hb.lt_of_ne he.1.symm
  have hs := hq.lt_of_ne he.2.symm
  rw [← disk_iff_test hp hd hr hs]
  exact ⟨fun h => (disks_iff hp hd (mul_pos hr hs)).mp h.2.2,
         fun h => ⟨hp,hd,(disks_iff hp hd (mul_pos hr hs)).mpr h⟩⟩

/-- Four-by-four PSD, unit diagonal, and one scalar inequality suffice.
The test includes all singularities, collinearities, and zero principal minors. -/
theorem membership (C : Out) :
    C ∈ convexHull ℝ (ordinaryAtoms 4) ↔
    C.PosSemidef ∧ (∀ i, C i i = 1) ∧ areaTest C := by
  constructor
  · intro hc
    obtain ⟨hp,hd,_⟩ := (cut_iff C).mp hc
    exact ⟨hp,hd,(areaTest_iff hp).mpr ((scalar_iff hp hd).mp hc)⟩
  · rintro ⟨hp,hd,ht⟩
    exact (scalar_iff hp hd).mpr ((areaTest_iff hp).mp ht)

end CutTorus
