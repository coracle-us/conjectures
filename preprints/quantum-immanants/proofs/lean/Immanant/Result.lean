import Immanant.Five
import Immanant.Literal
import Immanant.Trace

/-! Negative statements under both readings of the question. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Immanant
open Finset Equiv
variable {K : Type} [Field K] {v : K} {n r : ℕ}


theorem originalX : OriginalX := by
  intro K _ v hv hn c hc h
  have hs : Submodule.span K (relX v ∪ admissibleX v) ≤ LinearMap.ker (ev (witness v)) := by
    rw [Submodule.span_le]
    intro p hp
    rw [SetLike.mem_coe,LinearMap.mem_ker]
    exact hp.elim (annihilate_rel hv (compatible_base hv)) (annihilate_im hv)
  have he := LinearMap.mem_ker.mp (hs h)
  rw [evaluate_target hv hc] at he
  exact (div_ne_zero (sub_ne_zero.mpr hn.symm) (pow_ne_zero _ hv)) he

theorem both_versions : Literal ∧ OriginalX := ⟨literal,originalX⟩
end Immanant
