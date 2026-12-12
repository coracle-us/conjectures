import Constants

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Twin

open Module Corr
#check LinearMap.smulRight
#check LinearEquiv.ofInjectiveEndo
#check LinearMap.injective_iff_surjective
#check LinearMap.finrank_le_finrank_of_injective
#check LinearMap.surjective_of_injective_of_finrank_le
#check LinearMap.injective_iff_surjective_of_finrank_eq_finrank
#check LinearEquiv.arrowCongr
#check Finset.card_bij
#check Finset.sum_fiberwise
#check Finset.sum_filter
#check Finset.card_filter_add_card_filter_not
#check Fintype.card_congr
#check Finset.card_map
#check Module.finrank_prod
#check LinearMap.ker_eq_bot'
#check LinearMap.eq_zero_of_ker_eq_top
#check Module.Basis.coord
#check Module.Basis.coord_apply
#check Module.finBasis
#check Module.Basis.repr_symm_apply
variable (K : Type) [Field K] [Fintype K] (r : ℕ)
#synth Finite ((K × (Fin r → K)) × K →ₗ[K] K)
#synth Fintype ((K × (Fin r → K)) × K →ₗ[K] K)
end Twin

