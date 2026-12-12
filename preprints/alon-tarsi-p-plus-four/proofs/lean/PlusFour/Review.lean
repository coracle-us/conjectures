import Blind
import PlusFour.Result

/-! Link the proof-free Mathlib statement sheet to the results. -/
set_option autoImplicit false
namespace PlusFour
open LatinSquare AlonTarsiOrders
open scoped Nat

lemma sameLatin {n : ℕ} (L : Blind.Square n) : Blind.Latin L ↔ IsLatin L :=
  ⟨fun h => ⟨fun i => (h.1 i).1, fun j => (h.2 j).1⟩,
    fun h => ⟨h.row_bij rfl, h.col_bij rfl⟩⟩

lemma sameAT (n : ℕ) [NeZero n] : Blind.AT n = AT n := by
  classical
  unfold Blind.AT AT
  refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun L =>
    and_congr_left' (sameLatin L)) _ _ fun L => rfl

lemma sameFixed (n : ℕ) [NeZero n] :
    Blind.fixedDifference n = (-1:ℤ)^(n*(n-1)/2) * diagSignedCount n := by
  classical
  unfold Blind.fixedDifference diagSignedCount
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun L =>
    and_congr_left' (sameLatin L)) _ _ fun L => ?_
  exact rowColSign_eq ((sameLatin L.1).mp L.2.1)

theorem normalization : Blind.Normalization := by
  intro n inst
  rw [sameFixed,diagSignedCount_eq,sameAT,AT_eq,mul_left_comm]

theorem reviewed_orders : Blind.FiveOrders := by
  unfold Blind.FiveOrders
  simp only [sameAT]
  exact five_orders

theorem reviewed_residues : Blind.FiveResidues := by
  unfold Blind.FiveResidues
  simp only [sameAT]
  exact ⟨residue51,residue57,residue65,residue77,residue93⟩

end PlusFour
