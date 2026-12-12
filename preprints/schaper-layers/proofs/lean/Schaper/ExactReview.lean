import Schaper.Review
import Schaper.Detect
import Schaper.FourUpper
import Schaper.Deep
/-! # The exact answer for the family of the concluding remark -/
open Finset MvPolynomial Equiv AlonTarsiConstants Rect SchaperQuestion
open scoped Nat
noncomputable section
namespace Schaper

variable {l : List ℕ}


lemma diagram543 (a b c : ℕ) : Diagram (run a 5 ++ run b 4 ++ run c 3) := by
  simp [Diagram,run,List.pairwise_append,List.pairwise_replicate]
  grind

theorem threshold : Threshold := by
  intro p hp ho a b c ha hb hs
  let _ : Fact p.Prime := ⟨hp⟩
  have h : 2 < p := by
    obtain ⟨k,hk⟩ := ho
    have := hp.one_lt
    omega
  split_ifs with hc
  · exact exact_layer (diagram543 _ _ _) hp.ne_zero (triple_bottom ha hb (by omega) (by omega))
      (three_ceiling ha hb (by omega) hc)
  · exact exact_layer (diagram543 _ _ _) hp.ne_zero (bottom4 (by omega) (by omega))
      (four_ceiling h (by omega) (by omega))

end Schaper
end
