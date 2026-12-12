import Schaper.Gram
import Schaper.Window
/-! # Conjecture 4.2 and the family in the final remark -/
open Finset MvPolynomial Equiv AlonTarsiConstants Rect SchaperQuestion
open scoped Nat
noncomputable section
namespace Schaper

variable {l : List ℕ}

theorem remaining : RemainingFamily := by
  intro p hp _ a b c ha hb hsum
  let _ : Fact p.Prime := ⟨hp⟩
  exact to_specht (triple_bottom ha hb (by omega) (by omega))

theorem conjecture42 : Conjecture42 := by
  intro p hp ho l hd hc
  let _ : Fact p.Prime := ⟨hp⟩
  have h : 2 < p := by
    obtain ⟨k,hk⟩ := ho
    have := hp.one_lt
    omega
  exact to_specht (windows hd hc h)

end Schaper
end
