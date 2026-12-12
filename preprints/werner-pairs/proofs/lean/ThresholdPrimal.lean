import ThresholdCounts
import BellDual
import GaugePrimal

/-! # Positive block decompositions and rational choices for all arc lengths -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate
namespace Bell.Threshold

open Bell.Gauge
variable {g h : ℕ} {ε l z : ℝ}

def blocks (g h : ℕ) (ε : ℝ) (w : Labels g h) : Op :=
  arcBlock ε (w ∘ Sum.inl) (w ∘ Sum.inr)

def duals (g h : ℕ) (ε x y : ℝ) (w : Labels g h) : Op :=
  arcWitness ε x y (w ∘ Sum.inl) (w ∘ Sum.inr)

theorem residual {u v : ℝ} (hu : u ≤ l) (hv : v ≤ l) :
    (l • (1:Op) - R u v).PosSemidef := by
  rw [← R_same,show R l l - R u v = R (l-u) (l-v) by
    apply sub_eq_iff_eq_add.mpr
    rw [R_add,sub_add_cancel,sub_add_cancel]]
  exact R_positive (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)

theorem arcs_nonempty (hm : 0 < g+h) : Nonempty (Arcs g h) := by
  by_cases hg : 0 < g
  · exact ⟨Sum.inl ⟨0,hg⟩⟩
  · exact ⟨Sum.inr ⟨0,by omega⟩⟩

theorem decompose (hm : 0 < g+h) (he : ε=1 ∨ ε= -1) (hz : 0 < z)
    (hp : arcA g h + 2*arcC g h*z ≤ l)
    (hq : arcD g h + 2*arcC g h/(3*z) ≤ l) :
    Separable (state l (blocks g h ε)) := by
  let _ := arcs_nonempty hm
  apply primal (A := fun w => arcCandidate ε z (w ∘ Sum.inl) (w ∘ Sum.inr))
  · exact fun w => (arc_positive he hz _ _).1
  · exact fun w => (arc_positive he hz _ _).2
  · rw [primal_sum g h he hz]
    exact residual hp hq

theorem upper (hm : 0 < g+h) (he : ε=1 ∨ ε= -1) (hl : lambda g h ≤ l) :
    Separable (state l (blocks g h ε)) := by
  obtain ⟨z,hz,h1,h2⟩ := (optimum (a := arcA g h) (d := arcD g h)
    (pair_bounds g h hm).2.2.2).1
  exact decompose hm he hz (h1.trans hl) (h2.trans hl)

theorem rational (hm : 0 < g+h) (he : ε=1 ∨ ε= -1) :
    Separable (state (2*(N (g+h+2):ℝ)/3) (blocks g h ε)) := by
  obtain ⟨hb,hbu,hv,_⟩ := pair_bounds g h hm
  rw [pair_count]
  rcases le_total (arcV g h) (3*(N (g+h):ℝ)) with h1 | h2
  · apply decompose hm he (z := 5/12) (by norm_num) <;>
      simp only [arcA,arcD,arcC] <;> ring_nf <;> linarith
  · apply decompose hm he (z := 1/2) (by norm_num) <;>
      simp only [arcA,arcD,arcC] <;> ring_nf <;> linarith

end Bell.Threshold
