import Inventory

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Twin

open Module
open scoped Classical
variable {K : Type} [Field K] [Fintype K] {r : ℕ}

lemma ratio_step {q b x i s d : ℝ} (hq : 0<q) (hb : 0<b)
    (hx : 0 ≤ x) (hi : 0 ≤ i) (hs : 0 ≤ s) (hd : 0<d)
    (he : q*x=b) (h : b^2*d ≤ s*i*(d+1)) :
    4*q*d / ((3*q+1)*d+(q+1)) ≤
      ((2*i*b)*(2*b*s))/((2*i*s+b^2+x*b)*b^2) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ 4*(q+1)*b^2 by positivity)
  linear_combination h' + 4*d*b^3*he

def boundFn (q d : ℝ) := 4*q*d / ((3*q+1)*d+(q+1))

theorem finite_example (K : Type) [Field K] [Fintype K] (r : ℕ) :
    ∃ M : Matroid (Ground K r), Corr.Represents M cols ∧
      0 < Corr.cell M (e K r) (f K r) true false ∧
      0 < Corr.cell M (e K r) (f K r) false true ∧
      boundFn (Fintype.card K) (r+1) ≤ Corr.weightedOdds M (fun _ => 1) (e K r) (f K r) := by
  obtain ⟨M,h⟩ := realization K r
  have hb := mid_pos K r
  refine ⟨M,h,by rw [c10 h]; positivity,by rw [c01 h]; positivity,?_⟩
  simp only [Corr.weightedOdds,Corr.mass_one,c00 h,c11 h,c01 h,c10 h,boundFn]
  push_cast
  refine ratio_step (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hb)
    (by positivity) (by positivity) (by positivity) (by positivity) ?_ ?_
  · exact_mod_cast extra_count r
  rw [show (r:ℝ)+1+1=r+2 by ring]
  exact_mod_cast (exchange (K := K) (r := r))

theorem finite_step (K : Type) [Field K] [Fintype K] (r : ℕ) :
    boundFn (Fintype.card K) (r+1) ≤ Corr.fieldConstant K := by
  obtain ⟨M,h,hp,hq,hh⟩ := finite_example K r
  obtain ⟨he,hf⟩ := Corr.varies_of_cells hp hq
  exact hh.trans (le_csSup (Corr.field_bounded K)
    (Corr.Over.mk M cols h _ _ _ (by simp [e,f]) he hf (fun _ => one_pos)))

lemma passes {q c : ℝ} (hq : 0<q) (h : ∀ r : ℕ, boundFn q (r+1) ≤ c) :
    4*q/(3*q+1) ≤ c := by
  by_contra! hc
  have hd : 0 < 4*q-c*(3*q+1) := sub_pos.mpr ((lt_div_iff₀ (by positivity)).mp hc)
  obtain ⟨n,hn⟩ := exists_nat_gt (c*(q+1)/(4*q-c*(3*q+1)))
  have hh := (div_le_iff₀ (by positivity : (0:ℝ) < (3*q+1)*(n+1)+(q+1))).mp (h n)
  linarith only [hh,(div_lt_iff₀ hd).mp hn,hd]

theorem lower (K : Type) [Field K] [Fintype K] :
    4*(Fintype.card K : ℝ)/(3*Fintype.card K + 1) ≤ Corr.fieldConstant K :=
  passes (by exact_mod_cast Fintype.card_pos) (finite_step K)

end Twin
