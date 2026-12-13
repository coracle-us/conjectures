import Signature
import Odds

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Corr


namespace Sig
variable {X D : Sig} {α : Type*}

/-- Only a single finite example of the positive sign is used. -/
theorem detector : ∃ D, Model Unit D ∧ D.p * D.q < D.i * D.s := by
  obtain ⟨M,_,_,h1,h2,h⟩ := DW.realize ℚ 4 (by decide)
  let d : Pair (DW.Ground 4) := ⟨M,DW.e 4,DW.f 4,by decide⟩
  change 0 < cell d.M d.e d.f true false at h1
  change 0 < cell d.M d.e d.f false true at h2
  change odds d.M d.e d.f = _ at h
  rw [d.c10] at h1
  rw [d.c01] at h2
  rw [odds,d.c11,d.c00,d.c10,d.c01] at h
  have hp : 0 < (d.P.card:ℝ)*d.Q.card := by positivity
  have hv : 1 < DW.value (↑(4:ℕ)) := by norm_num [DW.value]
  have hh := (one_lt_div hp).mp (h.symm ▸ hv)
  have hpos := hp.trans hh
  have hn : 0 < d.I.card*d.S.card := by exact_mod_cast hpos
  have hi := Nat.pos_of_mul_pos_left hn
  have hs := Nat.pos_of_mul_pos_right hn
  exact ⟨d.stats,⟨DW.Ground 4,_,_,d,⟨card_pos.mp hs,card_pos.mp hi⟩,rfl⟩,hh⟩

lemma Good.amgm (h : X.Good) : 2*X.t ≤ X.i+X.s := by
  have hsum := add_pos h.hi h.hs
  nlinarith only [h.tsq,hsum,sq_nonneg (X.i-X.s)]

lemma Good.cap (h : X.Good) (ha : X.t ≤ X.x+X.w) :
    X.i*X.s-X.p*X.q ≤ (X.i+X.s)*X.w := by
  rw [← h.tsq,← h.xsq]
  rcases le_total X.t X.x with h1|h1
  · exact le_trans (by nlinarith [h.ht] : X.t^2-X.x^2 ≤ 0)
      (mul_nonneg (add_pos h.hi h.hs).le h.hw)
  calc
    X.t^2-X.x^2 = (X.t+X.x)*(X.t-X.x) := by ring
    _ ≤ _ := mul_le_mul (by linarith [h.amgm]) (by linarith)
      (sub_nonneg.mpr h1) (add_pos h.hi h.hs).le

def limit (D : Sig) (k : ℝ) := (D.i+D.s+k*(D.p+D.q))*D.w

lemma Model.detect (h : Model α X) (hd : Model Unit D) (hD : D.p*D.q < D.i*D.s)
    {k : ℝ} (hk : 0 ≤ k) (he : X.p = X.q) (ht : X.t ≤ X.p)
    (hi : X.i ≤ k*X.t) (hs : X.s ≤ k*X.t) :
    (X.p-X.t)*(D.i*D.s-D.p*D.q) ≤ limit D k * X.w := by
  have h1 := h.with_small hd
  have h2 := h1.good.cap h1.pos_side
  have h3 : (X.mul D).i+(X.mul D).s ≤ X.p*(D.i+D.s+k*(D.p+D.q)) := by
    simp only [Sig.mul]
    rw [← he]
    linarith only [mul_le_mul_of_nonneg_right (hs.trans
      (mul_le_mul_of_nonneg_left ht hk)) hd.good.hp.le,
      mul_le_mul_of_nonneg_right (hi.trans (mul_le_mul_of_nonneg_left ht hk)) hd.good.hq.le]
  have h4 := h2.trans (mul_le_mul_of_nonneg_right h3 h1.good.hw)
  have h5 : (X.mul D).i*(X.mul D).s-(X.mul D).p*(X.mul D).q =
      (X.p-X.t)*(X.p+X.t)*(D.i*D.s-D.p*D.q) := by
    simp only [Sig.mul]
    rw [← he]
    linear_combination (D.i*D.s-D.p*D.q)*h.good.tsq
  rw [h5] at h4
  change _ ≤ _ * (X.w*D.w) at h4
  apply (mul_le_mul_iff_right₀ h.good.hp).mp
  unfold limit
  linarith only [h4,mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) h.good.ht.le)
    (sub_nonneg.mpr hD.le)]
end Sig

end Corr
