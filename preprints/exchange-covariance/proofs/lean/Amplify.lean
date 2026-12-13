import Detector

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace Corr


namespace Sig
variable {X : Sig} {α : Type*}

lemma Good.trev (h : X.Good) : (X.mul X.rev).t = 2*X.x*X.t := by
  have h1 : (X.mul X.rev).i*(X.mul X.rev).s = (2*X.x*X.t)^2 := by
    rw [mul_pow,mul_pow,h.xsq,h.tsq]
    simp only [Sig.mul,rev]
    ring
  exact (congrArg Real.sqrt h1).trans (Real.sqrt_sq
    (mul_nonneg (mul_nonneg (by norm_num) h.hx.le) h.ht.le))

lemma Good.gap_rev (h : X.Good) : (X.mul X.rev).p - (X.mul X.rev).t = (X.x-X.t)^2 := by
  rw [h.trev,sub_sq,h.xsq,h.tsq]
  simp only [Sig.mul,rev]
  ring

lemma Good.tdouble (h : X.Good) (e : X.p = X.q) :
    (X.mul X).t = 2*X.p*X.t := by
  have h1 : (X.mul X).i*(X.mul X).s = (2*X.p*X.t)^2 := by
    rw [mul_pow,h.tsq]
    simp only [Sig.mul,← e]
    ring
  exact (congrArg Real.sqrt h1).trans (Real.sqrt_sq
    (mul_nonneg (mul_nonneg (by norm_num) h.hp.le) h.ht.le))

lemma Good.gap_double (h : X.Good) (e : X.p = X.q) :
    (X.mul X).p - (X.mul X).t = (X.p-X.t)^2 := by
  rw [h.tdouble e,sub_sq,h.tsq]
  simp only [Sig.mul]
  ring

structure Witness (α : Type*) (k r : ℝ) (X : Sig) : Prop where
  h : Model α X
  eq : X.p = X.q
  hi : X.i ≤ k*X.t
  hs : X.s ≤ k*X.t
  lt : r*X.w < X.p-X.t

lemma Witness.extend {k r u : ℝ} (b : Witness α k r X) (hr : 0 ≤ r) (hu : u ≤ r^2) :
    Witness α k u (X.mul X) := by
  have h := b.h.good
  refine ⟨b.h.mul b.h,?_,?_,?_,?_⟩
  · simp only [Sig.mul,← b.eq]
    ring
  · rw [h.tdouble b.eq]
    simp only [Sig.mul,← b.eq]
    linarith only [mul_le_mul_of_nonneg_left b.hi h.hp.le]
  · rw [h.tdouble b.eq]
    simp only [Sig.mul,← b.eq]
    linarith only [mul_le_mul_of_nonneg_left b.hs h.hp.le]
  rw [h.gap_double b.eq]
  calc
    _ ≤ r^2 * (X.w*X.w) := mul_le_mul_of_nonneg_right hu (mul_nonneg h.hw h.hw)
    _ = (r*X.w)^2 := by ring
    _ < _ := by nlinarith only [b.lt,mul_nonneg hr h.hw]

lemma Witness.large {k r : ℝ} (b : Witness α k r X) (hr : 1 < r) (n : ℕ) :
    ∃ Y, Witness α k (r^(n+1)) Y := by
  induction n with
  | zero => exact ⟨_,by simpa using b⟩
  | succ n ih =>
    obtain ⟨Y,hY⟩ := ih
    have h0 : 0 < r := by linarith
    refine ⟨_,hY.extend (by positivity) ?_⟩
    rw [← pow_mul]
    exact pow_le_pow_right₀ hr.le (by omega)


theorem Model.symmetric (h : Model α X) (he : X.p = X.q) : X.p-X.t ≤ X.w := by
  by_contra! hf
  have g := h.good
  have hpos := g.ht
  have hsum := add_pos g.hi g.hs
  let k := (X.i+X.s)/X.t
  have hk : 0 ≤ k := (div_pos hsum hpos).le
  have hk' : k*X.t = X.i+X.s := div_mul_cancel₀ _ hpos.ne'
  have hw := g.hw
  let ε := (X.p-X.t-X.w)/(X.w+1)
  have hε : 0 < ε := div_pos (sub_pos.mpr hf) (by positivity)
  have hε' : ε*(X.w+1) = X.p-X.t-X.w := div_mul_cancel₀ _ (by positivity)
  have b : Witness α k (1+ε) X :=
    ⟨h,he,by linarith [g.hs],by linarith [g.hi],by linarith⟩
  obtain ⟨D,hD,hgap⟩ := detector
  have hd := sub_pos.mpr hgap
  have hr : 1 < 1+ε := by linarith
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (limit D k/(D.i*D.s-D.p*D.q)) hr
  obtain ⟨Y,hy⟩ := b.large hr n
  have hlt := hy.lt
  have h0 := hy.h.good.hw
  have ht : Y.t ≤ Y.p := by linarith only [hlt,
    show 0 ≤ (1+ε)^(n+1)*Y.w by positivity]
  have hc := hy.h.detect hD hgap hk hy.eq ht hy.hi hy.hs
  have h1 := (div_lt_iff₀ hd).mp (hn.trans_le
    (pow_le_pow_right₀ hr.le (Nat.le_succ n)))
  rw [Nat.succ_eq_add_one] at h1
  linarith only [mul_lt_mul_of_pos_right hlt hd,mul_le_mul_of_nonneg_right h1.le h0,hc]

theorem Model.both (h : Model α X) : |X.x-X.t| ≤ X.w := by
  have h' := h.mul h.rev
  have h1 := h'.symmetric (by simp only [Sig.mul,Sig.rev]; ring)
  rw [h.good.gap_rev] at h1
  change (X.x-X.t)^2 ≤ X.w*X.w at h1
  nlinarith only [h1,sq_abs (X.x-X.t),h.good.hw]

end Sig

end Corr
