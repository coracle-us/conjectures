import CutFour.Lever.Average

/-! Consequences used to select and subtract a common atom in two representations. -/

open Matrix
open scoped ComplexOrder

namespace CutLever

variable {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype K] [Nonempty K]

/-- Some index works by comparing the two weighted cost sums. -/
theorem exists_cost_le (C : Matrix ι ι ℂ) (S : Matrix κ κ ℂ)
    (w : K → ℝ) (x : K → ι → ℂ) (r : K → κ → ℂ)
    (hw : ∀ k, 0 < w k)
    (hc : C = ∑ k, w k • vecMulVec (x k) (star (x k)))
    (hs : S = ∑ k, w k • vecMulVec (r k) (star (r k)))
    (hrank : S.rank ≤ C.rank) :
    ∃ k, cost S (r k) ≤ cost C (x k) := by
  by_contra! h
  have ht : ∑ k, w k * cost C (x k) < ∑ k, w k * cost S (r k) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
      mul_lt_mul_of_pos_left (h i) (hw i)
  rw [cost_sum C w x hw hc, cost_sum S w r hw hs] at ht
  exact ht.not_ge (by exact_mod_cast hrank)

/-- A common subtraction keeping both PSD and dropping the first rank by one. -/
theorem exists_common_sub (C : Matrix ι ι ℂ) (S : Matrix κ κ ℂ)
    (w : K → ℝ) (x : K → ι → ℂ) (r : K → κ → ℂ)
    (hw : ∀ k, 0 < w k)
    (hc : C = ∑ k, w k • vecMulVec (x k) (star (x k)))
    (hs : S = ∑ k, w k • vecMulVec (r k) (star (r k)))
    (hrank : S.rank ≤ C.rank) (hx : ∀ k, x k ≠ 0) (hr : ∀ k, r k ≠ 0) :
    ∃ k, let t := (cost C (x k))⁻¹
         0 < t ∧ (C - t • vecMulVec (x k) (star (x k))).PosSemidef ∧
         (C - t • vecMulVec (x k) (star (x k))).rank = C.rank - 1 ∧
         (S - t • vecMulVec (r k) (star (r k))).PosSemidef := by
  obtain ⟨k,hk⟩ := exists_cost_le C S w x r hw hc hs hrank
  have pc := atom_psd C w x hw hc
  have ps := atom_psd S w r hw hs
  have mc := atom_mem C w x hw hc k
  have ms := atom_mem S w r hw hs k
  exact ⟨k, inv_pos.mpr (cost_pos C _ pc (hx k) mc),
    sub_psd C _ pc (hx k) mc, sub_rank C _ pc (hx k) mc,
    sub_psd_of_le S _ ps (hr k) ms (inv_anti₀ (cost_pos S _ ps (hr k) ms) hk)⟩

/-- On a correlation of rank at least two, normalization after subtraction is legal. -/
theorem weight_lt_one [Nonempty ι] (C : Matrix ι ι ℂ) (x : ι → ℂ)
    (hC : C.PosSemidef) (hd : ∀ i, C i i = 1) (hx : ∀ i, ‖x i‖ = 1)
    (hm : ∃ y, C *ᵥ y = x) (hr : 1 < C.rank) : (cost C x)⁻¹ < 1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hn : x ≠ 0 := by
    intro h
    have hi := hx i
    rw [h, Pi.zero_apply, norm_zero] at hi
    exact zero_ne_one hi
  let t := (cost C x)⁻¹
  let R := C - t • vecMulVec x (star x)
  have hp : R.PosSemidef := sub_psd C x hC hn hm
  have he (j : ι) : R j j = ((1 - t : ℝ) : ℂ) := by
    simp only [R, Matrix.sub_apply, Matrix.smul_apply, hd, vecMulVec_apply, Pi.star_apply,
      Complex.star_def, Complex.mul_conj', hx, Complex.ofReal_one, one_pow,
      Complex.real_smul, mul_one, Complex.ofReal_sub]
  have hnn : 0 ≤ R i i := hp.diag_nonneg
  rw [he, Complex.nonneg_iff, Complex.ofReal_re] at hnn
  have ht : 0 < 1 - t := by
    apply lt_of_le_of_ne hnn.1
    intro h
    have hz : R.trace = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, he, ← h, Complex.ofReal_zero,
        Finset.sum_const_zero]
    have hrk : C.rank = R.rank + 1 := sub_rank_add_one C x hC hn hm
    rw [hp.trace_eq_zero_iff.mp hz, Matrix.rank_zero, zero_add] at hrk
    exact hr.ne hrk.symm
  exact sub_pos.mp ht

/-- Subtracting two inverse-orthogonal vectors loses exactly two ranks. -/
theorem sub_pair (C : Matrix ι ι ℂ) (x y : ι → ℂ) (hC : C.PosDef)
    (hx : x ≠ 0) (hy : y ≠ 0) (ho : star (C⁻¹ *ᵥ x) ⬝ᵥ y = 0) :
    let R := C - (cost C x)⁻¹ • vecMulVec x (star x) -
      (cost C y)⁻¹ • vecMulVec y (star y)
    R.PosSemidef ∧ R.rank = C.rank - 2 := by
  have hm : ∃ u, C *ᵥ u = x := ⟨_, inv_solve C x hC⟩
  have hp := sub_psd C x hC.posSemidef hx hm
  obtain ⟨hm',he⟩ := second_step C x y hC hx hy ho
  dsimp only
  rw [← he]
  refine ⟨sub_psd _ _ hp hy hm', ?_⟩
  rw [sub_rank _ _ hp hy hm', sub_rank C x hC.posSemidef hx hm, Nat.sub_sub]

end CutLever
