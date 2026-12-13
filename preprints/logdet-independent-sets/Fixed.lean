import Postprocess

noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace LogDet

open Matrix

variable {V : Type*} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

variable [Fintype V]

theorem fixed_bound {d t : ℝ} (hd : 0 < d) (ht : |t| < 1)
    (hsafe : ∀ i, |t| * (G.degree i : ℝ) < 1) (S : Finset V) :
    (K G d (d*t)).PosDef ∧
    minor (K G d (d*t)) S ≤ d ^ S.card * (1-t^2) ^ (S.card - G.indepNum) := by
  have hk : (K G d (d*t)).PosDef := by
    apply K_pos
    intro i
    rw [abs_mul, abs_of_pos hd, mul_assoc]
    exact (mul_lt_mul_of_pos_left (hsafe i) hd).trans_eq (mul_one _)
  obtain ⟨T,hc⟩ := exists_covers G S
  have hc1 : 0 ≤ 1 - t^2 := by
    obtain ⟨hlo,hhi⟩ := abs_lt.mp ht
    nlinarith
  have hl := cover_bound G hk (mul_nonneg hd.le hc1) hc
  rw [mul_pow, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (card_le_card hc.1)] at hl
  refine ⟨hk, hl.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hd.le _))⟩
  exact pow_le_pow_of_le_one hc1 (by linarith [sq_nonneg t]) (Nat.sub_le_sub_left
    hc.2.1.card_le_indepNum _)

/-- Unit spectral floor for the fixed-size application. -/
theorem min_identity {d t : ℝ} (hsafe : ∀ i, |d*t| * (G.degree i : ℝ) ≤ d - 1) :
    (K G d (d*t) - 1).PosSemidef := by
  have he : K G d (d*t) - 1 = K G (d-1) (d*t) := by
    ext i j
    by_cases he : i=j
    · subst j
      simp
    simp [K, he]
  rw [he]
  apply PosSemidef.of_dotProduct_mulVec_nonneg (K_hermitian G _ _)
  intro x
  rw [star_trivial]
  exact (sum_nonneg (fun i _ => mul_nonneg (sub_nonneg.mpr (hsafe i)) (sq_nonneg _))).trans
    (quadratic_lower G _ _ x)

theorem cubic_fixed (h : ∀ i, G.degree i ≤ 3) :
    let A := (Kq G 2 (1/3)).map (fun z => (z : ℝ))
    A.PosDef ∧ (A-1).PosSemidef ∧
    (∀ S : Finset V, G.IsIndepSet S → minor A S = 2 ^ S.card) ∧
    ∀ S : Finset V, minor A S ≤ 2 ^ S.card * (35/36) ^ (S.card - G.indepNum) := by
  have h' : ∀ i, (G.degree i : ℝ) ≤ 3 := fun i => by exact_mod_cast h i
  have hs : ∀ i, |(1:ℝ)/6| * (G.degree i : ℝ) < 1 := by
    intro i
    norm_num
    linarith [h' i]
  have hk := fixed_bound G (d:=2) (by norm_num) (by norm_num) hs
  dsimp only
  rw [rational_input]
  norm_num
  have he : (1:ℝ)/3 = 2*(1/6) := by norm_num
  rw [he]
  exact ⟨(hk ∅).1, min_identity G (fun i => by norm_num; linarith [h' i]),
    fun _ ht => minor_indep G _ _ ht, fun S => by convert (hk S).2 using 2; norm_num⟩

end LogDet

