import CutFour.Angle
import CutFour.Four

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
open CutFour hiding Five
open CutDisks
namespace CutTorus


open CutNoise (lam shift lam_gt_one)

def low : Set Out := {C | C ∈ elliptope (Fin 4) ∧ C.rank ≤ 2}

theorem low_compact : IsCompact low := by
  let P := Matrix (Fin 2) (Fin 4) ℂ
  let S : Set P := {U | ∀ i j, U i j ∈ Metric.closedBall 0 1}
  have hs : IsCompact S := isCompact_pi_infinite fun _ =>
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  let f : P → Out := fun U => Uᴴ * U
  have hi : Continuous (fun U : P => U) := continuous_id
  have hf : Continuous f := hi.matrix_conjTranspose.matrix_mul hi
  have he : low = elliptope (Fin 4) ∩ (f '' S) := by
    ext C
    constructor
    · rintro ⟨⟨hp,hd⟩,hr⟩
      obtain ⟨u,v,hg⟩ := CutNoise.coordinates hp hd hr
      let U : P := Matrix.of ![u,v]
      refine ⟨⟨hp,hd⟩,U,?_,?_⟩
      · intro i j
        have h := (hg j j).symm.trans (hd j)
        rw [mul_comm (conj _),mul_comm (conj _),Complex.mul_conj,Complex.mul_conj,
          ← Complex.ofReal_add,← Complex.sq_norm,← Complex.sq_norm] at h
        have ht := Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)
        rw [Metric.mem_closedBall,dist_zero_right]
        fin_cases i
        · change ‖u j‖ ≤ 1
          nlinarith [sq_nonneg ‖v j‖]
        · change ‖v j‖ ≤ 1
          nlinarith [sq_nonneg ‖u j‖]
      · ext i j
        rw [hg]
        change (Uᴴ * U) i j = _
        rw [Matrix.mul_apply,Fin.sum_univ_two]
        rfl
    · rintro ⟨h,U,_,rfl⟩
      exact ⟨h,(Matrix.rank_mul_le_right _ U).trans (by simpa using U.rank_le_card_height)⟩
  rw [he]
  exact (correlation_compact _).inter (hs.image hf)

theorem low_hull : elliptope (Fin 4) ⊆ convexHull ℝ low := by
  let : LocallyConvexSpace ℝ Out :=
    inferInstanceAs (LocallyConvexSpace ℝ (Fin 4 → Fin 4 → ℂ))
  have hs : (elliptope (Fin 4)).extremePoints ℝ ⊆ low := by
    intro C he
    have h := extreme_rank he
    rw [Fintype.card_fin] at h
    refine ⟨he.1,?_⟩
    by_contra! hn
    exact (show ¬3^2 ≤ (4:ℕ) by decide) ((Nat.pow_le_pow_left hn 2).trans h)
  have hc : IsCompact (elliptope (Fin 4)) := correlation_compact _
  intro C hm
  rw [← closure_convexHull_extremePoints hc (convex_elliptope (Fin 4))] at hm
  exact closure_minimal (convexHull_mono hs) (compact_hull low_compact).isClosed hm

def vis : ℝ := Real.sqrt 3/2

theorem vis_pos : 0 < vis := by unfold vis; positivity

theorem vis_sq : vis^2 = 3/4 := by
  rw [vis,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num

theorem vis_lt : vis < 1 := by nlinarith [vis_sq]

def mix (t : ℝ) (C : Out) := (1:Out) + t • (C-1)

theorem mixed (t : ℝ) (C : Out) : mix t C = (1-t) • (1:Out) + t • C := by
  rw [mix]
  module

theorem mix_diag {C : Out} (hd : ∀ i, C i i = 1) (t : ℝ) (i : Fin 4) :
    mix t C i i = 1 := by simp [mix, hd]

theorem mix_pd {C : Out} (hp : C.PosSemidef) {t : ℝ} (ha : 0 ≤ t) (hb : t < 1) :
    (mix t C).PosDef := by
  rw [mixed]
  exact (Matrix.PosDef.one.smul (sub_pos.mpr hb)).add_posSemidef (hp.smul ha)

theorem mix_combo (X Y : Out) (t a b : ℝ) (hab : a+b = 1) :
    mix t (a • X+b • Y) = a • mix t X + b • mix t Y := by
  rw [show b=1-a by linarith]
  unfold mix
  module

theorem mix_vis (C : Out) : mix vis C = vis • shift C := by
  have h : vis * lam = 1 := by
    rw [vis,lam,div_mul_div_comm,mul_comm]
    exact div_self (by positivity)
  rw [mixed,shift,smul_add,smul_smul,mul_sub,h,mul_one,add_comm]

theorem low_mem {C : Out} (hp : C.PosSemidef) (hd : ∀ i, C i i = 1)
    (hr : C.rank ≤ 2) : mix vis C ∈ cut := by
  apply (scalar_iff (mix_pd hp vis_pos.le vis_lt).posSemidef (mix_diag hd _)).mpr
  rw [mix_vis]
  exact test_scale vis_pos.le (low_test hp hd hr)

theorem universal {C : Out} (hp : C.PosSemidef) (hd : ∀ i, C i i = 1) :
    1 + (Real.sqrt 3/2) • (C-1) ∈ convexHull ℝ (ordinaryAtoms 4) := by
  have hs : low ⊆ {X | mix vis X ∈ cut} :=
    fun _ h => low_mem h.1.1 h.1.2 h.2
  have hc : Convex ℝ {X | mix vis X ∈ cut} := by
    intro X hx Y hy a b ha hb hab
    change mix vis (a • X + b • Y) ∈ cut
    rw [mix_combo X Y _ _ _ hab]
    exact cut_convex hx hy ha hb hab
  exact convexHull_min hs hc (low_hull (show C ∈ elliptope (Fin 4) from ⟨hp,hd⟩))

end CutTorus
