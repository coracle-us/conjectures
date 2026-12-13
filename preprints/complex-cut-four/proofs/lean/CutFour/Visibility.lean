import CutFour.Propagation
import CutFour.Sic.Classification

noncomputable section
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate InnerProductSpace
open Module (finrank)
open CutShort
open CutFour hiding Five
open CutDisks
namespace CutTorus


open CutSic (M rad M_rank rad_sq M_norm M_diag M_psd)
open CutPauli (o)

theorem tetra_obstruction {C : Out} (hp : C.PosSemidef) (hd : ∀ i, C i i = 1)
    (hr : C.rank ≤ 2) (he : equi C) {t : ℝ} (h : mix t C ∈ cut) : t ≤ vis := by
  by_contra! htv
  obtain ⟨hm,ho⟩ := CutSic.tetrahedral_line hp hd hr he t
  obtain ⟨hps,hd',hx⟩ := (cut_iff _).mp h
  have h0 : 0 ≤ 1-t^2 := (hm 0) ▸ minor_nonneg hps 0
  have h1 := (scalar_iff hps hd').mp h
  unfold Test check mix at h1
  rw [hm,hm,hm,hm,ho,← sq,Real.sqrt_sq h0] at h1
  have h2 : 3/4 < t^2 := vis_sq ▸ pow_lt_pow_left₀ htv vis_pos.le (by decide : 2 ≠ 0)
  have h3 : (3/4:ℝ)^3 < (t^2)^3 := pow_lt_pow_left₀ h2 (by norm_num) (by decide)
  have h4 : (1-t^2)^2 < (1/4:ℝ)^2 :=
    pow_lt_pow_left₀ (by linarith only [h2]) h0 (by decide)
  linarith only [h1,h3,h4]

theorem tetra_equiv {C : Out} (hp : C.PosSemidef) (hd : ∀ i, C i i = 1) :
    (∀ t : ℝ, 1 + t • (C-1) ∈ convexHull ℝ (ordinaryAtoms 4) → t ≤ Real.sqrt 3/2) ↔
      C.rank ≤ 2 ∧ ∀ i j, i ≠ j → ‖C i j‖ ^ 2 = 1/3 := by
  constructor
  · intro h
    apply rigidity hp hd
    rintro ⟨t,ht,hm⟩
    exact (h t hm).not_gt ht
  · rintro ⟨hr,he⟩ t hm
    exact tetra_obstruction hp hd hr he hm

theorem classified {C : Out} (hp : C.PosSemidef) (hd : ∀ i, C i i = 1)
    (h : ∀ t : ℝ, 1 + t • (C-1) ∈ convexHull ℝ (ordinaryAtoms 4) → t ≤ Real.sqrt 3/2) :
    ∃ (π : Equiv.Perm (Fin 4)) (z : Fin 4 → ℂ), (∀ i, ‖z i‖ = 1) ∧
      ∀ i j, C i j = z i * M rad (π i) (π j) * conj (z j) := by
  obtain ⟨hr,he⟩ := (tetra_equiv hp hd).mp h
  exact CutSic.classification hp hd hr he

theorem scale_mix {C : Out} (hc : mix vis C ∈ cut) {t : ℝ} (ht : 0 ≤ t) (hs : t ≤ vis) :
    mix t C ∈ cut := by
  have hu : 0 ≤ t/vis := div_nonneg ht vis_pos.le
  have hv := sub_nonneg.mpr ((div_le_one vis_pos).mpr hs)
  have he : mix t C = (t/vis) • mix vis C + (1-t/vis) • (1:Out) := by
    rw [mix,mix,smul_add,smul_smul,div_mul_cancel₀ _ vis_pos.ne']
    module
  rw [he]
  exact cut_convex hc ident_cut hu hv (add_sub_cancel _ _)

def includes (t : ℝ) : Prop := ∀ C : Matrix (Fin 4) (Fin 4) ℂ,
  C.PosSemidef → (∀ i, C i i = 1) → 1 + t • (C-1) ∈ convexHull ℝ (ordinaryAtoms 4)

theorem sic_equi : equi (M rad) := fun i j hij => (M_norm rad i j hij).trans rad_sq

/-- The exact largest visibility of all complex order-four correlations. -/
theorem sharp : IsGreatest {t : ℝ | includes t} (Real.sqrt 3/2) :=
  ⟨fun _ hp hd => universal hp hd,fun _ h =>
    tetra_obstruction M_psd (M_diag _) M_rank.le sic_equi (h _ M_psd (M_diag _))⟩

theorem exact_interval {t : ℝ} (ht : 0 ≤ t) : includes t ↔ t ≤ Real.sqrt 3/2 :=
  ⟨fun h => sharp.2 h,fun h _ hp hd => scale_mix (universal hp hd) ht h⟩

end CutTorus
