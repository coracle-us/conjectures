import Pencils.ExtremeRay

/-! Specialize structured minimality to the two grids using the
one-point range criteria and representation at smaller ranks. -/
noncomputable section
namespace Pencils.Extreme
open Matrix
open scoped ComplexOrder

variable {ι : Type} {m : ι → ℕ}

theorem smaller {r s : ℕ} (hr : Below m (r - 1)) (h : s < r) : Below m s := by
  constructor
  · intro i j hij hi hj
    have := hr.1 i j hij hi hj
    omega
  · intro i j k hij hjk hik
    have := hr.2 i j k hij hjk hik
    omega

theorem hankel_closed (m : ι → ℕ) : Closed (MatrixHankel m) := by
  intro M P hm hp t x y z w h
  rw [Matrix.sub_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,
    hm x y z w h,hp x y z w h]

theorem toeplitz_closed (m : ι → ℕ) : Closed (MatrixToeplitz m) := by
  intro M P hm hp t x y z w h
  rw [Matrix.sub_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,
    hm x y z w h,hp x y z w h]

variable [Fintype ι] [DecidableEq ι]
  {R : Matrix (Grid m) (Grid m) ℝ} {T : Matrix (Grid m) (Grid m) ℂ}

theorem real_minimal
    (hsmall : ∀ N : Matrix (Grid m) (Grid m) ℝ,
      N.PosSemidef → MatrixHankel m N → N.rank < R.rank → RealSum m N)
    (hgt : 1 < R.rank) : ¬ RealInRange m R ↔ Minimal (MatrixHankel m) R := by
  constructor
  · intro hn P hp hh hr hl
    by_contra hP
    obtain ⟨u,v,huv,he⟩ := (hsmall P hp hh hl).in_range (mt Reduction.zero_of_rank_zero hP)
    exact hn ⟨u,v,huv,hr he⟩
  · rintro h ⟨u,v,huv,he⟩
    exact h.no_atom hgt (evalReal_ne m huv) (fun _ _ _ _ hs ↦ Cayley.real_products u v hs) he

theorem circle_minimal
    (hsmall : ∀ N : Matrix (Grid m) (Grid m) ℂ,
      N.PosSemidef → MatrixToeplitz m N → N.rank < T.rank → CircleSum m N)
    (hgt : 1 < T.rank) : ¬ CircleInRange m T ↔ Minimal (MatrixToeplitz m) T := by
  constructor
  · intro hn P hp ht hr hl
    by_contra hP
    obtain ⟨ζ,hz,he⟩ := (hsmall P hp ht hl).in_range (mt Reduction.zero_of_rank_zero hP)
    exact hn ⟨ζ,hz,hr he⟩
  · rintro h ⟨ζ,hz,he⟩
    exact h.no_atom hgt (evalPhase_ne m ζ) (Cayley.phase_toeplitz m hz) he

omit [DecidableEq ι] in
theorem ne_zero_of_rank {J K : Type} [RCLike K] [Fintype J] {M : Matrix J J K}
    (h : 1 < M.rank) : M ≠ 0 := by
  intro hz
  rw [hz,Matrix.rank_zero] at h
  omega

end Pencils.Extreme
