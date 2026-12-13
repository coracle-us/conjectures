import CutFour.Sic.Normals

/-! # Transport of objectives and phase atoms under relabelling and rephasing -/

noncomputable section
open scoped Matrix ComplexConjugate
namespace CutSic.Normal

variable {G : Four} (π : Equiv.Perm (Fin 4)) (z : Phase)

/-- Pull a Hermitian objective back to the standard coordinates. -/
def pull (A : Four) : Four := Matrix.of fun i j =>
  conj (z (π.symm i)) * A (π.symm i) (π.symm j) * z (π.symm j)

theorem pull_apply (A : Four) (i j : Fin 4) :
    pull π z A (π i) (π j) = conj (z i) * A i j * z j := by simp [pull]

theorem pull_hermitian (hg : G.IsHermitian) : (pull π z G).IsHermitian := by
  apply Matrix.ext
  intro i j
  have h : conj (G (π.symm j) (π.symm i)) = G (π.symm i) (π.symm j) :=
    hg.apply (π.symm i) (π.symm j)
  simp only [Matrix.conjTranspose_apply, pull, Matrix.of_apply, Complex.star_def,
    map_mul, starRingEnd_self_apply, h]
  ring

theorem pull_hollow (hd : ∀ i, G i i = 0) : ∀ i, pull π z G i i = 0 := by simp [pull, hd]

theorem trace_change {C A : Four}
    (hc : ∀ i j, C i j = z i * A (π i) (π j) * conj (z j)) :
    (G * C).trace = (pull π z G * A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  conv_rhs => rw [← Equiv.sum_comp π]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [← Equiv.sum_comp π]
  apply Finset.sum_congr rfl
  intro j _
  rw [hc, pull_apply]
  ring

theorem trace_atom {x y : Phase} (hx : ∀ i, x i = z i * y (π i)) :
    (G * atom x).trace = (pull π z G * atom y).trace := by
  apply trace_change
  intro i j
  simp only [atom, Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, hx, map_mul]
  ring

private theorem unit_mul (hz : ∀ i, ‖z i‖ = 1) (i : Fin 4) : z i * conj (z i) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]

theorem bound_change (hz : ∀ i, ‖z i‖ = 1) (b : ℝ) :
    (∀ x : Phase, (∀ i, ‖x i‖ = 1) → (G * atom x).trace.re ≤ b) ↔
    ∀ y : Phase, (∀ i, ‖y i‖ = 1) → (pull π z G * atom y).trace.re ≤ b := by
  constructor
  · intro h y hy
    let x := fun i => z i * y (π i)
    have hx (i : Fin 4) : ‖x i‖ = 1 := by simp [x, hz, hy]
    have he : ∀ i, x i = z i * y (π i) := fun _ => rfl
    rw [← trace_atom π z he]
    exact h x hx
  · intro h x hx
    let y := fun i => conj (z (π.symm i)) * x (π.symm i)
    have hy (i : Fin 4) : ‖y i‖ = 1 := by simp [y, hz, hx]
    have he (i : Fin 4) : x i = z i * y (π i) := by
      simp only [y, Equiv.symm_apply_apply, ← mul_assoc, unit_mul z hz, one_mul]
    rw [trace_atom π z he]
    exact h y hy

theorem pull_scale_iff (hz : ∀ i, ‖z i‖ = 1) (t : ℝ) (A : Four) :
    pull π z G = t • A ↔
      ∀ i j, G i j = t • (z i * A (π i) (π j) * conj (z j)) := by
  have hu := unit_mul z hz
  constructor
  · intro h i j
    have he := congrArg (fun B : Four => B (π i) (π j)) h
    change pull π z G (π i) (π j) = (t • A) (π i) (π j) at he
    rw [pull_apply, Matrix.smul_apply, Complex.real_smul] at he
    rw [Complex.real_smul]
    calc
      _ = (z i * conj (z i)) * G i j * (z j * conj (z j)) := by
        rw [hu, hu, one_mul, mul_one]
      _ = z i * (conj (z i) * G i j * z j) * conj (z j) := by ring
      _ = _ := by rw [he]; ring
  · intro h
    apply Matrix.ext
    intro k l
    obtain ⟨i, rfl⟩ := π.surjective k
    obtain ⟨j, rfl⟩ := π.surjective l
    rw [pull_apply, h, Matrix.smul_apply, Complex.real_smul, Complex.real_smul]
    calc
      _ = (z i * conj (z i)) * (t * A (π i) (π j)) * (z j * conj (z j)) := by ring
      _ = _ := by rw [hu, hu, one_mul, mul_one]

end CutSic.Normal
