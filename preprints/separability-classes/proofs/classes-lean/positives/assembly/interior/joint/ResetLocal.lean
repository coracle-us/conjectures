import Readout

/-!
# Local reset instruments

The outcome records the local flag, the output color and the input
color. Each Kraus matrix has a single entry of size 1/√q and keeps its
local flag. These instruments replace the colors by independent uniform
data when their outcomes are forgotten.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PartitionClasses.Labels
noncomputable section
open Matrix Finset
open scoped ComplexOrder

theorem image_sum_single {ι β : Type} [DecidableEq ι] [Fintype β]
    {f : β → ι} (h : Function.Injective f) :
    ∑ a, (Matrix.single (f a) (f a) 1 : Operator ι) = onImage f := by
  ext i j
  rw [Matrix.sum_apply, onImage, diagonal_apply]
  by_cases hi : i ∈ Set.range f
  · rw [mark_of hi, Complex.ofReal_one]
    obtain ⟨a, rfl⟩ := hi
    rw [Fintype.sum_eq_single a]
    · simp [Matrix.single_apply]
    · intro b hb
      simp [h.ne hb]
  · rw [mark_not hi, Complex.ofReal_zero, ite_self]
    apply sum_eq_zero
    intro a _
    exact if_neg (fun he => hi ⟨a, he.1⟩)

variable {n q : ℕ}

def amplitude (q : ℕ) : ℂ := (((Real.sqrt q)⁻¹ : ℝ) : ℂ)

theorem amplitude_sq (q : ℕ) :
    star (amplitude q) * amplitude q = (q:ℂ)⁻¹ := by
  rw [amplitude, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← sq, inv_pow, Real.sq_sqrt (by positivity), Complex.ofReal_inv, Complex.ofReal_natCast]

abbrev ResetAt (n q : ℕ) := Fin (n/q) × Fin q × Fin q

def resetLocal (n q : ℕ) (p : ResetAt n q) : Operator (Fin n) :=
  Matrix.single (serial n q p.1 p.2.1) (serial n q p.1 p.2.2) (amplitude q)

theorem reset_local_sum [NeZero q] (l : Fin (n/q)) :
    (∑ p : Fin q × Fin q, (resetLocal n q (l,p))ᴴ * resetLocal n q (l,p)) =
      onImage (serial n q l) := by
  have hinj : Function.Injective (serial n q l) :=
    fun a b h => congrArg Prod.snd
      (serial_injective n q (a₁ := (l,a)) (a₂ := (l,b)) h)
  rw [← image_sum_single hinj, Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro a _
  simp only [resetLocal, conjTranspose_single, single_mul_single_same, amplitude_sq,
    sum_const, card_univ, Fintype.card_fin, Matrix.smul_single, nsmul_eq_mul]
  rw [mul_inv_cancel₀ (by exact_mod_cast NeZero.ne q : (q:ℂ) ≠ 0)]

variable {α : Type} {d : α → ℕ}

abbrev ResetOut (d : α → ℕ) (q : ℕ) := fun i => ResetAt (d i) q

def resetFamily (d : α → ℕ) (q : ℕ) : Instrument d (ResetOut d q) :=
  fun i => resetLocal (d i) q

theorem reset_complete [NeZero q] (he : FullSlots d q) : Complete (resetFamily d q) := by
  intro i
  rw [← projections_sum (he i), Fintype.sum_prod_type]
  exact sum_congr rfl fun l _ => reset_local_sum l

def outcome (d : α → ℕ) (q : ℕ) :
    (Flag d q × Color α q × Color α q) ≃ ((i : α) → ResetOut d q i) where
  toFun p i := (p.1 i, p.2.1 i, p.2.2 i)
  invFun a := (fun i => (a i).1, fun i => (a i).2.1, fun i => (a i).2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem reset_branch [Fintype α] (l : Flag d q) (u v : Color α q) :
    branch (resetFamily d q) (outcome d q (l,u,v)) =
      Matrix.single (includeWord (slot d q l) u) (includeWord (slot d q l) v)
        (amplitude q ^ Fintype.card α) := by
  ext i j
  simp only [branch, tensor_apply, resetFamily, resetLocal, outcome, Equiv.coe_fn_mk,
    Matrix.single_apply, Fintype.prod_ite_zero, prod_const, card_univ]
  simp only [forall_and, funext_iff]
  rfl

end
end PartitionClasses.Labels
