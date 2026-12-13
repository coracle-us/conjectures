import Mathlib.Algebra.Order.Star.Real
import Pencils.SharpSpectral

/-! A diagonal first-axis shift and an explicit obstruction to positive evaluation sums. -/

noncomputable section
namespace Pencils.Sharp

variable {J L T : Type} {a : ℕ}

abbrev Axis (a : ℕ) (J : Type) := Fin (a + 1) × J

/-- Homogeneous evaluation includes the point at infinity. -/
def binary (a : ℕ) (u v : ℝ) (p : Fin (a + 1)) : ℝ := u ^ (a - p.val) * v ^ p.val

theorem binary_step (a : ℕ) (u v : ℝ) (p : Fin a) :
    u * binary a u v p.succ = v * binary a u v p.castSucc := by
  simp only [binary, Fin.val_succ, Fin.val_castSucc]
  rw [show a - p.val = (a - (p.val + 1)) + 1 by omega, pow_succ, pow_succ]
  ring

/-- The columns of a first-axis spectral factorization. -/
def col (x : L → ℝ) (y : L → J → ℝ) (p : ℕ) (j : J) : L → ℝ :=
  fun l => x l ^ p * y l j

def shortSpace (a : ℕ) (x : L → ℝ) (y : L → J → ℝ) : Submodule ℝ (L → ℝ) :=
  Submodule.span ℝ {z | ∃ p j, p < a ∧ col x y p j = z}

theorem col_mem (x : L → ℝ) (y : L → J → ℝ) (p : ℕ) (hp : p < a) (j : J) :
    (fun l => x l ^ p * y l j) ∈ shortSpace a x y := Submodule.subset_span ⟨p, j, hp, rfl⟩

private def columns (a : ℕ) (x : L → ℝ) (y : L → J → ℝ) (q : Axis a J) : L → ℝ :=
  col x y q.1.val q.2

private theorem full_span {x : L → ℝ} {y : L → J → ℝ} (hs : shortSpace a x y = ⊤) :
    Submodule.span ℝ (Set.range (columns a x y)) = ⊤ := by
  apply top_unique
  rw [← hs]
  apply Submodule.span_mono
  rintro _ ⟨p, j, hp, rfl⟩
  exact ⟨(⟨p, by omega⟩, j), rfl⟩

variable [Fintype L]

/-- The matrix examined in the spectral obstruction criterion. -/
def moment (a : ℕ) (x : L → ℝ) (y : L → J → ℝ) : Matrix (Axis a J) (Axis a J) ℝ :=
  Matrix.of fun s t => ∑ l, col x y s.1.val s.2 l * col x y t.1.val t.2 l

theorem moment_apply (a : ℕ) (x : L → ℝ) (y : L → J → ℝ) (s t : Axis a J) :
    moment a x y s t = ∑ l, x l ^ (s.1.val + t.1.val) * (y l s.2 * y l t.2) := by
  unfold moment
  rw [Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro l _
  unfold col
  rw [pow_add]
  ring

private theorem gram_matrix (a : ℕ) (x : L → ℝ) (y : L → J → ℝ) :
    let B : Matrix L (Axis a J) ℝ := Matrix.of fun l s => columns a x y s l
    moment a x y = B.conjTranspose * B := by
  intro B
  ext s t
  simp only [moment, B, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, star_trivial]
  rfl

variable [Fintype J]

theorem moment_psd (a : ℕ) (x : L → ℝ) (y : L → J → ℝ) :
    (moment a x y).PosSemidef := by
  rw [gram_matrix]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem moment_rank {x : L → ℝ} {y : L → J → ℝ} (hs : shortSpace a x y = ⊤) :
    (moment a x y).rank = Fintype.card L := by
  rw [gram_matrix, Matrix.rank_conjTranspose_mul_self, Matrix.rank_eq_finrank_span_cols]
  change Module.finrank ℝ (Submodule.span ℝ (Set.range (columns a x y))) = _
  rw [full_span hs, finrank_top, Module.finrank_pi]

variable [Fintype T]

/-- A single violated multiplicative tail identity rules out every finite
positive sum. In particular no bound on the number of summands is imposed. -/
theorem spectral_obstruction {x : L → ℝ} {y : L → J → ℝ} (hx : Function.Injective x)
    (hs : shortSpace a x y = ⊤) (l : L) (i j k h : J)
    (hbad : y l i * y l j ≠ y l k * y l h)
    (d u v : T → ℝ) (z : T → J → ℝ) (hd : ∀ t, 0 < d t)
    (hn : ∀ t, u t ≠ 0 ∨ v t ≠ 0)
    (hz : ∀ t, z t i * z t j = z t k * z t h) :
    ¬ ∀ s q : Axis a J, moment a x y s q = ∑ t,
      d t * (binary a (u t) (v t) s.1 * z t s.2) * (binary a (u t) (v t) q.1 * z t q.2) := by
  classical
  intro he
  let f := fun (s : Axis a J) (t : T) => binary a (u t) (v t) s.1 * z t s.2
  obtain ⟨t, φ, hφ, hrow⟩ := functional_at (columns a x y) f d hd (full_span hs) he l
  have hrec (w) : u t * φ (x * w) = v t * φ w := by
    let P := u t • (φ.comp (LinearMap.mulLeft ℝ x))
    let Q := v t • φ
    have hP : P = Q := by
      apply LinearMap.ext_on hs
      rintro _ ⟨p, r, hp, rfl⟩
      let p' : Fin a := ⟨p, hp⟩
      have hc : x * col x y p r = columns a x y (p'.succ, r) := by
        funext b
        simp only [columns, col, Pi.mul_apply, Fin.val_succ, p', pow_succ]
        ring
      change u t * φ (x * col x y p r) = v t * φ (columns a x y (p'.castSucc, r))
      rw [hc, hrow, hrow]
      change u t * (binary a (u t) (v t) p'.succ * z t r) =
        v t * (binary a (u t) (v t) p'.castSucc * z t r)
      rw [← mul_assoc, binary_step, mul_assoc]
    exact DFunLike.congr_fun hP w
  have loc := locate x hx φ l hφ (u t) (v t) (hn t) hrec
  let c := φ (Pi.single l 1)
  have ha (r : J) : y l r * c = binary a (u t) (v t) 0 * z t r := by
    have e := hrow (0, r)
    rw [loc] at e
    simpa [columns, col, f, c] using e
  have eq : (y l i * c) * (y l j * c) = (y l k * c) * (y l h * c) := by
    rw [ha, ha, ha, ha, mul_mul_mul_comm, hz t]
    ring
  rw [mul_mul_mul_comm, mul_mul_mul_comm (y l k)] at eq
  exact hbad (mul_right_cancel₀ (mul_ne_zero hφ hφ) eq)

end Pencils.Sharp
