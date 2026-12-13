import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Pencils.AtomModel

/-!
Barycentric moments on r distinct nodes, and a criterion for spanning by
two blocks of columns. The first block consists of low powers. The second
consists of low powers times an arbitrary vector z. The barycentric pairing
between the two unweighted polynomial spaces is zero.
-/

noncomputable section
namespace Pencils.Sharp

variable {r d k : ℕ} {x : Fin r → ℝ}

/-- Barycentric weights on all the nodes. -/
def weight (x : Fin r → ℝ) (l : Fin r) : ℝ :=
  (∏ j ∈ Finset.univ.erase l, (x l - x j))⁻¹

theorem weight_ne (hx : Function.Injective x) (l : Fin r) : weight x l ≠ 0 := by
  apply inv_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (hx h.symm))

open Polynomial in
theorem weight_moment (hx : Function.Injective x) {p : ℕ} (hp : p < r) :
    (∑ l, weight x l * x l ^ p) = if r - 1 = p then 1 else 0 := by
  have hd : ((X : ℝ[X]) ^ p).degree < (Finset.univ : Finset (Fin r)).card := by
    rw [degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr hp
  have h := Lagrange.coeff_eq_sum (v := x) hx.injOn hd
  rw [coeff_X_pow, Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro l _
  rw [eval_X_pow, div_eq_mul_inv, mul_comm]
  rfl

theorem weight_zero (hx : Function.Injective x) {p : ℕ} (hp : p + 1 < r) :
    (∑ l, weight x l * x l ^ p) = 0 := by
  rw [weight_moment hx (by omega), if_neg (by omega)]

theorem weight_one (hx : Function.Injective x) {p : ℕ} (hp : p + 1 = r) :
    (∑ l, weight x l * x l ^ p) = 1 := by
  rw [weight_moment hx (by omega), if_pos (by omega)]

/-- Evaluation on the nodes of a polynomial with d coefficients. -/
def poly (x : Fin r → ℝ) (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
  Fintype.linearCombination ℝ (fun j l => x l ^ j.val)

theorem poly_apply (u : Fin d → ℝ) (l : Fin r) :
    poly x d u l = ∑ j, u j * x l ^ j.val := by
  simp only [poly, Fintype.linearCombination_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]

theorem poly_zero (hx : Function.Injective x) (hd : d ≤ r) (u : Fin d → ℝ)
    (hu : poly x d u = 0) : u = 0 := by
  apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (hx.comp (Fin.castLE_injective hd))
  intro j
  exact (poly_apply u (Fin.castLE hd j) (x := x)).symm.trans (congrFun hu _)

theorem orthogonal_blocks (hx : Function.Injective x) (hr : d + k = r)
    (u : Fin d → ℝ) (v : Fin k → ℝ) :
    (∑ l, weight x l * poly x d u l * poly x k v l) = 0 := by
  simp only [poly_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  have hw := weight_zero hx (p := i.val + j.val) (by omega)
  rw [← mul_zero (u i * v j), ← hw, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [pow_add]
  ring

/-- Nondegeneracy of the weighted quadratic form on k coefficients. -/
def Regular (x z : Fin r → ℝ) (k : ℕ) : Prop :=
  ∀ v : Fin k → ℝ, (∑ l, weight x l * z l * (poly x k v l) ^ 2) = 0 → v = 0

/-- Strict positivity of each weight times the corresponding entry suffices. -/
theorem regular_of_pos (hx : Function.Injective x) (hk : k ≤ r) (z : Fin r → ℝ)
    (hz : ∀ l, 0 < weight x l * z l) : Regular x z k := by
  intro v hv
  apply poly_zero hx hk
  funext l
  have hnn (j) (_ : j ∈ Finset.univ) : 0 ≤ weight x j * z j * (poly x k v j) ^ 2 :=
    mul_nonneg (hz j).le (sq_nonneg _)
  have h := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hv l (Finset.mem_univ l)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (hz l).ne')

/-- For a single extra column only its pairing with the weights matters. -/
theorem regular_one (z : Fin r → ℝ) (hz : (∑ l, weight x l * z l) ≠ 0) :
    Regular x z 1 := by
  intro v hv
  simp only [poly_apply, Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one,
    ← Finset.sum_mul] at hv
  have h := sq_eq_zero_iff.mp ((mul_eq_zero.mp hv).resolve_left hz)
  funext j
  rw [Subsingleton.elim j 0]
  exact h

/-- The two blocks span if their lengths add to r and the residual
quadratic form is nondegenerate. -/
theorem span_blocks (hx : Function.Injective x) (hr : d + k = r)
    (z : Fin r → ℝ) (hz : Regular x z k) (S : Submodule ℝ (Fin r → ℝ))
    (hlo : ∀ p : ℕ, p < d → (fun l => x l ^ p) ∈ S)
    (hhi : ∀ p : ℕ, p < k → (fun l => z l * x l ^ p) ∈ S) : S = ⊤ := by
  let D := (Fin d → ℝ) × (Fin k → ℝ)
  let A : D →ₗ[ℝ] (Fin r → ℝ) := (poly x d).comp (LinearMap.fst ℝ _ _) +
    (LinearMap.mulLeft ℝ z).comp ((poly x k).comp (LinearMap.snd ℝ _ _))
  have hdim : Module.finrank ℝ D = Module.finrank ℝ (Fin r → ℝ) := by
    simp only [D, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, hr]
  have hsur : Function.Surjective A := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨u, v⟩ hu
    change poly x d u + z * poly x k v = 0 at hu
    have hv : v = 0 := by
      apply hz
      have e := orthogonal_blocks hx hr u v
      rw [eq_neg_of_add_eq_zero_left hu] at e
      rw [← neg_eq_zero]
      refine Eq.trans ?_ e
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro l _
      simp only [Pi.neg_apply, Pi.mul_apply]
      ring
    subst v
    rw [map_zero, mul_zero, add_zero] at hu
    exact Prod.ext (poly_zero hx (by omega) u hu) rfl
  apply top_unique
  intro w _
  obtain ⟨⟨u, v⟩, rfl⟩ := hsur w
  change poly x d u + z * poly x k v ∈ S
  apply S.add_mem
  · rw [poly, Fintype.linearCombination_apply]
    exact S.sum_mem (fun i _ => S.smul_mem _ (hlo i.val i.isLt))
  · rw [poly, Fintype.linearCombination_apply, Finset.mul_sum]
    apply S.sum_mem
    intro j _
    rw [mul_smul_comm]
    exact S.smul_mem _ (hhi j.val j.isLt)

end Pencils.Sharp
