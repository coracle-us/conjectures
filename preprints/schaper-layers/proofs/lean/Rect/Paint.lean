/-
Copyright (c) 2026. Released under Apache 2.0, see LICENSE.
-/
import Rect.Patience

/-!
# Colored permutation indicators

The sum of the indicator of a color-preserving coset is the product of the
fiber factorials. Its alternating sums on more positions than colors vanish.
-/

open Finset Equiv AlonTarsiConstants
open scoped Nat
noncomputable section
namespace Rect

variable {n k l : ℕ}

def paint (σ : Perm (Fin n)) (c : Fin n → Fin k) (τ : Perm (Fin n)) : ℤ :=
  if ∀ i, c (σ.symm (τ i)) = c i then 1 else 0

@[simp] lemma paint_self (σ : Perm (Fin n)) (c : Fin n → Fin k) : paint σ c σ = 1 := by
  simp [paint]

def fiberPerm (c : Fin n → Fin k) :
    {τ : Perm (Fin n) // ∀ i, c (τ i) = c i} ≃
      ((j : Fin k) → Perm {i : Fin n // c i = j}) where
  toFun τ j := τ.1.subtypePerm (p := fun i => c i = j) (fun i => by rw [τ.2 i])
  invFun f := ⟨((sigmaFiberEquiv c).symm.trans (Perm.sigmaCongrRight f)).trans
    (sigmaFiberEquiv c), fun i => (f (c i) ⟨i,rfl⟩).2⟩
  left_inv _ := by apply Subtype.ext; apply Equiv.ext; intro i; rfl
  right_inv f := by
    funext j
    apply Equiv.ext
    rintro ⟨i,rfl⟩
    rfl

lemma paint_sum (σ : Perm (Fin n)) (c : Fin n → Fin k) :
    ∑ τ, paint σ c τ = ((∏ j, (Fintype.card {i : Fin n // c i = j})! : ℕ) : ℤ) := by
  rw [← Equiv.sum_comp (Equiv.mulLeft σ) (paint σ c)]
  simp only [paint, Equiv.coe_mulLeft, Perm.mul_apply, Equiv.symm_apply_apply,
    ← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← Fintype.card_subtype,
    Fintype.card_congr (fiberPerm c), Fintype.card_pi, Fintype.card_perm]

theorem paint_dvd (p : ℕ) (σ : Perm (Fin n)) (c : Fin n → Fin k) :
    (p : ℤ) ^ factorialMin p n k ∣ ∑ τ, paint σ c τ := by
  rw [paint_sum]
  have h : ∑ j, Fintype.card {i : Fin n // c i = j} = n := by
    rw [← Fintype.card_sigma, Fintype.card_congr (sigmaFiberEquiv c), Fintype.card_fin]
  exact_mod_cast pow_factorialMin_dvd (p := p) _ h

def alt (w : Perm (Fin n) → ℤ) (τ : Perm (Fin n)) (e : Fin l ↪ Fin n) :=
  ∑ π : Perm (Fin l), sgn π * w (τ * π.viaEmbedding e)

lemma paint_invariant (σ τ : Perm (Fin n)) (c : Fin n → Fin k)
    (ρ : Perm (Fin n)) (h : ∀ i, c (ρ i) = c i) :
    paint σ c (τ * ρ) = paint σ c τ := by
  have he : (∀ i, c (σ.symm ((τ * ρ) i)) = c i) ↔ (∀ i, c (σ.symm (τ i)) = c i) := by
    constructor
    · intro H i
      obtain ⟨j,rfl⟩ := ρ.surjective i
      exact (H j).trans (h j).symm
    · exact fun H i => (H _).trans (h i)
  simp only [paint, he]

lemma alt_paint (σ τ : Perm (Fin n)) (c : Fin n → Fin k) (e : Fin l ↪ Fin n)
    (h : k < l) : alt (paint σ c) τ e = 0 := by
  have hne : ¬Function.Injective (c ∘ e) := by
    intro H
    have := Fintype.card_le_of_injective _ H
    simp only [Fintype.card_fin] at this
    omega
  unfold Function.Injective at hne
  push Not at hne
  obtain ⟨i,j,hij,hne⟩ := hne
  change c (e i) = c (e j) at hij
  let ρ := Equiv.swap i j
  have hc : ∀ x, c (ρ.viaEmbedding e x) = c x := by
    intro x
    by_cases hx : x ∈ Set.range e
    · obtain ⟨a,rfl⟩ := hx
      rw [Perm.viaEmbedding_apply]
      by_cases hi : a = i
      · simp [hi,ρ,hij]
      by_cases hj : a = j
      · simp [hj,ρ,hij]
      rw [Equiv.swap_apply_of_ne_of_ne hi hj]
    · rw [Perm.viaEmbedding_apply_of_notMem _ _ _ hx]
  let f := fun π : Perm (Fin l) => sgn π * paint σ c (τ * π.viaEmbedding e)
  have neg (π : Perm (Fin l)) : f (π * ρ) = -f π := by
    have hh : (π * ρ).viaEmbedding e = π.viaEmbedding e * ρ.viaEmbedding e :=
      map_mul (Perm.viaEmbeddingHom e) π ρ
    have hsign : sgn (π * ρ) = -sgn π := by simp [sgn,ρ,Perm.sign_swap hne]
    unfold f
    rw [hh,← mul_assoc,paint_invariant _ _ _ _ hc,hsign,neg_mul]
  have HH := Equiv.sum_comp (Equiv.mulRight ρ) f
  simp only [Equiv.coe_mulRight,neg,sum_neg_distrib] at HH
  change ∑ π, f π = 0
  omega

end Rect
end
