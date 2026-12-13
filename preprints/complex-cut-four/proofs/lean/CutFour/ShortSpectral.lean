import CutFour.ShortModel
import CutFour.ShortSpectrum

/-!
# The paired Gram expansion

The two lists have the same Gram matrix, so one unitary takes the first to
the second. We use its eigenbasis on the spanning space. The row phase is
the conjugate eigenvalue because the inner product is conjugate-linear on
the left.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutShort

open scoped ComplexOrder ComplexConjugate InnerProductSpace
open Module (finrank)

theorem spectral_split {n : ℕ} (T : Matrix (I n) (I n) ℂ)
    (hp : T.PosSemidef) (ht : Paired T) :
    ∃ (r : ℕ) (z : Fin r → ℂ) (v : Fin r → Fin n → ℂ),
      r = T.rank ∧ (∀ t, ‖z t‖ = 1) ∧
      ∀ p q, T p q = ∑ t, phase (z t) (v t) p * conj (phase (z t) (v t) q) := by
  obtain ⟨W, g, hw, hg⟩ := gram_space T hp
  have hd := gram_rank g T hg
  rw [hw, finrank_top] at hd
  obtain ⟨U, hu⟩ := extend_gram (fun i ↦ g (false, i)) (fun i ↦ g (true, i))
    (fun i j ↦ (hg _ _).trans ((ht.2.1 i j).trans (hg _ _).symm))
  obtain ⟨b, l, hl, hU⟩ := common_basis (fun _ : Unit ↦ U) (fun _ _ _ ↦ rfl)
  let z (t : Fin (finrank ℂ W)) := conj (l t ())
  let v (t : Fin (finrank ℂ W)) (i : Fin n) := ⟪g (false, i), b t⟫_ℂ
  have hz (t : Fin (finrank ℂ W)) : ‖z t‖ = 1 := by simp [z, hl]
  have hc (t : Fin (finrank ℂ W)) (p : I n) :
      ⟪g p, b t⟫_ℂ = phase (z t) (v t) p := by
    obtain ⟨s,i⟩ := p
    cases s with
    | false => rfl
    | true =>
      have he := U.inner_map_map (g (false,i)) (b t)
      rw [hu, hU t (), inner_smul_right] at he
      change _ = conj (l t ()) * ⟪g (false,i), b t⟫_ℂ
      rw [← he, ← mul_assoc, Complex.conj_mul', hl]
      simp
  refine ⟨_, z, v, hd, hz, fun p q ↦ ?_⟩
  rw [← hg, ← b.sum_inner_mul_inner]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [← hc, ← hc, inner_conj_symm]

end CutShort
