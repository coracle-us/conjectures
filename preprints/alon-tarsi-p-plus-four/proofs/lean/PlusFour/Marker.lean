import AlonTarsiOrders.FullLayerReduction
import AlonTarsiOrders.LadderReduction

/-!
# Removing the diagonal parameter for both parities

We use Nils Juenemann's formal development of the full-layer reduction,
in particular the orbit lemmas from Section 7.1 of his paper on 26, 94 and 118.
The permutation fixing the four distinguished labels forces repeated rows
in the determinant at the evaluation point. The same proof works with
any number of fixed labels at least three.
-/

namespace PlusFour

open Finset Matrix Equiv Polynomial AlonTarsiOrders
open scoped Nat

variable {n k p : ℕ}

private theorem row_factor {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) {i j : ι} (hij : i ≠ j) (z : R) (u : ι → R)
    (hu : M j = M i + z • u) :
    M.det = z * (M.updateRow j u).det := by
  calc
    M.det = (M.updateRow j (M j)).det := by rw [Matrix.updateRow_eq_self]
    _ = _ := by rw [hu, det_updateRow_add, det_updateRow_eq_zero hij,
      det_updateRow_smul, zero_add]

private theorem double_factor {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (z : R) (u v : ι → R) (hu : M j = M i + z • u) (hv : M l = M i + z • v) :
    z^2 ∣ M.det := by
  have hv' : M.updateRow j u l = M.updateRow j u i + z • v := by
    rw [Matrix.updateRow_ne hjl.symm, Matrix.updateRow_ne hij, hv]
  rw [row_factor M hij z u hu, row_factor (M.updateRow j u) hil z v hv', ← mul_assoc,
    ← sq]
  exact dvd_mul_right _ _

lemma full_conj (ρ : Perm (Fin n)) {σ : Fin k → Perm (Fin n)} (h : IsFullLayerTuple σ) :
    IsFullLayerTuple (conjTuple ρ σ) := by
  constructor
  · intro i v
    have h1 := h.1 i (ρ⁻¹ v)
    have h2 := ρ.injective.ne h1
    simpa only [conjTuple_apply, show ρ (ρ⁻¹ v) = v from ρ.apply_symm_apply v] using h2
  · intro i j hij v
    exact ρ.injective.ne (h.2 i j hij (ρ⁻¹ v))

lemma det_conj (ρ : Perm (Fin n)) (σ : Fin k → Perm (Fin n)) :
    (layerMatrix (X : ℤ[X]) (conjTuple ρ σ)).det = (layerMatrix (X : ℤ[X]) σ).det := by
  rw [← det_submatrix_equiv_self ρ]
  congr 1
  ext v w : 1
  simp only [submatrix_apply, fl_layerMatrix_apply, conjTuple_apply, show ρ⁻¹ (ρ v) = v from ρ.symm_apply_apply v,
    EmbeddingLike.apply_eq_iff_eq]

def fixed (ρ : Perm (Fin n)) : Finset (Fin n) := univ.filter fun i => ρ i = i

lemma fixed_image (ρ : Perm (Fin n)) {σ : Fin k → Perm (Fin n)}
    (h : IsFullLayerTuple σ) (hc : conjTuple ρ σ = σ)
    (hcard : #(fixed ρ) = k+1) {v : Fin n} (hv : v ∈ fixed ρ) :
    univ.image (fun i => (Fin.cons 1 σ : Fin (k+1) → Perm (Fin n)) i v) = fixed ρ := by
  have he : ρ v = v := (mem_filter.mp hv).2
  refine eq_of_subset_of_card_le ?_ ?_
  · intro w hw
    obtain ⟨i, _, rfl⟩ := mem_image.mp hw
    induction i using Fin.cases with
    | zero => simpa using hv
    | succ i =>
      simp only [Fin.cons_succ]
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have he' : ρ⁻¹ v = v := Perm.inv_eq_iff_eq.mpr he.symm
      have h1 := congrArg (fun f : Fin k → Perm (Fin n) => f i v) hc
      simpa only [conjTuple_apply, he'] using h1
  · rw [card_image_of_injective _ ((fl_cons_rowInj_iff σ).mpr h v), hcard,
      card_univ, Fintype.card_fin]

lemma fixed_row (ρ : Perm (Fin n)) {σ : Fin k → Perm (Fin n)}
    (h : IsFullLayerTuple σ) (hc : conjTuple ρ σ = σ)
    (hcard : #(fixed ρ) = k+1) {v : Fin n} (hv : v ∈ fixed ρ) (w : Fin n) :
    layerMatrix (1 : ℤ) σ v w = if w ∈ fixed ρ then 1 else 0 := by
  rw [fl_layerMatrix_one_apply h, ← fixed_image ρ h hc hcard hv]
  simp

lemma layer_entry (σ : Fin k → Perm (Fin n)) (v w : Fin n) :
    layerMatrix (X : ℤ[X]) σ v w =
    C (layerMatrix (1 : ℤ) σ v w) + (X-1) * (1 : Matrix (Fin n) (Fin n) ℤ[X]) v w := by
  simp only [fl_layerMatrix_apply, map_add, map_sum, apply_ite C, map_one, map_zero, one_apply]
  split_ifs <;> ring

lemma fixed_det (ρ : Perm (Fin n)) {σ : Fin k → Perm (Fin n)}
    (h : IsFullLayerTuple σ) (hc : conjTuple ρ σ = σ)
    (hcard : #(fixed ρ) = k+1) (hk : 2 ≤ k) :
    (X-1)^2 ∣ (layerMatrix (X : ℤ[X]) σ).det := by
  obtain ⟨i,j,l,hi,hj,hl,hij,hil,hjl⟩ := Finset.two_lt_card_iff.mp
    (show 2 < #(fixed ρ) by omega)
  let I := (1 : Matrix (Fin n) (Fin n) ℤ[X])
  apply double_factor _ hij hil hjl _ (I j - I i) (I l - I i)
  · funext w
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, layer_entry,
      fixed_row ρ h hc hcard hi, fixed_row ρ h hc hcard hj, I]
    ring
  · funext w
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, layer_entry,
      fixed_row ρ h hc hcard hi, fixed_row ρ h hc hcard hl, I]
    ring

private noncomputable def term (σ : Fin k → Perm (Fin n)) : ℤ :=
  (∏ i, (-1 : ℤ) ^ (σ i).cycleType.card) *
    (derivative (layerMatrix (X : ℤ[X]) σ).det).eval 1

private theorem term_conj (ρ : Perm (Fin n)) (σ : Fin k → Perm (Fin n)) :
    term (conjTuple ρ σ) = term σ := by
  have ht : ∀ i, (conjTuple ρ σ i).cycleType = (σ i).cycleType :=
    fun i => by rw [conjTuple, Perm.cycleType_conj]
  simp only [term, ht, det_conj]

/-- Every derivative term from a fixed tuple vanishes, and all other orbits have size p. -/
theorem derivative_dvd (hp : p.Prime) (hn : n = p+k+1) (hk : 2 ≤ k) :
    (p : ℤ) ∣ (derivative (fullLayerPoly k n)).eval 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ρ, _, hr, hcard⟩ := exists_perm_pow_prime hp hn ⟨0, by omega⟩
  rw [fl_derivative_eval]
  let S := univ.filter fun σ : Fin k → Perm (Fin n) => IsFullLayerTuple σ
  change (p : ℤ) ∣ ∑ σ ∈ S, term σ
  have hsum : (∑ σ ∈ S, term σ) =
      ∑ σ ∈ S.filter (fun σ => term σ ≠ 0), term σ := by
    symm
    exact Finset.sum_filter_of_ne fun _ _ h => h
  rw [hsum]
  refine dvd_sum_of_iterate (conjTuple ρ) ?_ _ ?_ ?_ term (fun σ _ => term_conj ρ σ)
  · intro σ
    rw [iterate_conjTuple, hr]
    funext i
    simp [conjTuple]
  · intro σ hσ
    simp only [S, mem_filter, mem_univ, true_and, term_conj] at hσ ⊢
    exact ⟨full_conj ρ hσ.1, hσ.2⟩
  · intro σ hσ hc
    simp only [S, mem_filter, mem_univ, true_and] at hσ
    obtain ⟨q,hq⟩ := fixed_det ρ hσ.1 hc hcard hk
    apply hσ.2
    simp [term, hq, sq, derivative_mul]

/-- This replacement does not require the parity hypothesis of Lemma 7.2. -/
theorem marker_modEq (hp : p.Prime) (hn : n = p+k+1) (hk : 2 ≤ k) :
    (fullLayerPoly k n).eval ((p:ℤ)+1) ≡ (fullLayerPoly k n).eval 1 [ZMOD (p:ℤ)^2] := by
  rw [add_comm (p:ℤ)]
  apply (eval_add_modEq _ 1 p).trans
  obtain ⟨a,ha⟩ := derivative_dvd hp hn hk
  rw [ha, Int.modEq_iff_dvd]
  exact ⟨-a, by ring⟩

end PlusFour
