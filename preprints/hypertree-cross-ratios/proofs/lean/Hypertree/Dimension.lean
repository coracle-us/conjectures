import Hypertree.Core

/-! A scaled right inverse and distinct slopes imply every strict expansion inequality. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Hypertree
open Module Finset
open Matrix


variable {I T : Type} [DecidableEq I] (f : T → Triple I) (S : Finset T)

def first (t : S) : ↥(covered f S) :=
  ⟨(f t).a, mem_biUnion.mpr ⟨t, t.property, by simp [Triple.vertices]⟩⟩

def second (t : S) : ↥(covered f S) :=
  ⟨(f t).b, mem_biUnion.mpr ⟨t, t.property, by simp [Triple.vertices]⟩⟩

def third (t : S) : ↥(covered f S) :=
  ⟨(f t).c, mem_biUnion.mpr ⟨t, t.property, by simp [Triple.vertices]⟩⟩

def rows (x : I → ℤ) : (↥(covered f S) → ℚ) →ₗ[ℚ] (↥S → ℚ) where
  toFun v t :=
    ((x (f t).b : ℚ) - x (f t).c) * v (first f S t) +
    ((x (f t).c : ℚ) - x (f t).a) * v (second f S t) +
    ((x (f t).a : ℚ) - x (f t).b) * v (third f S t)
  map_add' v w := by ext t; simp only [Pi.add_apply]; ring
  map_smul' a v := by ext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def affine (x d : I → ℤ) : (Fin 3 → ℚ) →ₗ[ℚ] (↥(covered f S) → ℚ) where
  toFun v i := v 0 + v 1 * x i + v 2 * d i
  map_add' v w := by ext i; simp only [Pi.add_apply]; ring
  map_smul' a v := by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

variable {f S} {x : I → ℤ} {D : T → I → ℤ} {N : ℤ}

lemma rows_apply (v : I → ℤ) (t : S) :
    rows f S x (fun i ↦ (v i : ℚ)) t = ((f t).row x v : ℚ) := by
  simp [rows, first, second, third, Triple.row]

lemma rows_affine (v : Fin 3 → ℚ) (d : I → ℤ) (t : S) :
    rows f S x (affine f S x d v) t = v 2 * ((f t).row x d : ℚ) := by
  simp [rows, first, second, third, affine, Triple.row]
  ring

lemma affine_zero_diff {d : I → ℤ} {v : Fin 3 → ℚ}
    (hv : affine f S x d v = 0) (t : S) :
    v 1 * ((f t).diff x : ℚ) + v 2 * ((f t).diff d : ℚ) = 0 := by
  have e := congrFun hv (first f S t)
  have g := congrFun hv (second f S t)
  simp [affine, first, second] at e g
  simp only [Triple.diff, Int.cast_sub]
  linear_combination g - e

lemma solve_two {a b c d y z : ℚ} (h : b * c ≠ d * a)
    (p : y * a + z * b = 0) (q : y * c + z * d = 0) :
    y = 0 ∧ z = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show y * (b*c-d*a) = 0 by linear_combination b * q - d * p)).resolve_right
    exact sub_ne_zero.mpr h
  · apply (mul_eq_zero.mp (show z * (b*c-d*a) = 0 by linear_combination c * p - a * q)).resolve_right
    exact sub_ne_zero.mpr h

variable [DecidableEq T]

lemma ExpansionCertificate.onto (h : ExpansionCertificate f x D N) (S : Finset T) :
    Function.Surjective (rows f S x) := by
  intro w
  refine ⟨∑ j : S, (w j / (N : ℚ)) •
    (fun i : ↥(covered f S) ↦ (D j i : ℚ)), ?_⟩
  ext t
  rw [map_sum, Finset.sum_apply, sum_eq_single t]
  · have hN : (N : ℚ) ≠ 0 := by exact_mod_cast h.nonzero
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, rows_apply, h.dual, ↓reduceIte]
    exact div_mul_cancel₀ _ hN
  · intro j _ hne
    have htj : t.val ≠ j.val := fun e ↦ hne (Subtype.ext e.symm)
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, rows_apply, h.dual, if_neg htj,
      Int.cast_zero, mul_zero]
  · simp

lemma ExpansionCertificate.ker (h : ExpansionCertificate f x D N) {k : T} (hk : k ∉ S) :
    LinearMap.range (affine f S x (D k)) ≤ LinearMap.ker (rows f S x) := by
  rintro _ ⟨v, rfl⟩
  apply LinearMap.mem_ker.mpr
  ext t
  have htk : t.val ≠ k := fun e ↦ hk (e ▸ t.property)
  simp [rows_affine, h.dual, htk]

lemma ExpansionCertificate.independent (h : ExpansionCertificate f x D N)
    (hs : 2 ≤ #S) {k : T} (hk : k ∉ S) :
    Function.Injective (affine f S x (D k)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  obtain ⟨t, ht, u, hu, htu⟩ := one_lt_card.mp hs
  have hsep := h.slopes k t u (by rintro rfl; contradiction)
    (by rintro rfl; contradiction) htu
  have hsep' : ((f t).diff (D k) : ℚ) * (f u).diff x ≠
      ((f u).diff (D k) : ℚ) * (f t).diff x := by exact_mod_cast hsep
  obtain ⟨h1, h2⟩ := solve_two hsep' (affine_zero_diff hv ⟨t, ht⟩) (affine_zero_diff hv ⟨u, hu⟩)
  have h0 := congrFun hv (first f S ⟨t, ht⟩)
  simp [affine, h1, h2] at h0
  ext i
  fin_cases i <;> simp [h0, h1, h2]

lemma ExpansionCertificate.expand [Fintype T] (h : ExpansionCertificate f x D N)
    (S : Finset T) (hs : 2 ≤ #S) (hsmall : #S < Fintype.card T) :
    #S + 3 ≤ #(covered f S) := by
  have hproper : S ⊂ (univ : Finset T) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, (card_eq_iff_eq_univ S).not.mp hsmall.ne⟩
  obtain ⟨k, _, hk⟩ := (ssubset_iff_of_subset (subset_univ S)).mp hproper
  have hk3 := Submodule.finrank_mono (h.ker hk)
  rw [LinearMap.finrank_range_of_inj (h.independent hs hk), finrank_pi, Fintype.card_fin] at hk3
  have hd := (rows f S x).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (h.onto S), finrank_top, finrank_pi, finrank_pi,
    Fintype.card_coe, Fintype.card_coe] at hd
  exact (Nat.add_le_add_left hk3 _).trans_eq hd

theorem ExpansionCertificate.irreducible [Fintype T] [Fintype I]
    (h : ExpansionCertificate f x D N)
    (hc : Fintype.card I = Fintype.card T + 2)
    (ht : ∀ t, #(f t).vertices = 3) (hw : Twice f) : Irreducible f :=
  Irreducible.of_proper hc ht hw h.expand

end Hypertree
