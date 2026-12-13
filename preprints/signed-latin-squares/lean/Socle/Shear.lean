import Socle.Statement
set_option autoImplicit false
noncomputable section
namespace Socle
open Finset Equiv Matrix
variable {r m n t i j k p d h : ℕ}

universe u v
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]
variable {Y : Matrix (Fin m) (Fin n) R} {a b : Fin m}

lemma kills.map (h : kills k Y) (f : R →+* S) : kills k (Y.map f) := by
  intro c d
  have he : f (Y.submatrix c d).det = 0 := by rw [h c d,map_zero]
  rw [RingHom.map_det] at he
  exact he

lemma kills.transpose (h : kills k Y) : kills k Yᵀ := by
  intro c d
  change (Y.submatrix d c)ᵀ.det = 0
  rw [det_transpose,h]

lemma kills.linear (h : kills k Y) (a b : Fin m) (u v : R) :
    kills k (Y.updateRow a (u • Y a + v • Y b)) := by
  intro c d
  by_cases hi : Function.Injective c
  · by_cases hc : ∃ z, c z = a
    · obtain ⟨z,rfl⟩ := hc
      have he : (Y.updateRow (c z) (u • Y (c z) + v • Y b)).submatrix c d =
          (Y.submatrix c d).updateRow z
            (u • (Y.submatrix c d) z + v • (fun j => Y b (d j))) := by
        ext i j
        by_cases hz : i = z
        · subst i
          simp
        · simp [hz,hi.ne hz]
      rw [he,det_updateRow_add,det_updateRow_smul,det_updateRow_smul]
      have hb : (Y.submatrix c d).updateRow z (fun j => Y b (d j)) =
          Y.submatrix (Function.update c z b) d := by
        ext i j
        by_cases hz : i = z <;> simp [hz]
      have hz : (Y.submatrix c d).updateRow z ((Y.submatrix c d) z) = Y.submatrix c d := by
        ext i j
        by_cases hw : i = z <;> simp [hw]
      rw [hb,h,hz,h]
      simp
    · push Not at hc
      have he : (Y.updateRow a (u • Y a + v • Y b)).submatrix c d = Y.submatrix c d := by
        ext i j
        simp [hc i]
      rw [he,h]
  · unfold Function.Injective at hi
    push Not at hi
    obtain ⟨x,y,hxy,hne⟩ := hi
    apply det_zero_of_row_eq hne
    funext j
    simp only [submatrix_apply,hxy]

open Polynomial
def shear (Y : Matrix (Fin m) (Fin n) R) (a b : Fin m) :
    Matrix (Fin m) (Fin n) R[X] :=
  let Z : Matrix (Fin m) (Fin n) R[X] := Y.map C
  (Z.updateRow a ((1 : R[X]) • Z a + (X : R[X]) • Z b)).updateRow b
    ((X : R[X]) • (Z.updateRow a ((1 : R[X]) • Z a + (X : R[X]) • Z b)) b + (0 : R[X]) • (Z.updateRow a ((1 : R[X]) • Z a + (X : R[X]) • Z b)) b)

lemma kills.shear (h : kills k Y) (a b : Fin m) : kills k (Socle.shear Y a b) :=
  ((h.map C).linear a b 1 X).linear b b X 0

lemma shear_a (Y : Matrix (Fin m) (Fin n) R) (hne : a ≠ b) (j : Fin n) :
    shear Y a b a j = C (Y a j) + X*C (Y b j) := by simp [shear,hne]

lemma shear_b (Y : Matrix (Fin m) (Fin n) R) (hne : a ≠ b) (j : Fin n) :
    shear Y a b b j = X*C (Y b j) := by simp [shear,hne.symm]

lemma shear_other (Y : Matrix (Fin m) (Fin n) R) {i : Fin m} (hia : i ≠ a) (hib : i ≠ b)
    (j : Fin n) : shear Y a b i j = C (Y i j) := by simp [shear,hia,hib]

lemma shear_mem [Fact p.Prime] [CharP R p] {J : Ideal R} (h : ∀ i j, Y i j ^ p ∈ J)
    (hne : a ≠ b) (i : Fin m) (j : Fin n) :
    shear Y a b i j ^ p ∈ J.map C := by
  have he (c : Fin m) : C (Y c j)^p ∈ J.map C := by
    rw [←map_pow]
    exact Ideal.mem_map_of_mem C (h c j)
  by_cases hai : i = a
  · subst i
    rw [shear_a _ hne,add_pow_char,mul_pow]
    exact Ideal.add_mem _ (he _) (Ideal.mul_mem_left _ _ (he _))
  by_cases hbi : i = b
  · subst i
    rw [shear_b _ hne,mul_pow]
    exact Ideal.mul_mem_left _ _ (he _)
  rw [shear_other _ hai hbi]
  exact he _
end Socle
