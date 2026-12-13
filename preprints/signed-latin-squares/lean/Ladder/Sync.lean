import Ladder.Param
set_option autoImplicit false
noncomputable section
namespace Ladder
open Finset Equiv Matrix Flags Socle
variable {r m n t i j k p d h q b a z e : ℕ}
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
variable {A B : Grid m} {w : R} {Y : Matrix (Fin m) (Fin m) R}
open MvPolynomial
variable {F : R →ₗ[K] K}

variable [Infinite K] [Fact p.Prime] [CharP R p]
variable {S T : Rates m}
theorem left_sync (Y Z : Mat m R) (G H : Mat m K)
    (hg : G.det ≠ 0) (hs : ∀ i, S i < p)
    (h : F (flag (liftM R H * Y) S * (flag (liftM R G * Z) T)^p) ≠ 0) :
    ∃ L : Mat m K, L.det ≠ 0 ∧
      F (flag (liftM R L * Y) S * (flag (liftM R L * Z) T)^p) ≠ 0 := by
  let A := affine (liftM R G * Y) (liftM R H * Y)
  let B := affine (liftM R G * Z) (liftM R H * Z)
  let W := affine (liftM R G) (liftM R H)
  let P := flag A S * (W.det * flag B T)^p
  have hp := (Fact.out : p.Prime).pos
  have he : F (P.coeff (tab (stain S))) ≠ 0 := by
    unfold P W B A
    rw [isolate (digit_below S hs hp),coeff_flag,map_mul (constantCoeff : RingX m R →+* R),det_map,flag_map,affine_zero,
      affine_zero,mul_assoc,mul_sign,mul_det]
    exact mul_ne_zero (pow_ne_zero _ hg) h
  obtain ⟨g,hg'⟩ := detected _ he
  unfold P W B A at hg'
  rw [map_mul (insertK R g),map_pow (insertK R g),map_mul (insertK R g),flag_map,det_map,flag_map,affine_move,
    affine_move_one,affine_move,mul_det] at hg'
  exact ⟨move G H g, fun hh => hg' (by rw [hh,zero_pow hp.ne',zero_mul]),
    right_ne_zero_of_mul hg'⟩

theorem sync (Y : Mat m R) (G W H B : Mat m K) (hg : G.det ≠ 0) (hw : W.det ≠ 0)
    (hs : ∀ i, S i < p)
    (h : F (flag (act H Y B) S * (flag (act G Y W) T)^p) ≠ 0) :
    ∃ U V : Mat m K, U.det ≠ 0 ∧ V.det ≠ 0 ∧
      F (flag (act U Y V) S * (flag (act U Y V) T)^p) ≠ 0 := by
  simp only [act,Matrix.mul_assoc] at h
  obtain ⟨U,hu,hU⟩ := left_sync _ _ _ _ hg hs h
  have he (L : Mat m K) (N : Rates m) :
      flag (liftM R U * (Y * liftM R L)) N =
        flag (liftM R Lᵀ * (liftM R U * Y)ᵀ) N := by
    rw [←Matrix.mul_assoc,←flag_flip,transpose_mul]
    rfl
  rw [he,he] at hU
  have hw' : Wᵀ.det ≠ 0 := by rwa [det_transpose]
  obtain ⟨V,hv,hV⟩ := left_sync _ _ _ _ hw' hs hU
  refine ⟨U,Vᵀ,hu,by rwa [det_transpose],?_⟩
  simp only [act,Matrix.mul_assoc,he,transpose_transpose]
  exact hV

def blend (p : ℕ) (S T : Rates m) : Rates m := fun i => S i + p*T i

omit [Infinite K] [Fact p.Prime] [CharP R p] in
lemma flag_blend (p : ℕ) (Y : Mat m R) (S T : Rates m) :
    flag Y (blend p S T) = flag Y S * (flag Y T)^p := by
  simp only [flag,blend,pow_add,prod_mul_distrib,←prod_pow]
  apply congrArg (_ * ·)
  apply prod_congr rfl
  intro k _
  rw [Nat.mul_comm,pow_mul]

end Ladder
