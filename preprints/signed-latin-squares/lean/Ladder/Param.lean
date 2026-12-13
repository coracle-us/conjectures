import Ladder.Anti
import Ladder.ProbeCoeff
set_option autoImplicit false
noncomputable section
namespace Ladder
open Finset Equiv Matrix Flags Socle
variable {r m n t i j k p d h q b a z e : ℕ}
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
variable {A B : Grid m} {w : R} {Y : Matrix (Fin m) (Fin m) R}
open MvPolynomial
variable {F : R →ₗ[K] K}

lemma head_map {S : Type} [CommRing S] (f : R →+* S) (Y : Mat m R) (i : Fin m) :
    f (head Y i) = head (Y.map f) i :=
  RingHom.map_det f _

lemma flag_map {S : Type} [CommRing S] (f : R →+* S) (Y : Mat m R) (N : Rates m) :
    f (flag Y N) = flag (Y.map f) N := by
  simp only [flag,map_prod,map_pow,head_map]

lemma det_map {S : Type} [CommRing S] (f : R →+* S) (Y : Mat m R) :
    f Y.det = (Y.map f).det := RingHom.map_det f _

lemma flag_flip (Y : Mat m R) (N : Rates m) : flag Yᵀ N = flag Y N := by
  unfold flag
  apply prod_congr rfl
  intro i _
  exact congrArg (fun x : R => x ^ N i)
    (Matrix.det_transpose (Y.submatrix (Fin.castLE i.isLt) (Fin.castLE i.isLt)))

lemma affine_zero (U V : Mat m R) :
    (affine U V).map (constantCoeff : RingX m R →+* R) = U := by
  apply Matrix.ext
  intro i j
  simp [affine,Matrix.mul_apply,vars]

def move (G H : Mat m K) (g : Cell m → K) : Mat m K :=
  G + of (fun i j => g (i,j)) * H

lemma affine_move (G H : Mat m K) (Z : Mat m R) (g : Cell m → K) :
    (affine (liftM R G * Z) (liftM R H * Z)).map (insertK R g) =
      liftM R (move G H g)*Z := by
  have ec (L : Mat m R) : (L.map (C : R →+* RingX m R)).map (insertK R g) = L := by
    apply Matrix.ext
    intro i j
    simp [insertK]
  have ev : (vars m R).map (insertK R g) = liftM R (of fun i j => g (i,j)) := by
    apply Matrix.ext
    intro i j
    simp [insertK,vars,liftM]
  unfold affine
  rw [Matrix.map_add _ (map_add _),ec,Matrix.map_mul (f:=insertK R g),ec,ev]
  simp only [move,liftM,Matrix.map_add _ (map_add _),Matrix.map_mul,add_mul,Matrix.mul_assoc]

lemma affine_move_one (G H : Mat m K) (g : Cell m → K) :
    (affine (liftM R G) (liftM R H)).map (insertK R g) = liftM R (move G H g) := by
  simpa only [mul_one] using affine_move G H (1 : Mat m R) g

lemma mul_sign (F : R →ₗ[K] K) (u : ℤˣ) (x : R) :
    F (((u : ℤ) : R) * x) ≠ 0 ↔ F x ≠ 0 := by
  have hu : IsUnit ((u : ℤ) : K) := u.isUnit.map (Int.castRingHom K)
  rw [←show algebraMap K R ((u:ℤ) : K) = ((u:ℤ) : R) by simp,
    ←Algebra.smul_def,map_smul,smul_eq_mul,Ne,hu.mul_right_eq_zero]

lemma mul_det (F : R →ₗ[K] K) (G : Mat m K) (x y : R) (p : ℕ) :
    F (x * ((liftM R G).det * y)^p) = G.det^p * F (x*y^p) := by
  have he : (liftM R G).det = algebraMap K R G.det := (RingHom.map_det _ _).symm
  rw [he,mul_pow,←map_pow,mul_left_comm,←Algebra.smul_def,map_smul,smul_eq_mul]

end Ladder
